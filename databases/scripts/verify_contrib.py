"""Verify the contributions in databases/setmm/contrib, each on its own.

    python3 databases/scripts/verify_contrib.py [FILE.mm ...]     default: all of contrib

Needs metamath and metamath-knife on the PATH.

A contribution is one file, or a collector: a file that includes other contrib
files, its parts. Parts are verified through their collector, not on their own.

Each contribution is checked as a temporary single database: the joined set.mm
followed by the contribution, with its $t definitions merged into the $t comment
of set.mm (metamath allows only one). Any error or warning fails it, except that
contributions may use theorems from mathboxes.
"""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile

from join_set import join
from split_set import ROOT, SETMM


COMMENT = re.compile(rb"(?<!\S)\$\((?=\s).*?(?<=\s)\$\)(?!\S)", re.S)
TYPESET = re.compile(rb"(?<!\S)\$\(\s+\$t(?=\s)")
# Comments may mention $[ ... $], so they are matched first and skipped.
TOKEN = re.compile(COMMENT.pattern + rb"|\$\[\s*(?P<include>.*?)\s*\$\]", re.S)
ANSI = re.compile(r"\x1b\[[0-9;]*m")
KNIFE_HEADER = re.compile(r"^(?:error|warning|note|info|help|bug)(?:\[.*?\])?: (.*)$")
CROSS_MATHBOX = "Mathbox uses a theorem from another mathbox"
TIMEOUT = 600


def blank(text):
    """Remove text but keep its line breaks, so that line numbers do not change."""
    return b"\n" * text.count(b"\n")


def includes(source):
    """Return the names a file includes, in order."""
    return [match["include"].decode("utf-8", "replace")
            for match in TOKEN.finditer(source) if match["include"] is not None]


def part_path(name):
    """Return the contrib file that an include names, relative to databases/setmm."""
    path = (SETMM / name).resolve()
    if not path.is_relative_to((SETMM / "contrib").resolve()) or path.suffix != ".mm":
        raise ValueError(f"may only include {ROOT} and contrib/... files, found {name}")
    return path


def prepare(path):
    """Return (contribution without includes and $t comments, $t definitions, origins).

    origins gives the file name and line number that each line comes from.
    """
    body, origins, definitions, seen = bytearray(), [], [], set()

    def add(text, name, line):
        """Append text that starts at the given line, ending it with a line break."""
        if not text.endswith(b"\n"):
            text += b"\n"
        body.extend(text)
        origins.extend((name, line + i) for i in range(text.count(b"\n")))

    def take_typesetting(match):
        start = TYPESET.match(match[0])
        if not start:
            return match[0]
        definitions.append(match[0][start.end():-2].strip() + b"\n")
        return blank(match[0])

    def add_file(file, is_part):
        source = file.read_bytes()
        names = includes(source)
        if is_part and names:
            raise ValueError(f"{file.name} is included by {path.name}, so it must include nothing")
        code = COMMENT.sub(lambda m: blank(m[0]), source)
        if not is_part and (names[:1] != [ROOT] or not re.match(rb"\s*\$\[", code)):
            raise ValueError(f"must start with $[ {ROOT} $]; a part of a collector is "
                             "verified through the collector")
        position = 0
        for match in TOKEN.finditer(source):
            if match["include"] is None:
                continue
            line = source.count(b"\n", 0, position) + 1
            add(COMMENT.sub(take_typesetting, source[position:match.start()]), file.name, line)
            position = match.end()
            name = match["include"].decode("utf-8", "replace")
            if name in seen:
                raise ValueError(f"includes {name} twice")
            seen.add(name)
            if name != ROOT:
                add_file(part_path(name), True)
        line = source.count(b"\n", 0, position) + 1
        add(COMMENT.sub(take_typesetting, source[position:]), file.name, line)

    add_file(path, False)
    return bytes(body), b"".join(definitions), origins


def contributions():
    """Return the files to verify by default: all but the parts of collectors."""
    files = sorted((SETMM / "contrib").rglob("*.mm"))
    parts = {(SETMM / name).resolve() for file in files
             for name in includes(file.read_bytes()) if name != ROOT}
    return [file for file in files if file.resolve() not in parts]


def merge(core, body, definitions):
    """Return the check database and the number of lines before the contrib file."""
    if definitions:
        starts = list(TYPESET.finditer(core))
        if len(starts) != 1:
            raise ValueError(f"expected one $t comment in set.mm, found {len(starts)}")
        end = core.index(b"$)", starts[0].end())
        core = core[:end] + b"\n" + definitions + core[end:]
    if not core.endswith(b"\n"):
        core += b"\n"
    return core + body, core.count(b"\n")


def run(command, directory):
    result = subprocess.run(
        command, cwd=directory, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, timeout=TIMEOUT,
    )
    return result.returncode, ANSI.sub("", result.stdout.decode("utf-8", "replace"))


def run_metamath(directory):
    code, output = run(
        ["metamath", "set scroll continuous", "read check.mm", "verify proof *",
         "verify markup * /top_date_skip /mathbox_skip", "exit"], directory)
    # Metamath can return zero even when it reports errors.
    if (code == 0 and not re.search(r"\?(Error|Warning)", output)
            and "All proofs in the database were verified" in output
            and "Checking bibliographic references" in output):
        return ""
    start = re.search(r"^\??(Error|Warning)", output, re.M)
    return output[start.start():] if start else output or f"exit code {code}"


def run_knife(directory):
    code, output = run(
        ["metamath-knife", "check.mm", "--verify", "--verify-parse-stmt",
         "--verify-usage", "--verify-markup"], directory)
    blocks = [[]]
    for line in output.splitlines():
        if KNIFE_HEADER.match(line):
            blocks.append([])
        blocks[-1].append(line)
    headers = [KNIFE_HEADER.match(block[0])[1] for block in blocks[1:]]
    total = re.search(r"^(\d+) diagnostics issued\.", output, re.M)
    # A crash or an unparsed report must not pass as "only mathbox warnings".
    if (total and int(total[1]) == len(headers) and code == (1 if headers else 0)
            and all(header == CROSS_MATHBOX for header in headers)):
        return ""
    if not total:
        return output or f"exit code {code}"
    kept = [block for block in blocks[1:] if KNIFE_HEADER.match(block[0])[1] != CROSS_MATHBOX]
    return "\n".join("\n".join(block) for block in kept) or output or f"exit code {code}"


def original_lines(report, origins, offset):
    """Point line numbers of the check database back at the contrib files."""
    def origin(line):
        return origins[line - offset - 1] if offset < line <= offset + len(origins) else None

    def metamath(match):
        found = origin(int(match[2]))
        return f"{match[1]}{found[1]} of {found[0]}" if found else match[0]

    def knife(match):
        found = origin(int(match[1]))
        return f"{found[0]}:{found[1]}" if found else match[0]

    report = re.sub(r"check\.mm:(\d+)(?=:\d)", knife, report)
    return re.sub(r'([Ll]ine (?:number )?)(\d+)(?: (?:of|in) file "check\.mm")?', metamath, report)


def verify(path, core):
    """Return a list of problems, empty if the file is fine."""
    try:
        body, definitions, origins = prepare(path)
        database, offset = merge(core, body, definitions)
    except (OSError, ValueError) as error:
        return [str(error)]
    with tempfile.TemporaryDirectory(prefix="verify-contrib-") as directory:
        (Path(directory) / "check.mm").write_bytes(database)
        with ThreadPoolExecutor(2) as pool:
            tools = {"metamath": pool.submit(run_metamath, directory),
                     "metamath-knife": pool.submit(run_knife, directory)}
            problems = []
            for name, future in tools.items():
                try:
                    report = future.result()
                except subprocess.TimeoutExpired:
                    report = f"timed out after {TIMEOUT} s"
                if report:
                    problems.append(f"[{name}]\n{original_lines(report, origins, offset).strip()}")
    return problems


def main():
    parser = argparse.ArgumentParser(description="Verify contributions, each on its own.")
    parser.add_argument("files", nargs="*", type=Path)
    args = parser.parse_args()
    for tool in ("metamath", "metamath-knife"):
        if not shutil.which(tool):
            sys.exit(f"{tool} is not on the PATH")

    files = args.files or contributions()
    core = join()
    failed = 0
    with ThreadPoolExecutor(max(1, min(4, (os.cpu_count() or 2) // 2))) as pool:
        for path, problems in zip(files, pool.map(lambda path: verify(path, core), files)):
            failed += bool(problems)
            print(f"{'FAIL' if problems else 'ok  '} {path.name}", flush=True)
            for problem in problems:
                print(problem, flush=True)
    print(f"{len(files) - failed} of {len(files)} contributions passed")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
