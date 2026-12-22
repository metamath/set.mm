"""Verify the files in databases/setmm/contrib, each on its own.

    python3 databases/scripts/verify_contrib.py [FILE.mm ...]     default: all of contrib

Needs metamath and metamath-knife on the PATH.

Each file is checked as a temporary single database: the joined set.mm followed
by the contrib file, with the file's $t definitions merged into the $t comment
of set.mm (metamath allows only one). Any error or warning fails the file,
except that contrib files may use theorems from mathboxes.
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
INCLUDE = re.compile(rb"\$\[\s*(.*?)\s*\$\]", re.S)
ANSI = re.compile(r"\x1b\[[0-9;]*m")
KNIFE_HEADER = re.compile(r"^(?:error|warning|note|info|help|bug)(?:\[.*?\])?: (.*)$")
CROSS_MATHBOX = "Mathbox uses a theorem from another mathbox"
TIMEOUT = 600


def blank(text):
    """Remove text but keep its line breaks, so that line numbers do not change."""
    return b"\n" * text.count(b"\n")


def prepare(source):
    """Return (contrib file without its include and $t comments, $t definitions)."""
    code = COMMENT.sub(lambda m: blank(m[0]), source)
    includes = [name.decode("utf-8", "replace") for name in INCLUDE.findall(code)]
    if includes != [ROOT] or not re.match(rb"\s*\$\[", code):
        raise ValueError(f"must start with $[ {ROOT} $] and include nothing else, found {includes}")

    definitions = []

    def take_typesetting(match):
        start = TYPESET.match(match[0])
        if not start:
            return match[0]
        definitions.append(match[0][start.end():-2].strip() + b"\n")
        return blank(match[0])

    # Comments may mention $[ ... $], so replace the include only outside them.
    body, position, included = bytearray(), 0, False
    for match in [*COMMENT.finditer(source), None]:
        outside = source[position:match.start() if match else len(source)]
        if not included:
            outside, count = INCLUDE.subn(lambda m: blank(m[0]), outside)
            included = bool(count)
        body += outside
        if match:
            body += take_typesetting(match)
            position = match.end()
    return bytes(body), b"".join(definitions)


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


def original_lines(report, path, offset):
    """Point line numbers of the check database back at the contrib file."""
    def metamath(match):
        line = int(match[2])
        return f"{match[1]}{line - offset} of {path.name}" if line > offset else match[0]

    def knife(match):
        line = int(match[1])
        return f"{path.name}:{line - offset}" if line > offset else match[0]

    report = re.sub(r"check\.mm:(\d+)(?=:\d)", knife, report)
    return re.sub(r'([Ll]ine (?:number )?)(\d+)(?: (?:of|in) file "check\.mm")?', metamath, report)


def verify(path, core):
    """Return a list of problems, empty if the file is fine."""
    try:
        database, offset = merge(core, *prepare(path.read_bytes()))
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
                    problems.append(f"[{name}]\n{original_lines(report, path, offset).strip()}")
    return problems


def main():
    parser = argparse.ArgumentParser(description="Verify contrib files, each on its own.")
    parser.add_argument("files", nargs="*", type=Path)
    args = parser.parse_args()
    for tool in ("metamath", "metamath-knife"):
        if not shutil.which(tool):
            sys.exit(f"{tool} is not on the PATH")

    files = args.files or sorted((SETMM / "contrib").rglob("*.mm"))
    core = join()
    failed = 0
    with ThreadPoolExecutor(max(1, min(4, (os.cpu_count() or 2) // 2))) as pool:
        for path, problems in zip(files, pool.map(lambda path: verify(path, core), files)):
            failed += bool(problems)
            print(f"{'FAIL' if problems else 'ok  '} {path.name}", flush=True)
            for problem in problems:
                print(problem, flush=True)
    print(f"{len(files) - failed} of {len(files)} contrib files passed")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
