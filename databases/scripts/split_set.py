"""Regenerate databases/setmm fragments from the repository's set.mm.

Mathboxes (set-mbox-*.mm) go to databases/setmm/mbox, everything else to
databases/setmm. Nothing in databases/setmm/contrib is read or written.
"""

from pathlib import Path
import re


REPO = Path(__file__).resolve().parents[2]
SETMM = REPO / "databases" / "setmm"
ROOT = "set-full.mm"
MARKER = re.compile(
    rb"\$\( (Begin|End|Skip) \$\[ (set-[A-Za-z0-9_.-]*\.mm) \$\] \$\)(\r?\n)?"
)
# Anything that looks like a marker or an include must be understood, or the
# split would silently leave its contents in the enclosing file.
SUSPECT = re.compile(rb"\s*\$\(\s*(Begin|End|Skip)\s+\$\[|\$\[")


def fragment_path(name):
    """Map a file name used in set.mm markers to its path below databases/setmm."""
    return f"mbox/{name}" if name.startswith("set-mbox-") else name


def split(lines):
    """Return {path: contents}; raises before anything is written if set.mm is invalid."""
    files = {ROOT: bytearray()}
    stack = [ROOT]
    for number, line in enumerate(lines, 1):
        marker = MARKER.fullmatch(line)
        if not marker:
            if SUSPECT.match(line):
                raise ValueError(f"line {number}: unrecognised marker {line!r}")
            files[stack[-1]].extend(line)
            continue

        action, filename, newline = marker.groups()
        path = fragment_path(filename.decode("ascii"))
        if action == b"End":
            if len(stack) == 1 or stack[-1] != path:
                raise ValueError(f"line {number}: unexpected End for {path} in {stack[-1]}")
            stack.pop()
            continue

        # Metamath marks repeated includes as Skip when expanding a database.
        files[stack[-1]].extend(b"$[ " + path.encode("ascii") + b" $]" + (newline or b""))
        if action == b"Begin":
            if path in files:
                raise ValueError(f"line {number}: duplicate fragment {path}")
            files[path] = bytearray()
            stack.append(path)
        elif path not in files or path in stack:
            raise ValueError(f"line {number}: Skip before completion of {path}")

    if len(stack) != 1:
        raise ValueError(f"missing End for {stack[-1]}")
    return files


def main():
    with (REPO / "set.mm").open("rb") as source:
        files = split(source)
    (SETMM / "mbox").mkdir(parents=True, exist_ok=True)
    for path, contents in files.items():
        (SETMM / path).write_bytes(contents)
    print(f"Wrote {ROOT} and {len(files) - 1} fragments to {SETMM}")

    existing = [*SETMM.glob("*.mm"), *(SETMM / "mbox").glob("*.mm")]
    for path in sorted(p.relative_to(SETMM).as_posix() for p in existing):
        if path not in files:
            print(f"Warning: {path} is not in set.mm; delete it if it is obsolete")


if __name__ == "__main__":
    main()
