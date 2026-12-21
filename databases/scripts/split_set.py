"""Run with Python 3 to regenerate databases/*.mm from the repository's set.mm."""

from pathlib import Path
import re


DATABASES = Path(__file__).resolve().parents[1]
ROOT = "set-full.mm"
MARKER = re.compile(
    rb"\$\( (Begin|End|Skip) \$\[ ([A-Za-z0-9_-][A-Za-z0-9_.-]*\.mm) \$\] \$\)(\r?\n)?"
)


def split(lines):
    """Build all files before writing so invalid nesting leaves existing files intact."""
    files = {ROOT: bytearray()}
    stack = [ROOT]
    for number, line in enumerate(lines, 1):
        marker = MARKER.fullmatch(line)
        if not marker:
            files[stack[-1]].extend(line)
            continue

        action, filename, newline = marker.groups()
        name = filename.decode("ascii")
        if action == b"End":
            if len(stack) == 1 or stack[-1] != name:
                raise ValueError(f"line {number}: unexpected End for {name} in {stack[-1]}")
            stack.pop()
            continue

        # Metamath marks repeated includes as Skip when expanding a database.
        files[stack[-1]].extend(b"$[ " + filename + b" $]" + (newline or b""))
        if action == b"Begin":
            if name in files:
                raise ValueError(f"line {number}: duplicate fragment {name}")
            files[name] = bytearray()
            stack.append(name)
        elif name not in files or name in stack:
            raise ValueError(f"line {number}: Skip before completion of {name}")

    if len(stack) != 1:
        raise ValueError(f"missing End for {stack[-1]}")
    return files


def main():
    with (DATABASES.parent / "set.mm").open("rb") as source:
        files = split(source)
    for name, contents in files.items():
        (DATABASES / name).write_bytes(contents)
    print(f"Wrote {ROOT} and {len(files) - 1} fragments to {DATABASES}")


if __name__ == "__main__":
    main()
