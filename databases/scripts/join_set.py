"""Join the databases/setmm fragments into a standalone set.mm.

    python3 databases/scripts/join_set.py OUTPUT.mm   write the joined file
    python3 databases/scripts/join_set.py --check     compare with the repository's set.mm

This is the exact inverse of split_set.py. Only core fragments and mathboxes
can be included, so nothing from databases/setmm/contrib can end up in OUTPUT.
"""

from pathlib import Path
import argparse
import re
import sys

from split_set import REPO, ROOT, SETMM, fragment_path


INCLUDE = re.compile(rb"\$\[ (\S+) \$\](\r?\n)?")


def join(directory=SETMM):
    output = bytearray()
    done = set()
    active = []

    def expand(path):
        active.append(path)
        with (directory / path).open("rb") as source:
            for number, line in enumerate(source, 1):
                include = INCLUDE.fullmatch(line)
                if not include:
                    if line.startswith(b"$["):
                        raise ValueError(f"{path}:{number}: malformed include {line!r}")
                    output.extend(line)
                    continue

                child = include[1].decode("ascii")
                newline = include[2] or b""
                name = child.rpartition("/")[2]
                if not name.startswith("set-") or child != fragment_path(name):
                    raise ValueError(f"{path}:{number}: {child} may not be part of set.mm")
                if child in active:
                    raise ValueError(f"{path}:{number}: circular include of {child}")

                # set.mm markers use bare file names, as in the upstream repository.
                tag = b"$[ " + name.encode("ascii") + b" $] $)" + newline
                if child in done:
                    output.extend(b"$( Skip " + tag)
                else:
                    output.extend(b"$( Begin " + tag)
                    expand(child)
                    output.extend(b"$( End " + tag)
        active.pop()
        done.add(path)

    expand(ROOT)
    return bytes(output)


def main():
    parser = argparse.ArgumentParser(description="Join databases/setmm into a standalone set.mm.")
    target = parser.add_mutually_exclusive_group(required=True)
    target.add_argument("output", nargs="?", type=Path)
    target.add_argument("--check", action="store_true", help="compare with the repository's set.mm")
    args = parser.parse_args()

    joined = join()
    if args.output:
        args.output.write_bytes(joined)
        print(f"Wrote {args.output}")
    elif joined != (REPO / "set.mm").read_bytes():
        sys.exit("The fragments do not match set.mm; run databases/scripts/split_set.py")
    else:
        print("The fragments match set.mm")


if __name__ == "__main__":
    main()
