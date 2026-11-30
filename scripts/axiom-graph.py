#!/usr/bin/env python3
"""
Displays an axiom graph given an axiom use file from metamath-knife.

Usage:
1. metamath-knife --axiom-use <FILE> [DATABASE]
2. python ./scripts/axiom-graph.py <FILE="~ax.txt">

CC0 1.0 Universal: https://creativecommons.org/publicdomain/zero/1.0/
"""

import argparse
from collections import Counter

if __name__ != "__main__":
    raise OSError("needs to be run as a program")


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument(
    "file", help="Axiom data from metamath-knife.", default="~ax.txt", nargs="?"
)
parser.add_argument("--unicode", action="store_true", help="Use Unicode graph characters.")
parser.add_argument(
    "--columns", type=int, default=80, help="Graph width in columns (default: 80)."
)
args = parser.parse_args()

FILE = args.file
UNICODE_OUTPUT = args.unicode
GRAPH_COLUMNS = args.columns  # minimum: 12


def ascii_d(density):
    assert density > 0
    if UNICODE_OUTPUT:
        if density > 0.97:
            return "█"
        if density > 0.75:
            return "▓"
        if density > 0.4:
            return "▒"
        if density > 0.1:
            return "░"
        return "-"
    else:
        if density == 1:
            return "#"
        if 0.1 > density:
            return "."
        return str(density)[2]


usage = Counter()
total = 0
sections = []
factor = 0

with open(FILE, "r") as file:
    text = file.read()
    lines = text.splitlines()
    total = len(lines)  # all lines are theorems
    factor = total // GRAPH_COLUMNS

    for i, line in enumerate(lines):
        section = i // factor
        if section == len(sections):
            sections.append(Counter())
            sections[section]["length"] = 1
            sections[section]["head"] = line.split()[0]
        else:
            sections[section]["length"] += 1

        for word in line.split():
            if word.startswith("ax-"):
                usage[word] += 1
                sections[section][word] += 1

print(f"{total} total theorems")
print(
    f"axiom          [{'-' * (GRAPH_COLUMNS // 2 - 6)} usage graph {'-' * (len(sections) - GRAPH_COLUMNS // 2 - 7)}] usage% | total uses"
)
for word, count in usage.items():
    print(
        f"{word:<14} "
        f"[{''.join((ascii_d(section[word] / section['length']) if word in section else ' ') for section in sections)}]"
        f" {count / total:6.2%} | {count:5} total"
    )
