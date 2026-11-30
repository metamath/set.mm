#!/usr/bin/env python3
# This is in the public domain because it is made by AI.

"""
Finds extra active DV pairs (Python 3.10+).

Usage: python ./scripts/check-active-dvs.py set.mm

See also: check-dvs.py (which finds DVs with unused variables)
"""
import argparse
import sys
from collections import Counter
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path


class MMError(Exception):
    pass


@dataclass(slots=True)
class Statement:
    kind: str
    expr: tuple
    hyps: tuple = ()
    dv: frozenset = frozenset()


def tokens(path, seen=None):
    seen = set() if seen is None else seen
    path = path.resolve()
    if path in seen:
        return
    seen.add(path)
    # Stream lines so the large set.mm commentary is never retained in memory.
    comment = False
    include = None
    for line in path.open(encoding='utf-8'):
        for word in line.split():
            if comment:
                if word == '$)':
                    comment = False
                continue
            if word == '$(':
                comment = True
            elif include is not None:
                if word == '$]':
                    if len(include) != 1:
                        raise MMError('invalid include')
                    yield from tokens(path.parent / include[0], seen)
                    include = None
                else:
                    include.append(word)
            elif word == '$[':
                include = []
            else:
                yield word
    if comment or include is not None:
        raise MMError(f'{path}: unterminated comment/include')


class Checker:
    def __init__(self, args):
        self.args = args
        self.labels = {}
        self.variables = set()
        self.hyps = []
        self.dv = set()
        self.scopes = []
        self.counts = Counter()
        self.color = args.color == 'always' or (args.color == 'auto' and sys.stdout.isatty())

    def proof(self, target, proof):
        if '?' in proof or (proof and proof[0] == '(' and any('?' in p for p in proof[proof.index(')') + 1:])):
            return None
        stack, saved, used, appeared = [], [], set(), set()
        active = set(self.hyps)
        variables = self.variables

        def subst(expr, env):
            return tuple(t for s in expr for t in env.get(s, (s,)))

        def apply(label):
            if label not in self.labels:
                raise MMError(f'unknown or forward label {label}')
            s = self.labels[label]
            if s.kind in ('$f', '$e'):
                if label not in active:
                    raise MMError(f'inactive hypothesis {label}')
                result = s.expr
            else:
                n = len(s.hyps)
                if len(stack) < n:
                    raise MMError(f'stack underflow at {label}')
                values = stack[-n:] if n else []
                if n:
                    del stack[-n:]
                env = {}
                for h, value in zip(s.hyps, values):
                    hyp = self.labels[h]
                    if hyp.kind == '$f':
                        if not value or value[0] != hyp.expr[0]:
                            raise MMError(f'type mismatch at {label}')
                        env[hyp.expr[1]] = value[1:]
                for h, value in zip(s.hyps, values):
                    hyp = self.labels[h]
                    if hyp.kind == '$e' and subst(hyp.expr, env) != value:
                        raise MMError(f'hypothesis mismatch at {label}')
                varsets = {v: variables.intersection(e) for v, e in env.items()}
                for a, b in s.dv:
                    for x in varsets[a]:
                        for y in varsets[b]:
                            pair = tuple(sorted((x, y)))
                            if x == y or pair not in self.dv:
                                raise MMError(f'DV violation at {label}: {x}, {y}')
                            used.add(pair)
                result = subst(s.expr, env)
            appeared.update(variables.intersection(result))
            stack.append(result)

        if proof and proof[0] == '(':
            end = proof.index(')')
            refs = list(target.hyps) + proof[1:end]
            # Validate even unused labels in the compressed reference table.
            for label in refs:
                if label not in self.labels or (self.labels[label].kind in ('$f', '$e') and label not in active):
                    raise MMError(f'invalid compressed reference {label}')
            number = 0
            for chunk in proof[end + 1:]:
                for c in chunk:
                    if 'U' <= c <= 'Y':
                        number = number * 5 + ord(c) - ord('U') + 1
                    elif 'A' <= c <= 'T':
                        index = number * 20 + ord(c) - ord('A')
                        number = 0
                        if index < len(refs):
                            apply(refs[index])
                        elif index - len(refs) < len(saved):
                            stack.append(saved[index - len(refs)])
                        else:
                            raise MMError('compressed reference out of range')
                    elif c == 'Z' and not number and stack:
                        saved.append(stack[-1])
                    else:
                        raise MMError(f'invalid compressed code {c}')
            if number:
                raise MMError('unfinished compressed number')
        else:
            for label in proof:
                apply(label)
        if stack != [target.expr]:
            raise MMError('final proof stack does not match assertion')
        return used, appeared

    def report(self, label, target, result):
        self.counts['checked'] += 1
        used, appeared = result
        extra = sorted((a, b) for a, b in target.dv - used
                       if a in appeared and b in appeared)
        if extra:
            contents = ', '.join(f'{a} {b}' for a, b in extra)
            if self.color:
                contents = f'\033[31m{contents}\033[0m'
            print(f'{label}: {contents}')

    def run(self, path):
        stream = iter(tokens(path))
        def until(end):
            out = []
            for t in stream:
                if t == end:
                    return out
                out.append(t)
            raise MMError(f'unexpected EOF (expected {end})')
        for t in stream:
            if t == '${':
                self.scopes.append((self.variables.copy(), len(self.hyps), self.dv.copy()))
            elif t == '$}':
                if not self.scopes:
                    raise MMError('unmatched $}')
                self.variables, n, self.dv = self.scopes.pop()
                del self.hyps[n:]
            elif t in ('$v', '$c', '$d'):
                expr = until('$.')
                if t == '$v':
                    self.variables.update(expr)
                elif t == '$d':
                    if len(set(expr)) != len(expr) or len(expr) < 2 or not set(expr) <= self.variables:
                        raise MMError('invalid $d declaration')
                    self.dv.update(combinations(sorted(expr), 2))
            else:
                label, kind = t, next(stream)
                if label in self.labels:
                    raise MMError(f'duplicate label {label}')
                if kind not in ('$f', '$e', '$a', '$p'):
                    raise MMError(f'unexpected statement kind {kind}')
                expr = tuple(until('$=' if kind == '$p' else '$.'))
                if kind in ('$f', '$e'):
                    self.labels[label] = Statement(kind, expr)
                    self.hyps.append(label)
                    continue
                mandatory = self.variables.intersection(expr)
                for h in self.hyps:
                    if self.labels[h].kind == '$e':
                        mandatory.update(self.variables.intersection(self.labels[h].expr))
                hyps = tuple(h for h in self.hyps if self.labels[h].kind == '$e' or self.labels[h].expr[1] in mandatory)
                target = Statement(kind, expr, hyps, frozenset((a, b) for a, b in self.dv if a in mandatory and b in mandatory))
                if kind == '$p':
                    proof = until('$.')
                    try:
                        result = self.proof(target, proof)
                        if result is None:
                            self.counts['incomplete'] += 1
                            print(f'{label}: incomplete proof; skipped', file=sys.stderr)
                        else:
                            self.report(label, target, result)
                    except (MMError, ValueError, IndexError) as e:
                        raise MMError(f'{label}: {e}') from e
                self.labels[label] = target
        if self.scopes:
            raise MMError('unclosed scope')
        print(f"Checked {self.counts['checked']} proofs; skipped {self.counts['incomplete']} incomplete proofs.", file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('file', type=Path)
    parser.add_argument('--color', choices=('auto', 'always', 'never'), default='auto')
    args = parser.parse_args()
    try:
        Checker(args).run(args.file)
    except (MMError, OSError, StopIteration) as e:
        print(f'error: {e}', file=sys.stderr)
        return 2
    return 0


if __name__ == '__main__':
    sys.exit(main())
