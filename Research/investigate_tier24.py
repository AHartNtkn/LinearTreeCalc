#!/usr/bin/env python3
"""Exhaust the 24-literal tier with necessary native equations and ground congruence."""
import argparse
import csv
import io
from functools import lru_cache
from math import prod
from pathlib import Path
import subprocess
import sys

import literal_candidates as lc

# Native semantic witnesses. I represents identity. Each remaining code is
# a native program computing a constant function with the specified value.
D, I = 'D', 'I'
STEM = (D, D)
FORK = (STEM, D)
CONSTANTS = {'K': D, 'KK': 'K', 'KKK': 'KK', 'KS': STEM, 'KI': I}
UNKNOWN = None


def oracle_inputs(k):
    palette = (D, STEM, FORK, I, *CONSTANTS)
    for value in palette:
        yield (value,) * k
    # A deterministic subset of the finite product. Only actual disagreements reject.
    for i in range(512):
        code = (17389 + 60773 * i) % (len(palette) ** k)
        env = []
        for _ in range(k):
            code, digit = divmod(code, len(palette))
            env.append(palette[digit])
        yield tuple(env)


def arity(v):
    if v == D:
        return 0
    if isinstance(v, tuple) and v[0] == D:
        return 1
    return 2


@lru_cache(maxsize=16384)
def incompatible(a, b):
    if a is UNKNOWN or b is UNKNOWN or a == b:
        return False
    if arity(a) != arity(b):
        return True
    if isinstance(a, str) and isinstance(b, str):
        return True
    if isinstance(a, tuple) and isinstance(b, tuple):
        return incompatible(a[0], b[0]) or incompatible(a[1], b[1])
    return False


def apply(a, b, keep):
    if a is UNKNOWN or b is UNKNOWN:
        return UNKNOWN
    if a == I:
        return b
    if isinstance(a, str) and a in CONSTANTS:
        return CONSTANTS[a]
    if arity(a) < 2:
        return a, b
    if isinstance(a, tuple):
        # Use the concrete exit of this family on exactly its native pattern.
        fields = (a[0][1], a[1], b)
        if all(j == keep or x == D for j, x in enumerate(fields)):
            return fields[keep]
    return UNKNOWN


def decode(t):
    if t == 'Delta':
        return D
    if t[0] == 'var':
        return int(t[1][1:])
    return decode(t[1]), decode(t[2])


def evaluate(t, env, keep):
    if t == D:
        return D
    if isinstance(t, int):
        return env[t]
    return apply(evaluate(t[0], env, keep), evaluate(t[1], env, keep), keep)


@lru_cache(None)
def probe(clause, keep):
    lhs = decode(lc.lhs_json(clause.lhs))
    pool = [(i, decode(lc.rhs_json(clause, i))) for i in range(clause.possibilities)]
    for env in oracle_inputs(clause.holes):
        left = evaluate(lhs, env, keep)
        if left is not UNKNOWN:
            pool = [(i, rhs) for i, rhs in pool if not incompatible(left, evaluate(rhs, env, keep))]
        if not pool:
            break
    return tuple(i for i, _ in pool)


@lru_cache(None)
def ground_trees(size):
    if size == 1:
        return (D,)
    return tuple('A' + l + r for n in range(1, size)
                 for l in ground_trees(n) for r in ground_trees(size - n))


@lru_cache(None)
def match(pattern, ground):
    if pattern == 'X':
        return (ground,)
    if pattern == D or ground == D:
        return () if pattern == ground else None
    l, r = lc.split(pattern)
    a, b = lc.split(ground)
    first, second = match(l, a), match(r, b)
    return None if first is None or second is None else first + second


def rhs_tokens(t):
    if isinstance(t, tuple):
        return ('A', *rhs_tokens(t[0]), *rhs_tokens(t[1]))
    return (t,)


class GroundTheory:
    def __init__(self, bound):
        self.terms = tuple(t for n in range(1, bound + 1) for t in ground_trees(n))
        self.ids = {t: i for i, t in enumerate(self.terms)}
        self.bound = bound

    def preamble(self):
        out = ['(set-logic QF_UF)', '(declare-sort T 0)', '(declare-const t0 T)',
               '(declare-fun app (T T) T)']
        for i, t in enumerate(self.terms[1:], 1):
            x, y = (self.ids[s] for s in lc.split(t))
            out.append(f'(define-fun t{i} () T (app t{x} t{y}))')
        natives = ' '.join(f't{i}' for i, t in enumerate(self.terms) if 'AAA' not in t)
        out.append(f'(assert (distinct {natives}))')
        return out

    @lru_cache(None)
    def instances(self, clause):
        return [(i, env) for i, t in enumerate(self.terms)
                if t.count(D) + clause.change <= self.bound
                and (env := match(clause.lhs, t)) is not None]

    @lru_cache(None)
    def equations(self, clause, index):
        rhs = rhs_tokens(decode(lc.rhs_json(clause, index)))
        pairs = []
        for i, env in self.instances(clause):
            result = ''.join(env[t] if isinstance(t, int) else t for t in rhs)
            j = self.ids[result]
            if i != j:
                pairs.append((min(i, j), max(i, j)))
        return tuple(sorted(set(pairs)))

    def choices(self, clause, indices):
        # The same RHS must satisfy all of its own instances. Identical finite
        # equation sets can share one alternative, even for different RHS ranks.
        options = sorted({self.equations(clause, i) for i in indices})
        alternatives = []
        for pairs in options:
            eqs = ' '.join(f'(= t{i} t{j})' for i, j in pairs)
            alternatives.append('(and ' + eqs + ')' if eqs else 'true')
        return '(assert (or ' + ' '.join(alternatives) + '))'

    def query(self, block, domains):
        return '\n'.join([*self.preamble(),
                          *(self.choices(c, ranks) for (c, _), ranks in zip(block, domains, strict=True)),
                          '(check-sat)', '(exit)', ''])


def projection(block):
    exits = [c for c, n in block if c.exit]
    if len(exits) != 1 or any(n != 1 for _, n in block):
        raise ValueError('Expected one exit and no repeated clause types')
    lhs = exits[0].lhs
    fields = lc.triple(lhs)
    if not lhs.startswith('AAAD') or sorted(fields or ()) != ['D', 'D', 'X'] or exits[0].rhs_deltas:
        raise ValueError('Expected a literal projection exit')
    return fields.index('X')


def require_unsat(query, family):
    solver = subprocess.run(['z3', '-in'], input=query, capture_output=True, text=True, check=True)
    if solver.stdout.strip() != 'unsat':
        raise RuntimeError(f'Family {family} is unresolved: {solver.stdout} {solver.stderr}')


def run(output, smt_family=None):
    theory = GroundTheory(8)
    totals = dict(nonexit=0, pure=0, probe=0, ground=0)
    rows = []
    first = 0
    for family, block in enumerate(lc.structural_blocks(24)):
        size = lc.block_size(block)
        row = dict(total_literals=24, first_index=first, tables=size, clauses=lc.family_text(block), family=family)
        first += size
        if smt_family is not None and family != smt_family:
            continue
        if lc.nonexit_cover(block):
            row.update(nonexit=size, pure=0, probe=0, ground=0)
        elif lc.pure_rule(block):
            row.update(nonexit=0, pure=size, probe=0, ground=0)
        else:
            keep = projection(block)
            domains = [probe(c, keep) if not c.exit else (0,) for c, _ in block]
            remaining = prod(len(d) for d in domains)
            row.update(nonexit=0, pure=0, probe=size - remaining, ground=remaining)
            if remaining:
                query = theory.query(block, domains)
                if smt_family is not None:
                    output.write(query)
                    return
                require_unsat(query, family)
        for key in totals:
            totals[key] += row[key]
        rows.append(row)
    if smt_family is not None:
        raise ValueError('Family does not require a ground query or is outside tier 24')
    if first != sum(totals.values()) or not rows:
        raise RuntimeError('Incomplete exclusion accounting')
    writer = csv.DictWriter(output, [*rows[0].keys()], lineterminator='\n')
    writer.writeheader()
    writer.writerows(rows)
    print(f'{len(rows)} families, {first} tables excluded: {totals}', file=sys.stderr)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--smt-family', type=int, help='emit one residual SMT-LIB query instead of solving')
    p.add_argument('--output', type=Path, help='CSV or SMT-LIB file, default stdout')
    args = p.parse_args()
    # An unsuccessful solver run leaves the previously published result intact.
    result = io.StringIO()
    run(result, args.smt_family)
    if args.output:
        args.output.write_text(result.getvalue())
    else:
        sys.stdout.write(result.getvalue())


if __name__ == '__main__':
    main()
