#!/usr/bin/env python3
"""Exhaust the original 26-literal families using finite lookups and ground congruence."""
import argparse
import csv
from functools import cache
from itertools import combinations, product
from math import prod
from pathlib import Path
import sys

import investigate_tier24 as native
import literal_candidates as lc


@cache
def subterms(term):
    children = (subterms(term[0]) | subterms(term[1])) if isinstance(term, tuple) else frozenset()
    return children | {term}


def permits_subterms(pure_side, opposite):
    """A pure side must contain each pure subterm of the opposite side."""
    return native.D in pure_side or all(
        term in pure_side or native.D in subterms(term) for term in opposite
    )


def assignments(holes):
    palette = (native.D, native.STEM, native.FORK, native.I, *native.CONSTANTS)
    for a, b in combinations(range(holes), 2):
        for x, y in product(palette, repeat=2):
            env = [native.D] * holes
            env[a], env[b] = x, y
            yield tuple(env)
    yield from native.oracle_inputs(holes)


@cache
def choices(clause, keep):
    lhs = native.decode(lc.lhs_json(clause.lhs))
    left_parts = subterms(lhs)
    pool = []
    for rank in range(clause.possibilities):
        rhs = native.decode(lc.rhs_json(clause, rank))
        right_parts = subterms(rhs)
        if permits_subterms(left_parts, right_parts) and permits_subterms(right_parts, left_parts):
            pool.append((rank, rhs))
    for env in assignments(clause.holes):
        left = native.evaluate(lhs, env, keep)
        if left is not native.UNKNOWN:
            pool = [(rank, rhs) for rank, rhs in pool
                    if not native.incompatible(left, native.evaluate(rhs, env, keep))]
        if not pool:
            break
    return tuple(rank for rank, _ in pool)


def domains(block):
    keep = native.projection(block)
    by_clause = {}
    # A single empty domain refutes the entire family. Inspect smaller clauses first.
    for clause, _ in sorted(block, key=lambda item: item[0].possibilities):
        ranks = (0,) if clause.exit else choices(clause, keep)
        if not ranks:
            return ()
        by_clause[clause] = ranks
    return tuple(by_clause[c] for c, _ in block)


def investigate(smt_family=None):
    theory = native.GroundTheory(9)
    rows = []
    first = 0
    # Reconstruct the candidate set as it stood after tier 24, even when
    # the public generator knows a stronger lower bound.
    for family, block in enumerate(lc.screened_blocks(26)):
        size = lc.block_size(block)
        if smt_family is None or smt_family == family:
            ranks = domains(block)
            residual = prod(map(len, ranks)) if ranks else 0
            if ranks:
                query = theory.query(block, ranks)
                if smt_family is not None:
                    return query
                native.require_unsat(query, family)
            elif smt_family is not None:
                raise ValueError(f'Family {family} is already excluded before SMT')
            rows.append(dict(total_literals=26, first_index=first, tables=size,
                             clauses=lc.family_text(block), family=family,
                             subterms_and_probes=size-residual, ground=residual))
        first += size
    if smt_family is not None:
        raise ValueError(f'No such family: {smt_family}')
    if not rows or sum(r['subterms_and_probes'] + r['ground'] for r in rows) != first:
        raise RuntimeError('Incomplete tier-26 exclusion')
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--smt-family', type=int, help='emit the nine-leaf SMT-LIB query for a residual family')
    parser.add_argument('--output', type=Path, help='write CSV or SMT-LIB to this file (default stdout)')
    args = parser.parse_args()
    try:
        result = investigate(args.smt_family)
    except ValueError as error:
        parser.error(str(error))
    # Resolve the entire tier before opening the published file for writing.
    output = args.output.open('w', newline='') if args.output else sys.stdout
    try:
        if isinstance(result, str):
            output.write(result)
        else:
            writer = csv.DictWriter(output, result[0].keys(), lineterminator='\n')
            writer.writeheader()
            writer.writerows(result)
            print(f"{len(result)} families, {sum(r['tables'] for r in result):,} tables excluded, "
                  f"{sum(r['ground'] for r in result):,} checked by ground SMT", file=sys.stderr)
    finally:
        if args.output:
            output.close()


if __name__ == '__main__':
    main()
