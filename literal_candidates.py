#!/usr/bin/env python3
"""Enumerate exact-cost linear Δ/application tables passing necessary conditions for universality."""
import argparse
import csv
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, groupby
import json
import re
from math import comb, gcd, perm, prod
from pathlib import Path
import sys

# Compact preorder patterns: A is binary application, D is Δ, X is a fresh hole.
# The order of holes in the LHS gives the rule its canonical parameter names.
A, D, X = 'A', 'D', 'X'
# The nine-clause table in proposals/SharedDispatch.lean supplies this upper bound.
PROVED_UPPER = 162
# The tier-24 and tier-26 investigations regenerate their inputs independently.
PROVED_LOWER = 28


def generative_shapes(n):
    if n == 1:
        yield D
        yield X
    else:
        for left in range(1, n):
            for p in shapes(left):
                for q in shapes(n - left):
                    yield A + p + q


@lru_cache(None)
def small_shapes(n):
    return tuple(generative_shapes(n))


def shapes(n):
    return small_shapes(n) if n <= 6 else generative_shapes(n)


def split(p):
    """The two subtrees of a preorder application."""
    pending = 1
    for i in range(1, len(p)):
        pending += 1 if p[i] == A else -1
        if not pending:
            return p[1:i + 1], p[i + 1:]
    raise ValueError('Incomplete application')


def triple(p):
    fields = []
    while p.startswith(A):
        p, arg = split(p)
        fields.append(arg)
    return tuple(reversed(fields)) if len(fields) == 3 else None


def restrict(p, tag):
    """Residual child patterns when p is matched against native L, S, or F."""
    if p == X:
        return (X,) * tag
    if p == D:
        return () if tag == 0 else None
    if tag == 0:
        return None
    left, right = split(p)
    if tag == 1:
        return (right,) if left in (X, D) else None
    if left == X:
        return X, right
    if left != D:
        head, child = split(left)
        if head in (D, X):
            return child, right
    return None


@lru_cache(maxsize=8192)
def covers(rows):
    """Exact union coverage of a product of native L/S/F trees, allowing overlaps."""
    if not rows:
        return False
    if any(all(p == X for p in row) for row in rows):
        return True
    i = next(i for i, p in enumerate(next(iter(rows))) if p != X)
    for tag in range(3):
        branch = {row[:i] + rest + row[i + 1:] for row in rows
                  if (rest := restrict(row[i], tag)) is not None}
        if not covers(frozenset(branch)):
            return False
    return True


def catalan(n):
    return comb(2 * n, n) // (n + 1)


@dataclass(frozen=True, order=True)
class Clause:
    half: int
    lhs: str

    @property
    def holes(self):
        return self.lhs.count(X)

    @property
    def rhs_deltas(self):
        return self.half - self.lhs.count(A)

    @property
    def change(self):
        return self.rhs_deltas - self.lhs.count(D)

    @property
    def exit(self):
        return self.holes + self.rhs_deltas == 1

    @property
    def possibilities(self):
        n = self.holes + self.rhs_deltas
        return catalan(n - 1) * perm(n, self.holes)


def generate_clauses(half):
    for leaves in range(4, half + 2):
        for lhs in shapes(leaves):
            # Three successive left edges somewhere are necessary to protect every native tree.
            if 'AAA' not in lhs:
                continue
            clause = Clause(half, lhs)
            if clause.holes + clause.rhs_deltas == 0:
                continue
            if triple(lhs) == (X, X, X):
                continue  # This one rule would cover every innermost redex, with one fixed sign.
            yield clause


@lru_cache(None)
def small_clauses(half):
    return tuple(generate_clauses(half))


def clauses(half):
    return small_clauses(half) if half <= 7 else generate_clauses(half)


def common_instance(p, q):
    """Smallest closed root overlap of two independent linear patterns."""
    if p == X:
        return q.replace(X, D)
    if q == X:
        return p.replace(X, D)
    if p == D or q == D:
        return D if p == q else None
    a, b = split(p)
    x, y = split(q)
    left = common_instance(a, x)
    right = common_instance(b, y)
    return A + left + right if left is not None and right is not None else None


def bindings(pattern, instance):
    if pattern == X:
        yield instance
    elif pattern != D:
        for p, t in zip(split(pattern), split(instance), strict=True):
            yield from bindings(p, t)


def forced_native(clause, instance):
    # Any ordering and bracketing adds at most leaves−1 arguments to an operand.
    operands = list(bindings(clause.lhs, instance))
    if any('AAA' in t for t in operands):
        return False
    max_head_arity = max((len(t) - len(t.lstrip(A)) for t in operands), default=0)
    return clause.holes + clause.rhs_deltas - 1 + max_head_arity <= 2


@lru_cache(maxsize=8192)
def inconsistent_pair(p, q):
    if p.change == q.change:
        return False
    instance = common_instance(p.lhs, q.lhs)
    return (instance is not None and forced_native(p, instance) and forced_native(q, instance))


def eligible(group):
    if not any(c.exit for c in group) or gcd(*(c.change for c in group)) != 1:
        return False
    if not any(c.change > 0 for c in group) or not any(c.change < 0 for c in group):
        return False
    if any(inconsistent_pair(p, q) for p, q in combinations(group, 2)):
        return False
    patterns = [(c.change, p) for c in group if (p := triple(c.lhs)) is not None]
    return (covers(frozenset(p for _, p in patterns))
            and not covers(frozenset(p for d, p in patterns if d <= 0))
            and not covers(frozenset(p for d, p in patterns if d >= 0)))


def partitions(total, count, least=3):
    if count == 1:
        if total >= least:
            yield (total,)
        return
    for k in range(least, total // count + 1):
        for tail in partitions(total - k, count - 1, k):
            yield (k, *tail)


def structural_blocks(total):
    """Generate the original shape/size search, independently of later tier exclusions."""
    if total % 2 or total < 22:
        return
    def extend(costs, group):
        if not costs:
            if eligible(group):
                yield tuple((c, len(tuple(repeats))) for c, repeats in groupby(group))
            return
        for c in clauses(costs[0]):
            if group and c < group[-1]:
                continue
            if group and c == group[-1] and group.count(c) >= c.possibilities:
                continue
            yield from extend(costs[1:], (*group, c))
    for count in range(3, total // 6 + 1):
        for costs in partitions(total // 2, count):
            if costs[-1] >= 5:
                yield from extend(costs, ())


def nonexit_cover(block):
    """Do rules with application right sides already cover every saturated native triple?"""
    return covers(frozenset(p for c, _ in block if not c.exit and (p := triple(c.lhs)) is not None))


def pure_rule(block):
    """A pure variable/application rule contradicts finite native lookup or accessibility."""
    return any(D not in c.lhs and c.rhs_deltas == 0 for c, _ in block)


def screened_blocks(total):
    """Apply the two whole-family obstructions, independently of the global floor."""
    for block in structural_blocks(total):
        if not nonexit_cover(block) and not pure_rule(block):
            yield block


def blocks(total):
    if total >= PROVED_LOWER:
        yield from screened_blocks(total)


def choose_indices(n, k, rank):
    """Unrank a lexicographic k-subset without traversing preceding subsets."""
    result = []
    low = 0
    for remaining in range(k, 0, -1):
        base = comb(n - low, remaining)
        lo, hi = low, n - remaining
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if base - comb(n - mid, remaining) <= rank:
                lo = mid
            else:
                hi = mid - 1
        rank -= base - comb(n - lo, remaining)
        result.append(lo)
        low = lo + 1
    return result


def tree_at(leaves, rank):
    if len(leaves) == 1:
        return leaves[0]
    for i in range(1, len(leaves)):
        right = catalan(len(leaves) - i - 1)
        size = catalan(i - 1) * right
        if rank < size:
            a, b = divmod(rank, right)
            return ['app', tree_at(leaves[:i], a), tree_at(leaves[i:], b)]
        rank -= size
    raise ValueError('Tree rank out of bounds')


def lhs_json(p):
    tokens, holes = iter(p), iter(range(p.count(X)))
    def node():
        head = next(tokens)
        if head == A:
            return ['app', node(), node()]
        return 'Delta' if head == D else ['var', 'v' + str(next(holes))]
    return node()


def rhs_json(c, rank):
    k = c.holes
    n = k + c.rhs_deltas
    shape, labels = divmod(rank, perm(n, k))
    positions = list(range(n))
    leaves = ['Delta'] * n
    for i in range(k):
        choice, labels = divmod(labels, perm(n - i - 1, k - i - 1))
        leaves[positions.pop(choice)] = ['var', 'v' + str(i)]
    return tree_at(leaves, shape)


def block_size(block):
    return prod(comb(c.possibilities, n) for c, n in block)


def table_at(block, rank):
    rules = []
    for c, n in block:
        rank, sub = divmod(rank, comb(c.possibilities, n))
        for i in choose_indices(c.possibilities, n, sub):
            rules.append(dict(name=f'r{len(rules)}', lhs=lhs_json(c.lhs), rhs=rhs_json(c, i)))
    return dict(rules=rules)


def encode(t, names, bind):
    if t == 'Delta':
        return D, ()
    if isinstance(t, list) and len(t) == 2 and t[0] == 'var' and isinstance(t[1], str):
        if bind and t[1] not in names:
            names[t[1]] = len(names)
        if t[1] not in names:
            raise ValueError('Unbound RHS variable')
        return X, (names[t[1]],)
    if not isinstance(t, list) or len(t) != 3 or t[0] != 'app':
        raise ValueError('Expected Δ, application or a rule variable')
    p, a = encode(t[1], names, bind)
    q, b = encode(t[2], names, bind)
    return A + p + q, a + b


def tree_rank(p):
    if p[0] != A:
        return 0
    l, r = split(p)
    n = p.count(A) + 1
    i = l.count(A) + 1
    before = sum(catalan(j - 1) * catalan(n - j - 1) for j in range(1, i))
    return before + tree_rank(l) * catalan(n - i - 1) + tree_rank(r)


def rhs_rank(c, rhs, variables):
    leaves = [symbol for symbol in rhs if symbol != A]
    free = list(range(len(leaves)))
    order = dict(zip(variables, (i for i, sym in enumerate(leaves) if sym == X), strict=True))
    n, k = len(leaves), c.holes
    rank = tree_rank(rhs) * perm(n, k)
    for i in range(k):
        j = free.index(order[i])
        rank += j * perm(n - i - 1, k - i - 1)
        free.pop(j)
    return rank


def family_text(block):
    return ' '.join(f'{n}*{c.lhs}:{c.rhs_deltas}' for c, n in block)


def parse_family(text, upper):
    group = []
    for item in text.split():
        m = re.fullmatch(r'([1-9][0-9]*)\*([ADX]+):([0-9]+)', item)
        if not m:
            raise ValueError('Expected multiplicity*preorder-LHS:RHS-deltas')
        count, lhs, dr = int(m[1]), m[2], int(m[3])
        open_slots = 1
        for symbol in lhs:
            if open_slots == 0:
                raise ValueError('Trailing LHS syntax')
            open_slots += 1 if symbol == A else -1
        c = Clause(lhs.count(A) + dr, lhs)
        if (open_slots or 'AAA' not in lhs or triple(lhs) == (X, X, X)
                or c.holes + dr == 0 or 2 * c.half * count > upper or count > c.possibilities):
            raise ValueError('Ineligible clause family')
        group.extend([c] * count)
    total = 2 * sum(c.half for c in group)
    if not PROVED_LOWER <= total <= upper or len(group) < 3 or not eligible(group):
        raise ValueError('Family is outside the candidate list')
    block = tuple((c, len(tuple(g))) for c, g in groupby(sorted(group)))
    if nonexit_cover(block) or pure_rule(block):
        raise ValueError('Family violates a necessary semantic condition')
    if any(n > c.possibilities for c, n in block):
        raise ValueError('Multiplicity exceeds distinct RHS choices')
    return total, block


def inspect(table):
    group, distinct, indices = [], set(), {}
    for r in table['rules']:
        names = {}
        lhs, a = encode(r['lhs'], names, True)
        rhs, b = encode(r['rhs'], names, False)
        if len(a) != len(names) or sorted(a) != sorted(b):
            raise ValueError('Rules must transfer each variable exactly once')
        key = (lhs, rhs, b)
        if key in distinct:
            raise ValueError('Duplicate primitive modulo variable renaming')
        distinct.add(key)
        clause = Clause(lhs.count(A) + rhs.count(D), lhs)
        group.append(clause)
        indices.setdefault(clause, []).append(rhs_rank(clause, rhs, b))
    total = 2 * sum(c.half for c in group)
    ok = (len(group) >= 3 and total >= PROVED_LOWER
          and all('AAA' in c.lhs and triple(c.lhs) != (X, X, X) for c in group)
          and eligible(group))
    block = tuple((c, len(ids)) for c, ids in sorted(indices.items()))
    ok = ok and not nonexit_cover(block) and not pure_rule(block)
    rank, stride = 0, 1
    for c, k in block:
        start, subset = 0, 0
        for i, index in enumerate(sorted(indices[c])):
            subset += comb(c.possibilities - start, k - i) - comb(c.possibilities - index, k - i)
            start = index + 1
        rank += stride * subset
        stride *= comb(c.possibilities, k)
    return total, ok, block, rank


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--total', type=int, help='inspect exactly this total literal count')
    mode.add_argument('--family', help='address one family directly using its clauses field')
    mode.add_argument('--check', type=Path, help='test an expanded table for membership')
    output = parser.add_mutually_exclusive_group()
    output.add_argument('--blocks', action='store_true', help='write the exact tier as a CSV of RHS families')
    output.add_argument('--count', action='store_true', help='count without expanding right sides')
    parser.add_argument('--offset', type=int, default=0, help='skip this many tables of the selected total')
    parser.add_argument('--limit', type=int, help='maximum number of JSON lines to emit')
    args = parser.parse_args()
    if args.offset < 0 or (args.limit is not None and args.limit < 0):
        parser.error('pagination bounds must be nonnegative')
    upper = PROVED_UPPER
    if args.check:
        if args.count or args.blocks or args.offset or args.limit is not None:
            parser.error('--check takes only a table file')
        total, valid, block, rank = inspect(json.loads(args.check.read_text()))
        included = valid and total <= upper
        result = dict(total_literals=total, lower_bound=PROVED_LOWER, incumbent=upper, in_candidate_list=included)
        if included:
            result.update(clauses=family_text(block), index_within_family=rank)
        print(json.dumps(result))
        return
    if args.family is not None:
        try:
            total, block = parse_family(args.family, upper)
        except ValueError as error:
            parser.error(str(error))
        families = (block,)
    else:
        total = args.total
        families = blocks(total)
    if not 0 <= total <= upper:
        parser.error(f'the global minimum search covers costs from 0 through the known upper bound {upper}')
    if args.blocks:
        if args.offset or args.limit is not None:
            parser.error('--blocks describes the entire tier')
        writer = csv.writer(sys.stdout, lineterminator='\n')
        writer.writerow(['total_literals', 'first_index', 'tables', 'clauses'])
        start = 0
        for block in families:
            size = block_size(block)
            writer.writerow([total, start, size, family_text(block)])
            start += size
        return
    if args.count:
        if args.offset or args.limit is not None:
            parser.error('--count computes the full tier')
        print(json.dumps(dict(total_literals=total, candidates=sum(map(block_size, families)))))
        return
    offset, remaining = args.offset, args.limit
    if remaining == 0:
        return
    for block in families:
        size = block_size(block)
        if offset >= size:
            offset -= size
            continue
        stop = size if remaining is None else min(size, offset + remaining)
        for i in range(offset, stop):
            print(json.dumps(table_at(block, i), separators=(',', ':')))
        if remaining is not None:
            remaining -= stop - offset
            if remaining == 0:
                return
        offset = 0


if __name__ == '__main__':
    main()
