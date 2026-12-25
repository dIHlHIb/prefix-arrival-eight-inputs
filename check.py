"""Reproduce the finite proof in paper.tex, using Python 3.9+.

Internally a gate is (first input, first input of right child, last input),
with inclusive endpoints indexed from 0. Only the text witness is one-based.
All costs and path lengths are integers. Infinity marks an empty minimum.
"""
from collections import Counter
from functools import lru_cache
from math import inf
from pathlib import Path

A = (5, 4, 3, 2, 0, 0, 1, 6)
D = 7
W = tuple(D - x for x in A)

# Regression targets (matrix count, distinct all-output vectors, trace
# count, distinct final-tree vectors). No target guides either enumeration.
COUNTS = {
    2: (1, 1, 1, 1),
    3: (2, 2, 2, 2),
    4: (7, 6, 5, 5),
    5: (43, 25, 15, 14),
    6: (471, 113, 53, 42),
    7: (9296, 567, 217, 132),
    8: (332632, 2971, 1011, 429),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def matrices(n):
    """Build rows in order, from the diagonal toward column zero."""
    present = {(i, i) for i in range(n)}
    gates = []

    def extend(end, right):
        if end == n:
            yield tuple(gates)
        elif right == 0:
            yield from extend(end + 1, end + 1)
        else:
            # Each earlier start needs exactly this left companion.
            for start in range(right):
                if (start, right - 1) in present:
                    present.add((start, end))
                    gates.append((start, right, end))
                    yield from extend(end, start)
                    gates.pop()
                    present.remove((start, end))

    yield from extend(1, 1)


def paths(n, gates):
    """Longest distance from each input to any output, by reverse traversal."""
    dist = {(0, x): 0 for x in range(n)}
    for i, k, r in reversed(gates):
        length = dist[i, r] + 1
        for child in ((i, k - 1), (k, r)):
            dist[child] = max(dist.get(child, 0), length)
    return tuple(dist[x, x] for x in range(n))


def traces(l, r, d, context):
    """All Lin-DP traces ignoring arrival tests, with root deadline zero.

    Each context entry stores the start and the relative deadline of a block.
    Yield final-tree depths measured from the root and all new gates.
    """
    if l == r:
        yield (-d,), ()
        return
    m = len(context)
    for k in range(l + 1, r + 1):
        for hl, left in traces(l, k - 1, d - 1, context):
            for j in (range(1, m + 1) if m else (0,)):
                blocks = context
                if j and j < m:
                    start, time = context[j - 1]
                    previous = context[j - 2][1] if j > 1 else 0
                    if time + 1 >= previous:
                        continue
                    blocks = context[:j - 1] + ((start, time + 1),)
                new = blocks + ((l, d - 1),)
                joins = tuple((new[t][0], new[t + 1][0], k - 1)
                              for t in reversed(range(j)))
                for hr, right in traces(k, r, d - 1, new):
                    yield hl + hr, left + joins + right + ((l, k, r),)


def fits(h, w):
    return len(h) == len(w) and all(x <= y for x, y in zip(h, w))


def minimum(costs, w):
    return min((cost for h, cost in costs.items() if fits(h, w)), default=inf)


def replay():
    """Independently compute forward arrival times on the supplied rows."""
    rows = Path(__file__).with_name('witness.txt').read_text(encoding='ascii')
    rows = [tuple(int(x) - 1 for x in row.split()) for row in rows.splitlines()]
    require(len(rows) == len(A), 'wrong number of rows')
    gates, times, outputs = [], {}, []
    for r, starts in enumerate(rows):
        require(starts and starts[0] == 0 and starts[-1] == r, ('endpoints', r))
        times[r, r] = A[r]
        for i, k in reversed(list(zip(starts, starts[1:]))):
            require(0 <= i < k <= r and (i, k - 1) in times, ('companion', i, k, r))
            times[i, r] = 1 + max(times[i, k - 1], times[k, r])
            gates.append((i, k, r))
        outputs.append(times[0, r])
    require(len(gates) == 14 and outputs == [5, 6, 7, 6, 7, 7, 6, 7], 'witness')
    require(paths(8, gates) == W, 'witness depths')
    require(sum(2**x for x in A) == 2**D, 'tree weights')
    ripple = A[0]
    for x in A[1:]:
        ripple = max(ripple, x) + 1
    require(ripple == 12 and len(gates) + D - (7 + ripple) == 2, 'deficiency')
    print('Witness outputs', *outputs, '  gates', len(gates), '  deficiency 2')
    return tuple(gates)


def compare(n, witness):
    """Test every matrix requirement vector against all Lin-DP traces."""
    dp, pending = {}, {}
    count = 0
    for h, gates in traces(0, n - 1, 0, ()):
        count += 1
        require(len(set(gates)) == len(gates), 'repeated gate')
        key = frozenset(gates)
        require(pending.setdefault(key, h) == h, 'inconsistent tree')
        dp[h] = min(dp.get(h, inf), len(gates))

    opt, feasible = {}, Counter()
    total = 0
    for gates in matrices(n):
        total += 1
        h = paths(n, gates)
        opt[h] = min(opt.get(h, inf), len(gates))
        # Match the entire gate set, including splits, for every trace.
        key = frozenset(gates)
        if key in pending:
            require(pending.pop(key) == h, 'tree vs all-output depths')
        if n == 8 and fits(h, W):
            feasible[len(gates)] += 1
            if len(gates) == 14:
                require(gates == witness, 'distinct optimum')
    require(not pending, 'trace outside the matrix model')
    require((total, len(opt), count, len(dp)) == COUNTS[n], ('enumeration', n))

    misses = [(h, c, minimum(dp, h)) for h, c in opt.items() if minimum(dp, h) > c]
    print(f'{n} {total:9d} {len(opt):8d} {count:8d} {len(dp):7d} {len(misses):7d}')
    require(misses == ([] if n < 8 else [(W, 14, 15)]), ('misses', n, misses))
    if n == 8:
        require(feasible == Counter(dict(enumerate([1, 7, 27, 53, 55, 31, 9, 1], 14))),
                ('feasible sizes', feasible))
        require([h for h in dp if fits(h, W)] == [W], 'forced tree')
        print('Feasible counts by size', sorted(feasible.items()))
        print('Uncovered pair and Lin cost', misses[0])
    return opt, dp


def lin(a, deadline):
    """Second computation for specific instances using absolute levels.

    Enumerate groupings, fold each suffix right to left, and test strict
    order directly. No symbolic depth vectors or matrix data are used.
    """
    @lru_cache(None)
    def solve(first, last, d, old):
        if first == last:
            return 0 if a[first] <= d else inf
        best = inf
        for cut in range(first, last):
            left = solve(first, cut, d - 1, old)
            if left == inf:
                continue
            for j in (range(1, len(old) + 1) if old else (0,)):
                if j:
                    t = old[-1]
                    for x in reversed(old[j - 1:-1]):
                        t = max(x, t) + 1
                    nxt = old[:j - 1] + (t, d - 1)
                else:
                    nxt = (d - 1,)
                if all(x > y for x, y in zip((deadline,) + nxt, nxt)):
                    right = solve(cut + 1, last, d - 1, nxt)
                    best = min(best, 1 + j + left + right)
        return best

    return solve(0, len(a) - 1, deadline, ())


def tests(opt, dp):
    """Check endpoints of the exceptional region, shifts and padding."""
    def check_budget(w, expected):
        pair = minimum(opt, w), minimum(dp, w)
        require(pair == expected, ('budget', w, pair, expected))
        cap = max(w)
        a = tuple(cap - x for x in w)
        require(lin(a, cap) == pair[1], ('absolute DP', a, cap))
        return pair

    print('At W, optimum and Lin', check_budget(W, (14, 15)))
    for i, v in enumerate((11, 13, 13, 14, 14, 14, 14, 12)):
        relaxed = tuple(x + int(i == j) for j, x in enumerate(W))
        result = check_budget(relaxed, (v, 15 if i in (4, 5, 6) else v))
        print('Relax position', i + 1, result)
    check_budget((2, 3, 4, 5, 7, 7, 7, 1), (14, 15))
    check_budget((2, 3, 4, 5, 87, 700, 9, 1), (14, 15))
    check_budget((3,) * 8, (12, 12))
    check_budget((2,) * 8, (inf, inf))
    require(lin(tuple(x + 37 for x in A), D + 37) == 15, 'time shift')
    require(lin(A, D - 1) == inf, 'impossible budget')
    a, cap, value = A, D, 15
    for _ in range(2):
        value += len(a)
        a, cap = (cap,) + a, cap + 1
        require(lin(a, cap) == value, 'padded DP')
        print('Padded width', len(a), 'Lin', value)


def main():
    witness = replay()
    print('n  matrices  vectors   traces   trees  misses')
    for n in range(2, 9):
        opt, dp = compare(n, witness)
    tests(opt, dp)
    print('All checks passed.')


if __name__ == '__main__':
    main()
