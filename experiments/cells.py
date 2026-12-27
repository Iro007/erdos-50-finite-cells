"""Exact simultaneous window test for the two cells in Erdős 50.

All endpoints are encoded in units of 1/lcm(1,...,max_cutoff).
Every reported search covers all real 0 < x < 1, including atom centers.
A pass or failure on a finite block does not decide convergence.
"""

import argparse
from bisect import bisect_left, bisect_right
from fractions import Fraction
from heapq import merge
from itertools import accumulate
from math import isqrt, lcm


def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def include_prime(atoms, p):
    # The selected bit has one residue, the unselected bit has p-1.
    selected = ((u // p * (p - 1), count) for u, count in atoms)
    absent = ((u, count * (p - 1)) for u, count in atoms)
    return list(merge(selected, absent))


def cuts(points, radius, lo, hi):
    # For an atom u, the right cell accepts x in (u-r,u], the left
    # cell accepts (u,u+r]. All three transitions occur AFTER a cut.
    def shifted(offset):
        start = bisect_right(points, lo - offset)
        end = bisect_left(points, hi - offset)
        for i in range(start, end):
            yield points[i] + offset

    yield from merge(shifted(-radius), shifted(0), shifted(radius))
    yield hi


def refine(cells, atoms, cutoff, unit, period, tolerance):
    points = [u for u, _ in atoms]
    prefix = list(accumulate((w for _, w in atoms), initial=0))
    assert prefix[-1] == period and unit % period == 0
    scale = (unit // period) * cutoff
    step = unit // cutoff
    for lo, hi, old_min, old_max in cells:
        for x in cuts(points, step, lo, hi):
            if x == lo:
                continue
            center = bisect_left(points, x)
            left = scale * (prefix[center] - prefix[bisect_left(points, x-step)])
            right = scale * (prefix[bisect_left(points, x+step)] - prefix[center])
            lower = min(old_min, left, right)
            upper = max(old_max, left, right)
            if lower > 0 and upper * tolerance.denominator <= lower * tolerance.numerator:
                yield lo, x, lower, upper
            lo = x


def direct(unit, n, x):
    # Independent average over integers in one full period, for small n.
    primes = [p for p in range(2, n+1) if prime(p)]
    period = lcm(*primes)
    left = right = 0
    for k in range(period):
        u = unit
        for p in primes:
            if k % p == 0:
                u = u // p * (p-1)
        left += x - unit//n <= u < x
        right += x <= u < x + unit//n
    return sorted([left*n*unit//period, right*n*unit//period])


def test_endpoints():
    unit = lcm(*range(1, 12))
    atoms = [(unit, 1)]
    period = 1
    for n in range(2, 12):
        if prime(n):
            atoms = include_prime(atoms, n)
            period *= n
        cells = [(0, unit, unit*n, 0)]
        result = list(refine(cells, atoms, n, unit, period, Fraction(10**6)))
        transitions = {u+k*unit//n for u, _ in atoms for k in (-1, 0, 1)}
        for x in transitions | {v+1 for v in transitions}:
            if 0 < x <= unit:
                expected = direct(unit, n, x)
                found = [[a,b] for lo, hi, a, b in result if lo < x <= hi]
                assert found == ([expected] if expected[0] else [])


def search(start, end, tolerance):
    unit = lcm(*range(1, end+1))
    atoms = [(unit, 1)]
    period = 1
    cells = [(0, unit, unit*end, 0)]
    for n in range(2, end+1):
        if prime(n):
            atoms = include_prime(atoms, n)
            period *= n
        if n < start:
            continue
        cells = list(refine(cells, atoms, n, unit, period, tolerance))
        if not cells:
            print(f"{start}..{n}  no surviving center for ratio <= {tolerance}")
            return
        if n in (start, end) or n % 5 == 0:
            length = sum(hi-lo for lo, hi, _, _ in cells)
            print(f"{start}..{n}  cells={len(cells)}  total_length={length/unit:.9g}")
    lo, hi, lower, upper = min(cells, key=lambda c: Fraction(c[3], c[2]))
    print("One minimizing piece (lo, hi] intersected with (0,1)")
    print(Fraction(lo, unit), Fraction(hi, unit))
    print("Minimum ratio", Fraction(upper, lower), "~", upper/lower)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("start", type=int, nargs="?", default=20)
    parser.add_argument("end", type=int, nargs="?", default=60)
    parser.add_argument("tolerance", type=Fraction, nargs="?", default=Fraction(3, 2))
    args = parser.parse_args()
    if not 2 <= args.start <= args.end or args.tolerance < 1:
        parser.error("require 2 <= start <= end and tolerance >= 1")
    test_endpoints()
    search(args.start, args.end, args.tolerance)
