"""Independent finite checks using rational arithmetic. Requires Python 3.10 or later."""
import json
from fractions import Fraction as Q
from itertools import product
from math import perm, prod


def require(cond, *why):
    if not cond:
        raise ArithmeticError(why)


def palettes():
    cases = assignments = 0
    for s in range(1, 6):
        for m in range(s + 1):
            for k in range(7):
                for d in (1, 2, 256):
                    # Multiply through by d^k, so the counts below are all integers.
                    total = 0
                    for word in product(range(s), repeat=k):
                        counts = [word.count(j) for j in range(m)]
                        total += prod(counts) * d ** (k - sum(counts) + m)
                        assignments += 1
                    observed = Q(total, (s * d) ** k)
                    damping = Q((s - m) * d + m, s * d)
                    theoretical = Q(perm(k, m), s ** m) * damping ** max(k - m, 0)
                    require(observed == theoretical, s, m, k, d)
                    cases += 1
    return dict(cases=cases, assignments=assignments)


def ternary():
    x = 3 ** 11
    signs = [0] * (x + 1)
    sums = [0] * (x + 1)
    digit_counts = [0] * (x + 1)
    for i in range(1, x + 1):
        n = i
        while n % 3 == 0:
            n //= 3
        signs[i] = 1 if n % 3 == 1 else -1
        sums[i] = sums[i - 1] + signs[i]
        digit_counts[i] = digit_counts[i // 3] + (i % 3 == 1)
        require(sums[i] == digit_counts[i], i)
    values = []
    for k in range(12):
        n = 3 ** k
        c = sum(signs[j] * signs[n - j] for j in range(1, n))
        m = sum(sums[j] * sums[n - 1 - j] for j in range(n))
        require(c == 1 - n and 9 * m == n * k * (k + 2), k)
        if k <= 7:
            direct = sum((n - h) * sum(signs[i] * signs[h - i] for i in range(1, h))
                         for h in range(2, n))
            require(m == direct, k, m, direct)
        values.append([n, c, m])
    return values


def square_pairs():
    cases = 0
    for primes in [(2,), (2, 3), (2, 3, 5), (3, 5, 7)]:
        period = prod(p * p for p in primes)
        passed = [all(n % (p * p) for p in primes) for n in range(period)]
        for n in range(1, 121):
            count = sum(passed[i] and passed[(n - i) % period] for i in range(period))
            expected = prod(p * p - (2 if n % (p * p) else 1) for p in primes)
            require(count == expected, primes, n)
            cases += 1
    return cases


if __name__ == "__main__":
    print(json.dumps(dict(occupancy=palettes(), square_periods=square_pairs(),
                          ternary_N_C_Cesaro=ternary()), indent=2))
