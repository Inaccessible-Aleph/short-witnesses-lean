"""Exhaustive small tests of Appendix A.4. No project code is imported."""
from itertools import permutations, product
from math import comb


def check(n, q, encodings):
    w = (q - 1).bit_length()
    m = n * w
    xs = list(product(range(q), repeat=n))
    positive = sum(1 << k for k, x in enumerate(xs) if
        sum( (-1)**((i & j).bit_count()) * u * v for i, u in enumerate(x)
            for j, v in enumerate(x) if i != j ) % q == 0)
    all_points = (1 << len(xs)) - 1
    negatives = all_points ^ positive
    assert positive.bit_count() >= q**(n-2)
    checks, examples, cells = 0, 0, 0
    ball = n*(q-1)+comb(n, 2)*(q-1)**2
    for code in encodings:
        examples += 1
        ones = [sum(1 << k for k, x in enumerate(xs) if (code[i][x[i]] >> j) & 1)
                for i in range(n) for j in range(w)]
        # Enumerate every ternary pattern (free/zero/one). A pattern describes a
        # product of symbol sets, including when some encodings are invalid.
        groups = [dict() for _ in range(m+1)]
        masks = [all_points, *ones]
        def visit(i, t, part):
            nonlocal cells
            if not part:
                return
            if i < m:
                visit(i+1, t, part)
                visit(i+1, t+1, part & masks[i+1])
                visit(i+1, t+1, part & ~masks[i+1])
                return
            cells += 1
            err = part & negatives
            assert part.bit_count() <= max(q, 4 * err.bit_count())
            groups[t][err] = groups[t].get(err, 0) | (part & positive)
        visit(0, 0, all_points)
        if n != 2:
            continue
        # For every error allowance as a set of words, take the union of ALL
        # patterns whose false positives are contained in that set.
        allowance = negatives
        while True:
            reach = errors = base = d = 0
            for T, group in enumerate(groups):
                for e, good in group.items():
                    if e & ~allowance == 0:
                        reach |= good
                        errors |= e
                E = errors.bit_count()
                base += comb(m, T)
                d += comb(m, T) * 2**T
                assert reach.bit_count() <= d * max(q, 4*E)
                assert reach.bit_count() <= q * base + ball * E
                checks += 1
            if not allowance:
                break
            allowance = (allowance - 1) & negatives
    print(f"n={n}, q={q}, legal={len(xs)}, positive={positive.bit_count()}, "
          f"codes={examples}, nonempty patterns={cells}, unions checked={checks}")


if __name__ == "__main__":
    check(2, 3, product(permutations(range(4), 3), repeat=2))
    check(4, 5, [[tuple(range(5))]*4, [(0, 3, 4, 6, 7)]*4])
    print("PASS. Exhaustive over the indicated patterns. Only n=2 checks unions.")
