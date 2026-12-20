"""Exhaustive small tests of Appendix A.4. No project code is imported."""
from itertools import combinations, permutations, product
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
    assert positive.bit_count() >= (q-1)*q**(n-2)
    # For every negative and every one- or two-element set, recover at
    # most one original positive by independently restoring line roots.
    index = {x:i for i,x in enumerate(xs)}
    charged = [0] * len(xs)
    def positive_at(x):
        return (positive >> index[x]) & 1

    for i,y in enumerate(xs):
        if positive_at(y):
            continue
        roots = {}
        for j in range(n):
            hits = [b for b in range(q) if positive_at(y[:j]+(b,)+y[j+1:])]
            assert len(hits) <= 1
            if hits:
                roots[j] = hits[0]
        for size in (1, 2):
            for changed in combinations(roots, size):
                x = tuple(roots[j] if j in changed else a for j,a in enumerate(y))
                if positive_at(x):
                    charged[i] |= 1 << index[x]
        assert charged[i].bit_count() <= n+comb(n, 2)

    def restored(E):
        result = 0
        while E:
            bit = E & -E
            result |= charged[bit.bit_length()-1]
            E ^= bit
        return result
    checks, examples, cells = 0, 0, 0
    coeff = n + comb(n, 2)
    for code in encodings:
        examples += 1
        ordinary = all(list(seq) == list(range(q)) for seq in code)
        # Thin products are counted together, before seeing the error set.
        thin = [0] * (m+1)
        free = [[sum(1 << j for j, x in enumerate(xs) if x[i] == b)
                 for b in range(q)] for i in range(n)]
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
            varying = sum(not any(part & mask == part for mask in row) for row in free)
            if varying <= 1:
                thin[t] |= part
            else:
                assert not ((part & positive) & ~restored(err))
            groups[t][err] = groups[t].get(err, 0) | (part & positive)
        visit(0, 0, all_points)
        seen = 0
        for T, row in enumerate(thin):
            seen |= row
            assert seen.bit_count() <= q * sum(comb(m,i) for i in range(T+1))
            if ordinary:
                assert seen.bit_count() <= n*q*(w+1)**(n-1)*2**T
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
                assert reach.bit_count() <= q * base + coeff * E
                if ordinary:
                    assert reach.bit_count() <= n*q*(w+1)**(n-1)*2**T + coeff * E
                checks += 1
            if not allowance:
                break
            allowance = (allowance - 1) & negatives
    print(f"n={n}, q={q}, legal={len(xs)}, positive={positive.bit_count()}, "
          f"codes={examples}, nonempty patterns={cells}, unions checked={checks}")


if __name__ == "__main__":
    check(2, 3, product(permutations(range(4), 3), repeat=2))
    check(4, 5, [[tuple(range(5))]*4, [(0, 3, 4, 6, 7)]*4])
    # A set of s tested binary digits that isolates a residue puts
    # it in the last 2^s positions, even for non-prime alphabet sizes.
    distinct = 0
    for q in range(2, 130):
        w = (q-1).bit_length()
        for mask in range(2**w):
            bins = {}
            for x in range(q):
                bins.setdefault(x & mask, []).append(x)
            for group in bins.values():
                if len(group) == 1:
                    distinct += 1
                    assert q-1-group[0] < 2**mask.bit_count()
    print(f"PASS. Checked {distinct} isolated ordinary residues. "
          "All patterns and thin unions checked. Full error-set enumeration for n=2.")
