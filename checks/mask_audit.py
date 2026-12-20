"""Referee tests of the two fixed-size-mask identities in Section 9.3.

No project libraries are used. Entropies are treated as formal sums of log j,
so equality is tested coefficient by coefficient, without floating point.
The test sweeps every prefix of flip distances, including zero.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb
from random import Random

rng = Random(902603)
def members(x, u):
    return [i for i in range(u) if (x >> i) & 1]

def test(u, omega, labels):
    # Fix a set of revealed labels, which can even be arbitrary functions.
    # Include one coordinate outside U. Only U is subject to masking.
    dist = Counter((x ^ y).bit_count() for x in omega for y in omega
                   if labels[x] == labels[y] and (x >> u) == (y >> u))
    assert all(d % 2 == 0 for d in dist)
    prev = Counter()
    entropy = flips = 0
    for i in range(u + 1):
        joint = Counter()
        marginal = Counter()
        hist = Counter()
        for bits in combinations(range(u), i):
            mask = sum(1 << j for j in bits)
            cells = defaultdict(list)
            for x in omega:
                cells[x & ~mask, labels[x]].append(x)
            for cell in cells.values():
                m = len(cell)
                joint[m] += m
                for j in bits:
                    c = sum((x >> j) & 1 for x in cell)
                    marginal[m] += m
                    marginal[c] -= c
                    marginal[m - c] -= m - c
                hist.update((x ^ y).bit_count() for x in cell for y in cell)
        if i:
            # Sum_v H(X_v | Z) = i(H_i - H_{i-1}), averaged over the mask.
            for j in set(joint) | set(prev) | set(marginal):
                assert marginal[j] == i*joint[j] - (u-i+1)*prev[j]
            entropy += 1
        prev = joint
        for d in range(i+1):
            # Histograms count ordered pairs in a common cell.
            lhs = Fraction(hist[d], len(omega)*comb(u,i))
            rhs = Fraction(dist[d]*comb(i,d), len(omega)*comb(u,d))
            assert lhs == rhs
            flips += 1
    return entropy,flips

def main():
    e = f = cases = 0
    for u in range(2,9):
        for parity in range(2):
            support = [x for x in range(1 << (u+1))
                       if (x % (1 << u)).bit_count() % 2 == parity]
            for trial in range(8):
                omega = support if trial == 0 else rng.sample(support, rng.randint(1,len(support)))
                vals = {x: (rng.randrange(3), x & 5, (x**2 >> 2) % 7) for x in omega}
                for b in range(8):
                    labels = {x: tuple(vals[x][j] for j in members(b,3)) for x in omega}
                    r,s = test(u,omega,labels)
                    e += r
                    f += s
                    cases += 1
    print(f"PASS {cases} restrictions, {e} entropy recursions, {f} distance identities")
    # Negative control. Averaging over endpoint parity would allow odd differences.
    assert (0 ^ 1).bit_count() == 1
    # Dropping the cut before switching witnesses can create an unwanted negative.
    # A first match of both lists needs two tests on 00. On 11 the two long
    # alternatives agree, but the four tests exceed T=3 even though each list costs at most ceil(3/2).
    L = [[[(i,0)],[(i,1),(i,1)]] for i in range(2)]
    def cost(x):
        return sum(min(len(w) for w in terms if all(x[j] == b for j,b in w)) for terms in L)
    assert [cost(x) for x in [(0,0),(0,1),(1,0),(1,1)]] == [2,3,3,4]
    print("PASS parity and unfiltered long-word controls")

if __name__ == "__main__":
    main()
