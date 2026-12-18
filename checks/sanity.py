"""Finite stress tests for Lemma 5 and the scale choices in Sections 5 and 6.

Run with Python 3.10+. These tests are separate from the Lean proofs.
The entropy test uses high-precision decimal arithmetic, not interval bounds.
"""
from decimal import Decimal as D, localcontext
from itertools import product
from math import prod


def certificate_test():
    # Bit i of a mask represents the i-th point of the three-dimensional cube.
    points = list(product((0, 1), repeat=3))
    cubes = []
    for term in product((-1, 0, 1), repeat=3):
        mask = sum(
            1 << i for i, x in enumerate(points)
            if all(e == -1 or x[v] == e for v, e in enumerate(term))
        )
        cubes.append((term, mask))

    biases = [
        ("0.5", "0.5", "0.5"),
        ("0.001", "0.25", "0.90"),
        ("0.08", "0.9", "0.999"),
        ("0.4", "0.7", "0.6"),
    ]
    cases = transitions = 0
    with localcontext() as ctx:
        ctx.prec = 55
        for bias in biases:
            q = [(1-D(b), D(b)) for b in bias]
            pm = [prod(q[v][e] for v, e in enumerate(x)) for x in points]
            for alpha in map(D, ("0.03", "0.25", "0.5", "0.85", "0.995")):
                mass = [
                    sum((pm[i] for i in range(8) if (s >> i) & 1), D(0)) ** alpha
                    for s in range(256)
                ]
                weights = [
                    (mask, prod(
                        (1-q[v][1-e]**alpha) / q[v][e]**alpha
                        for v, e in enumerate(term) if e >= 0
                    )) for term, mask in cubes
                ]
                # On remaining support s the next nonempty class must be
                # exactly s intersected with its certificate cube c.
                # The remainder is a strict submask, already computed.
                best = [D(0)]
                for s in range(1, 256):
                    options = [
                        mass[s & c]*weight + best[s & ~c]
                        for c, weight in weights if s & c
                    ]
                    best.append(max(options))
                    transitions += len(options)
                    cases += 1
                    if best[-1] > 1 + D("1e-48"):
                        raise ArithmeticError((bias, alpha, s, best[-1]))
    print(f"Certificate mass test passed for {cases} cases and {transitions} transitions.")


def scale_test():
    checked = 0
    for L in range(1, 1_000_001):
        j = L.bit_length() - 1
        if L < 512 + 7*j:
            continue
        ell = (L-2*j-14)//10
        k = 96+j
        C = 4 + (2*ell+4)*(18*ell+16)
        if not (
            96 <= k <= 2*ell
            and ell <= 2**(k-28)
            and 5*C <= 2**(L-10*ell)
            and L-503-7*j <= 10*ell-5*k
            and (40*ell-56) - 4*(10*ell+321-5*k) >= 580
        ):
            raise ArithmeticError((L, j, ell, k))
        checked += 1
    print(f"Integer scale test passed for {checked} values of L.")


def alternative_scales():
    """Test the sampling-free and dense choices, including the precision boundary."""
    checked = 0
    for L in range(1024, 1_000_001):
        j = L.bit_length() - 1
        simple = (L - 3) // 10
        dense = (L - 6) // 12
        base = 96 + j
        # The no-table proof takes k = base + z, z = ceil(log2 B).
        # Its tail is worst at B = 2**z. Divide out that factor before testing.
        # The largest admissible z for k <= 2*simple is 2*simple - base.
        z_max = 2*simple - base
        if not (
            5 <= 2**(L - 10*simple)
            and 20 <= 2**(L - 12*dense)
            and z_max >= 0
            and 96 <= base <= 2*dense
            and max(simple, dense) <= 2**(base - 28)
            and 2**75 * simple <= 2**(base - 20)
        ):
            raise ArithmeticError((L, j, simple, dense, base))
        checked += 1
    print(f"Alternative scale checks passed for {checked} values of L.")


if __name__ == "__main__":
    certificate_test()
    scale_test()
    alternative_scales()
