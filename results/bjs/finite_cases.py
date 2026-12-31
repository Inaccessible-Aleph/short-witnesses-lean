"""Finite checks of certificates, error charges and coverage bounds."""
from itertools import product, combinations
from math import isqrt
from collections import Counter
import json

def quad(x,q):
    return sum(2*v*y*(-1 if (i&j).bit_count()%2 else 1)
               for i,v in enumerate(x) for j,y in enumerate(x[:i]))%q

def cost(q,x):
    return sum((x^(1<<b))<q for b in range(q.bit_length()))

def blocks(q,w):
    for p in product([-1,0,1],repeat=w):
        s=[x for x in range(q) if all(a<0 or (x>>i)&1==a for i,a in enumerate(p))]
        if s:yield tuple(s),w-p.count(-1)

def tiny(n,q):
    w=q.bit_length()
    opts=list(blocks(q,w))
    # Enumerate every nonempty bit cylinder. Tabulate its minimum cost
    # first by exact sides, then by each zero it covers with no errors.
    values={x:quad(x,q) for x in product(range(q),repeat=n)}
    truth={x:n*w for x,v in values.items() if v==0}
    costs={x:cost(q,x) for x in range(q)}
    assert min(costs.values())==(q-1).bit_count()
    assert all(min(t for s,t in opts if s==(x,))==costs[x] for x in range(q))
    cnt=cnt_good=0
    for p in product(opts,repeat=n):
        sides,t=zip(*p)
        cnt+=1
        if any(values[x] for x in product(*sides)):continue
        cnt_good+=1
        for x in product(*sides):truth[x]=min(truth[x],sum(t))
    for x,c in truth.items():
        a=sum(costs[i] for i in x)
        for i in range(n):
            g=sum(((-1)**(i&j).bit_count())*x[j] for j in range(n) if j!=i)%q
            if not g:a=min(a,sum(costs[j] for j in x)-costs[x[i]])
        assert c==a,(x,c,a)
    return dict(n=n,q=q,positive=len(truth),nonempty_patterns=cnt,
                sound_patterns=cnt_good,least_cost_histogram=dict(sorted(Counter(truth.values()).items())))

def levels(q):
    w=q.bit_length()
    ans=Counter()
    for k in range(w):
        if not ((q>>k)&1):continue
        # For q's one bit k, lower suffixes below q mod 2^k
        # incur one extra test. Positions above k equal q's prefix.
        b=k+(q>>(k+1)).bit_count()
        suffix=q%(1<<k)
        ans[b]+=(1<<k)-suffix
        ans[b+1]+=suffix
    return +ans

def more():
    for q in range(3,2048,2):
        v=levels(q)
        assert v==Counter(cost(q,x) for x in range(q))
        assert min(v)==(q-1).bit_count()
        assert sum(a*2**(-k) for k,a in v.items())<=2
    return 1023

def primes():
    def isp(k):return all(k%d for d in range(2,isqrt(k)+1))
    out=[]
    for d in [4,6,8,10,12,16,19,20,24,28,30]:
        n,w=1<<d,d+1
        q=next(p for p in range(n+1,2*n,2) if isp(p))
        r=next(p for p in range(2*n-1,n,-2) if isp(p))
        # Complete silence on positives is forced at the upper prime
        # whenever T is below this cost, even with unrestricted size and E=0.
        T=3*n*w//5
        u=(r-1).bit_count()
        a=1+(q-n-1).bit_length()
        j=(n*w-T+w-a-1)//(w-a) if w>a else n
        out.append(dict(n=n,left=q,right=r,T=T,cheap=a,r=j,feasible=j<=n-2,umin=u,
                        right_impossible=T<(n-1)*u))
    return out
def example():
    # This refutes the q-per-product wording at the larger threshold only.
    q,n=5,4
    points=[(a,b,0,0) for a,b in product(range(q),repeat=2)]
    zeros=[x for x in points if quad(x,q)==0]
    assert len(points)==25 and len(points)<=q*(1<<n)
    assert len(zeros)==9 and len(zeros)>q
    return dict(n=n,q=q,tests=6,threshold=q*(1<<n),volume=len(points),
                correct=len(zeros),errors=len(points)-len(zeros),positive_inputs=zeros)

def ordered_pairs(n, q, selected=None):
    # i and j are bit vectors in F_2^d written as integers.
    H = [[(-1) ** ((i & j).bit_count()) for j in range(n)] for i in range(n)]
    assert all(sum(u * v for u, v in zip(H[i], H[j])) == n * (i == j)
               for i in range(n) for j in range(n))
    A = [[0 if i == j else H[i][j] for j in range(n)] for i in range(n)]

    def gradient(x):
        return tuple(2 * sum(xi * a for xi, a in zip(x, row)) % q for row in A)

    def Q(x):
        return sum(a * b for a, b in zip(x, gradient(x))) * pow(2, -1, q) % q

    errors = pair_count = maximum = max_weight = internal = 0
    inputs = product(range(q), repeat=n) if selected is None else [selected]
    for y in inputs:
        value = Q(y)
        if not value:
            continue
        errors += 1
        g = gradient(y)
        # Independent line-root enumeration, without solving via the gradient.
        roots = []
        for i in range(n):
            r = [z for z in range(q) if Q(y[:i] + (z,) + y[i + 1:]) == 0]
            assert len(r) <= 1
            roots.append(r[0] if r else None)
        count = units = 0
        compatible = sum((gi * gj)**2 % q == (2 * value)**2 % q
                         for gi, gj in product(g, repeat=2))
        for i, j in product(range(n), repeat=2):
            if i == j:
                continue
            ok = False
            if roots[i] is not None and roots[j] is not None:
                x = list(y)
                x[i], x[j] = roots[i], roots[j]
                ok = Q(x) == 0
            assert ok == ((g[i] * g[j] - 2 * value * H[i][j]) % q == 0)
            count += int(ok)
            if ok:
                flat = gradient(x).count(0)
                if 4 * sum((u*u - g[i]**2) % q == 0 for u in g) > 3*n and q >= 5:
                    assert 4 * flat <= n + 4
                    internal += 1
                units += 5 if 4 * flat <= n + 4 else 8
        # The discount is measured at x. Count compatible pairs at y.
        assert max(0, 2 * count - compatible) ** 2 <= n**3
        assert max(0, 2 * units - 5 * n*n) ** 2 <= 64 * n**3
        max_weight = max(max_weight, units)
        # 2 count <= n^2 + n^(3/2), with no floating point operations.
        assert max(0, 2 * count - n * n) ** 2 <= n ** 3
        pair_count += count
        maximum = max(maximum, count)
    if selected is not None:
        assert internal > 0
    return dict(n=n, q=q, vectors=q**n if selected is None else 1, errors=errors,
                pairs=pair_count, maximum=maximum, max_eighths=max_weight, internal=internal)


def local_charges(n, q):
    from math import prod
    # Each coordinate specifies its side size and whether its slope vanishes.
    large = discounted = 0
    for profile in product(range(2*q), repeat=n):
        if prod(1 + u % q for u in profile) <= q * 2**n:
            continue
        large += 1
        changes = [u % q for u in profile if u >= q]
        singles = sum(u for u in profile if u < q)
        pairs = sum(changes)**2 - sum(a*a for a in changes)
        cheap = 4*len(changes) <= n + 4
        discounted += int(cheap)
        assert 8*n*singles + (5 if cheap else 8)*pairs >= 6*n*n
    return dict(n=n, q=q, profiles=(2*q)**n, large=large, discounted=discounted)


def codebooks(n, q, w):
    # Enumerate all labelled injections for n=2 and all five-element
    # subsets at n=4. Test all deadlines, including T < 2w.
    from itertools import permutations
    words = range(2**w)
    codes = permutations(words, q) if n == 2 else combinations(words, q)
    zeros = [(x, [i for i in range(n)
                  if quad(x[:i] + ((x[i] + 1) % q,) + x[i+1:], q) == 0])
             for x in product(range(q), repeat=n) if quad(x, q) == 0]
    count = tested = attained = 0
    for code in codes:
        count += 1
        c = [min(mask.bit_count() for mask in words
                 if all(a == b or (a ^ b) & mask for b in code)) for a in code]
        minima = [sum(c[b] for b in x) - max((c[x[i]] for i in flat), default=0)
                  for x, flat in zeros]
        def costs(m):
            return [sum(c[j] for j in x) for x in product(range(q), repeat=m)]
        lo, hi = costs(n-2), costs(n-1)
        for T in range(n*w+1):
            L, U = sum(a + 2*w <= T for a in lo), n*q*sum(a <= T for a in hi)
            Z = sum(a <= T for a in minima)
            assert L <= Z <= U
            if T >= (n-2)*min(c) + 2*w:
                assert L and U <= (1 << ((3 + 4*w)*w)) * L
            attained += int(Z == len(zeros))
            tested += 1
    return dict(n=n, q=q, width=w, codebooks=count, budgets=tested, full=attained)


def five_word_example():
    """Enumerate partial assignments directly, without the line criterion."""
    n, q, width, deadline = 4, 5, 3, 3
    points = list(product(range(q), repeat=n))
    zeros = {x for x in points if not quad(x, q)}
    axes = {x for x in points if sum(y != 0 for y in x) <= 1}
    out = []
    for book in [(0, 1, 2, 3, 4), (4, 1, 2, 3, 0)]:
        # A consistent test sequence reduces to an assignment on distinct addresses.
        literal = [{x for x in points if book[x[i]] >> j & 1}
                   for i in range(n) for j in range(width)]
        covered = set()
        nonempty = sound = patterns = 0
        for k in range(deadline+1):
            for tests in combinations(range(n*width), k):
                for values in product(range(2), repeat=k):
                    patterns += 1
                    cylinder = set(points)
                    for address, bit in zip(tests, values):
                        if bit:
                            cylinder.intersection_update(literal[address])
                        else:
                            cylinder.difference_update(literal[address])
                    if not cylinder:
                        continue
                    nonempty += 1
                    if cylinder <= zeros:
                        sound += 1
                        covered.update(cylinder)
        assert covered == (set() if book[0] == 0 else axes)
        out.append(dict(words=book, assignments=patterns, nonempty=nonempty,
                        sound=sound, covered=len(covered)))
    assert [r['covered'] for r in out] == [0, 17]
    return out


def fixed_threshold():
    n, q, T, E = 16, 17, 2, 17**14
    M = 80
    monomials = 1 + M + M*(M-1)//2
    small = q * 2**n * monomials
    # The new and old bounds multiplied by 12, with the same budget.
    new, old = 12*small + 23*E, 12*small + 26*E
    assert new < old < 12*(q-1)*q**(n-2)
    assert old - new == 3 * E
    return dict(n=n, q=q, T=T, budget=E, small=small, numerator=new, denominator=12)


def shared_budget():
    # On three bits each of the two positives has three one-test witnesses.
    positives = {(0, 0, 0), (1, 1, 1)}
    negatives = set(product(range(2), repeat=3)) - positives
    def exceptions(x, i):
        return {y for y in negatives if y[i] == x[i]}
    a, b = sorted(positives)
    per_word = min(len(exceptions(x, i)) for x in positives for i in range(3))
    shared = min(len(exceptions(a, i) | exceptions(b, j))
                 for i, j in product(range(3), repeat=2))
    assert (per_word, shared) == (3, 4)
    return dict(individual=per_word, shared=shared)


if __name__=="__main__":
    if not __debug__:raise RuntimeError("Use Python without -O to run the finite checks")
    print(json.dumps(dict(counterexample=example(),exhaustive=[tiny(2,3),tiny(4,5),tiny(4,7)],odd_levels=more(),examples=primes(),
                          spectral=[ordered_pairs(n, q) for n, q in [(2, 3), (4, 5), (4, 7)]],
                          shared_budget=shared_budget(), fixed_threshold=fixed_threshold(),
                          five_word_example=five_word_example(),
                          dominant=[ordered_pairs(8,11,(5,7,0,4,7,6,4,0)),
                                    ordered_pairs(16,19,(9,13,18,3,13,17,9,15,4,16,2,18,10,14,18,10))],
                          local_charges=[local_charges(n,q) for n,q in [(2,3),(4,5),(4,7)]],
                          cost_volumes=[codebooks(2,3,3), codebooks(4,5,3)]),indent=2))
