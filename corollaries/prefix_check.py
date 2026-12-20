"""Independent finite checks for Proposition 5. Python >=3.10, stdlib only.
Bit i has label i (zero based). No paper or package code is imported.
This tests a proposed weakening of Theorem 1, not the actual theorem.
"""
from math import comb
from itertools import combinations

def rem(a,b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def mul(a,b):
    c = 0
    while b:
        if b&1:
            c ^= a
        a <<= 1
        b >>= 1
    return c

def reciprocal(a,f):
    r,s,u,v = f,a,0,1
    while s:
        if r.bit_length()<s.bit_length():
            r,s,u,v = s,r,v,u
        k = r.bit_length()-s.bit_length()
        r,u = r^(s<<k),u^(v<<k)
        if r==0:
            assert s==1
            return rem(v,f)
    raise ValueError('argument must be nonzero')

def family(N):
    m,n = (N-1).bit_length(),N//5
    q = 1<<m
    f = next(a for a in range(q,2*q) if all(rem(a,b) for b in range(2,2<<(m//2))))
    inv = [None]+[reciprocal(x,f) for x in range(1,q)]
    assert all(rem(mul(x,inv[x]),f)==1 for x in range(1,q))
    def trace(u):
        s = 0
        for _ in range(m):
            s ^= u
            u = rem(mul(u,u),f)
        assert s in (0,1)
        return s
    nu = N-2*n
    tables = []
    for i in range(nu,nu+n):
        def sums(start,finish):
            a = [0]
            for j in range(start,finish):
                a += [b^inv[i^j] for b in a]
            return a
        w = [rem(mul(mul(a,a),a),f) for a in sums(0,nu)]
        tables.append([[trace(rem(mul(v,z),f)) for v in w] for z in sums(nu+n,N)])
    fun = [sum(tab[x>>(nu+n)][x% (1<<nu)] for i,tab in enumerate(tables,nu)
               if (x>>i)&1)%2 for x in range(1<<N)]
    return f,fun

def mobius(a,N):
    b = a.copy()
    for i in range(N):
        h = 1<<i
        for j in range(0,len(b),2*h):
            for k in range(j,j+h):
                b[k+h] ^= b[k]
    return b

def main():
    print("N modulus wt degree monomials prefix r b bestprefix(LSB-first integer) true_in_prefix false_in_prefix total_targets")
    cases = corners = 0
    for N in range(5,17):
        mod,f = family(N)
        c = mobius(f,N)
        assert mobius(c,N)==f
        degree = max(i.bit_count() for i,x in enumerate(c) if x)
        assert degree<=4 and sum(c)<=sum(comb(N,i) for i in range(5))
        assert min(sum(f),len(f)-sum(f))>=1<<(N-4)
        n = N//5
        nu = N-2*n
        # For every pair of U flips, check all U base points and singleton Y,Z.
        for i,j in combinations(range(nu),2):
            for y in range(nu,nu+n):
                for z in range(nu+n,N):
                    a,b,t = 1<<i,1<<j,(1<<y)|(1<<z)
                    base = f[t]^f[t^a]^f[t^b]^f[t^a^b]
                    for u in range(1<<nu):
                        r = t|u
                        assert f[r]^f[r^a]^f[r^b]^f[r^a^b] == base
                        corners += 1
        for b in (0,1):
            for r in range(1,N):
                size = 1<<(N-r)
                hits = [sum(v==b for v in f[z::(1<<r)]) for z in range(1<<r)]
                u = max(range(len(hits)), key=hits.__getitem__)
                assert hits[u]*16>=size
                # OR of the prefix test with an exact evaluator
                fp,fn,short = 0,0,0
                for x,v in enumerate(f):
                    early = (x%(1<<r)==u)
                    out = early or (v==b)
                    fp += out and v!=b
                    fn += not out and v==b
                    short += early and v==b
                assert fn==0 and fp==size-hits[u] and short==hits[u]
                cases += 1
                if r==int(N**.5):
                    print(N,hex(mod),sum(f),degree,sum(c),'prefix',r,b,u,short,fp,sum(hits))
    print('PASS. Prefix cases:',cases,'Four-corner tests:',corners)
    print('These are finite checks only. The argument for all sufficiently large N is in Section 10.')

if __name__=='__main__':
    main()
