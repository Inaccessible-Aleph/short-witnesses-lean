"""Referee's proposed refinements only. These results are outside the anonymous package."""
from fractions import Fraction
from math import log2,sqrt
from functools import lru_cache

def verify_cells():
    c=cnt=eq=0
    for q in range(2,514):
        w=(q-1).bit_length()
        for mask in range(2**w):
            costs={}
            for y in range(q): costs[y&mask]=costs.get(y&mask,0)+1
            for b,m in costs.items():
                c+=1
                cnt+=m
                s=mask.bit_count()
                assert q-b<=m<<s
                eq+=int(q-b==m<<s)
                if m==1: assert q-b<=1<<s
        assert sum(Fraction(1,k) for k in range(1,q+1))<=w+1
    print('verified q-x <= |C| 2^s on all cells, all widths for 2 <= q <= 513:',c,cnt,eq)

def verify_pairs():
    samples=0
    for q in range(2,64):
        H=sum(Fraction(1,k) for k in range(1,q+1))
        for n in ((2,3,4,6,8,10) if q<=12 else (2,3,4)):
            def count(n,bound):
                if n==1:return min(q,bound)
                if q**n<=bound:return q**n
                return sum(dp(n-1,bound//i) for i in range(1,min(bound,q)+1))
            dp=lru_cache(None)(count)
            for T in range(n*(q-1).bit_length()+1):
                actual=dp(n,q<<T)
                cap=(q<<T)*H**(n-1)
                assert actual<=cap
                assert cap<=n*(q<<T)*((q-1).bit_length()+1)**(n-1)
                samples+=1
            dp.cache_clear()
    print('divisor-count upper bound compared with exact counts:',samples)

def verify_large():
    count=0
    for q in range(3,129):
        L=min(log2(q)**2/4,sqrt(q)-1)
        for a in range(2,q+1):
            for b in range(2,a+1):
                if a*b>q:
                    assert (a-1)*(b-1)>=L-1e-11
                    count+=1
    print('two-factor samples above threshold:',count)
if __name__=='__main__':
    verify_cells()
    verify_pairs()
    verify_large()
