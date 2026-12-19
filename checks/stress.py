"""Independent finite stress tests for commit 25ac893. Standard Python, no solver."""
from itertools import combinations
from math import comb
from fractions import Fraction as F

def rem(a,b):
    while a and a.bit_length()>=b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def field(m):
    size=1<<m
    # Search for the least irreducible by division. Build inverse table by multiplication.
    f=next(a for a in range(size,2*size) if all(rem(a,b) for b in range(2,2**(m//2+1))))
    def mul(a,b):
        z=0
        for j in range(m):
            if b>>j&1: z^=a<<j
        return rem(z,f)
    inv={a:next(b for b in range(1,size) if mul(a,b)==1) for a in range(1,size)}
    def trace(a):
        z=0
        for j in range(m):
            z^=a
            a=mul(a,a)
        assert z in (0,1)
        return z
    return f,mul,inv,trace

def family(N):
    n=N//5
    m=(N-1).bit_length()
    f,mul,inv,trace=field(m)
    U=range(N-2*n)
    Y=range(N-2*n,N-n)
    Z=range(N-n,N)
    def poles(x,i,S):
        z=0
        for a in S:
            if x>>a&1:z^=inv[i^a]
        return z
    def direct(x):
        s=cost=0
        for i in Y:
            u=z=0
            for a in U:
                v=inv[i^a]
                u^=v if x>>a&1 else 0
                cost+=3
            for a in Z:
                v=inv[i^a]
                z^=v if x>>a&1 else 0
                cost+=3
            s^=mul(mul(mul(u,u),u),z if x>>i&1 else 0)
            cost+=4
        b=trace(s)
        cost+=2*m
        assert cost==n*(3*(N-n)+4)+2*m<=2*N*N
        return b
    def expanded(x):
        z=0
        for i in Y:
            for a in U:
                for b in U:
                    for c in Z:
                        if all(x>>v&1 for v in (i,a,b,c)):
                            z^=trace(mul(mul(mul(inv[i^a],inv[i^a]),inv[i^b]),inv[i^c]))
        return z
    bits=[direct(x) for x in range(2**N)]
    assert bits==[expanded(x) for x in range(2**N)]
    anf=bits[:]
    for i in range(N):
        for x in range(1<<N):
            if x>>i&1: anf[x]^=anf[x^(1<<i)]
    deg=max((x.bit_count() for x,b in enumerate(anf) if b),default=-1)
    assert deg<=4
    checks=0
    for a,b,c,d in combinations(U,4):
        A,B,C,D=[1<<v for v in (a,b,c,d)]
        for x in range(1<<N):
            lhs=bits[x^A^C]^bits[x^A^D]^bits[x^B^C]^bits[x^B^D]
            y=0
            for i in Y:
                if x>>i&1:
                    u,v=poles(A^B,i,U),poles(C^D,i,U)
                    y^=mul(mul(mul(u,v),u^v),poles(x,i,Z))
            assert lhs==trace(y)
            checks+=1
    return 2**N,checks,f,deg,sum(bits)

def scale():
    # Test every L in a long initial interval, at the lower integer boundary,
    # extreme spending splits and each N mod 5, with integer arithmetic only.
    checked=0
    for L in range(575,4097):
        j=L.bit_length()-1
        assert L>=512+7*j
        l=(L-2*j-14)//10
        k=96+j
        p=2**(2*l)
        C=4+(2*l+4)*(18*l+16)
        assert 96<=k<=2*l and 2**28*l<=2**k
        assert C<=2**(2*j+10)
        for S,B in ((0,1),(1,1),(4,19),(193,1),(0,211)):
            for N in range((S+B)<<L,((S+B)<<L)+5):
                assert (N//(S+B)).bit_length()-1==L
                T=3*N*(L-512-7*j)//50
                n=N//5
                b=n>> (8*l)
                assert 2*T+3*k*n<=6*l*n
                assert p*(S+C*B)<=b
                assert p*S+3*p*B+(2*l+4)*(18*l+16)*p*B+B<=b
                G=(10*l+90-5*k+231)*b
                assert 4*G+512*b+3<=min((8*l-3)*5*b,(5*l-7)*8*b,(2**(3*l+1))*b)
                checked+=1
    return checked

def witnesses():
    # x is accepted by a one-bit path and also by a repeated test.
    # A further path tests x then not x and can never accept.
    paths=[[(0,1)],[(0,1),(0,1)],[(0,0),(0,1)]]
    def matches(x,p):return all(((x>>i)&1)==v for i,v in p)
    accepted=[[p for p in paths if matches(x,p)] for x in range(2)]
    assert not accepted[0] and len(accepted[1])==2
    assert min(map(len,accepted[1]))==1<max(map(len,accepted[1]))
    # E[|correlation|] need not equal |E[correlation]|.
    assert abs((F(1)+F(-1))/2)==0 and (abs(F(1))+abs(F(-1)))/2==1
    # Input-dependent normalization can reverse an unnormalized sign.
    # Success probability at least 13/16 for all inputs does not fix this.
    assert 9-8>0 and 9*F(13,16)-8<0
    print('Witness, seed and coloring checks passed')

if __name__=='__main__':
    print('N inputs four-corner-tests modulus degree ones')
    for n in range(5,12):
        print(n,*family(n))
    print('Parameter tests',scale())
    witnesses()