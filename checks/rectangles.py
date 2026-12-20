"""Finite stress checks only. See Appendix A.4 and eighth/Cylinder.lean.
After fixing the other letters, the polynomial on the two varied
coordinates has form A*x*y+B*x+C*y+D, A!=0. Translate both letter sets
and divide by A to reduce to x*y=t, using the zero diagonal."""
from itertools import product
from fractions import Fraction
from math import comb

if not __debug__:
    raise RuntimeError("Run without Python optimization to retain the checks.")

def check(q):
    ss=[[j for j in range(q) if (bits>>j)&1] for bits in range(1<<q) if bits.bit_count()>=2]
    worst=Fraction(1)
    witness=None
    for x,y in product(ss,repeat=2):
        counts=[0]*q
        for i,j in product(x,y):
            counts[(i*j)%q]+=1
        den=len(x)*len(y)
        if 4*(den-max(counts))<den: raise ArithmeticError((q,x,y,counts))
        frac=Fraction(den-max(counts),den)
        if frac<worst:
            worst,witness=frac,(x,y,counts.index(max(counts)))
    print("q",q,"rectangles and targets",q*len(ss)**2,"minimum wrong fraction",worst,"example",witness)
def cylinders(q,n):
    # Binary coding 0,...,q-1. Sylvester matrix without its diagonal.
    b=(q-1).bit_length()
    m=n*b
    full=list(product(range(q),repeat=n))
    def f(x):
        return sum((-1)**((i&j).bit_count())*x[i]*x[j] for i in range(n) for j in range(n) if i!=j)%q==0
    ones=sum(map(f,full))
    assert ones>=q**(n-2)
    def bits(x):return [(a>>j)&1 for a in x for j in range(b)]
    out=[0]*(m+1)
    pos=[set() for _ in out]
    c=0
    budget_sets = {e: [set() for _ in out] for e in range(4)}
    for lit in product((-1,0,1),repeat=m):
        k=sum(i!=-1 for i in lit)
        out[k]+=1
        legal=[x for x in full if all(i==-1 or i==j for i,j in zip(lit,bits(x)))]
        neg=sum(not f(x) for x in legal)
        assert len(legal)<=max(q,4*neg)
        if not neg:pos[k].update(legal)
        for e in budget_sets:
            if neg <= e:
                budget_sets[e][k].update(x for x in legal if f(x))
        c+=1
    u=set()
    for k in range(m+1):
        u.update(pos[k])
        assert out[k]==comb(m,k)*2**k
        assert len(u)<=q*sum(out[:k+1])
        for e, sets in budget_sets.items():
            assert len(set().union(*sets[:k+1])) <= sum(out[:k+1])*max(q,4*e)
    print("q",q,"n",n,"all cylinders",c,"positive",ones,"/ valid",len(full),"OK")
if __name__=="__main__":
    for q in (3,5,7):check(q)
    cylinders(3,4)
    cylinders(5,2)
