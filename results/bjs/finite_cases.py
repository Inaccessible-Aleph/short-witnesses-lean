"""Independent finite checks of the zero-error criterion, the isolation costs and both count thresholds. Standard library only."""
from itertools import product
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

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Use Python without -O to run the finite checks")
    print(json.dumps(dict(counterexample=example(),exhaustive=[tiny(2,3),tiny(4,5),tiny(4,7)],odd_levels=more(),examples=primes()),indent=2))
