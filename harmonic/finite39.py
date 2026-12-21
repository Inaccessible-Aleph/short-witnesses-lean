"""Independent finite falsification tests for the two encodings and the mask law.
Python 3.10+. Uses only the standard library and no project code."""
from itertools import product, combinations
from collections import Counter
from functools import lru_cache
from math import comb, log2, log, exp, sqrt
from fractions import Fraction

def matrix(i,j):
    return 0 if i == j else (-1)**((i & j).bit_count())

def Q(x,q):
    return sum(2*matrix(i,j)*x[i]*x[j] for i,j in combinations(range(len(x)),2))%q

def card(a):
    return a.bit_count()

def small_covers():
    # Arbitrary local tests include non-injective symbol maps.
    # For a given negative budget set B include ALL patterns with errors
    # inside B. This maximal union dominates every witness disjunction
    # with error set exactly B; no bound on the graph size is used.
    n,q,w=2,3,2
    X=list(product(range(q),repeat=n))
    full=(1<<len(X))-1
    good=sum(1<<i for i,x in enumerate(X) if Q(x,q)==0)
    sets=[b for b in range(1<<len(X)) if not b&good]
    pairs=0
    tests=0
    unions=[set() for _ in range(5)]
    for a,b in product(product(range(4),repeat=3),repeat=2):
        enc=[a[x[0]]+4*b[x[1]] for x in X]
        pairs+=1
        types={}
        for mask in range(16):
            d={}
            for i,v in enumerate(enc):
                d[v&mask]=d.get(v&mask,0)|(1<<i)
            for s in d.values():
                types[s]=min(types.get(s,5),card(mask))
        for B in sets:
            U=[0]*5
            for s,k in types.items():
                if not s & (full ^ (B|good)):
                    U[k]|=s
            for t in range(5):
                if t: U[t]|=U[t-1]
                plus=card(U[t]&good)
                neg=card(U[t]&~good)
                assert plus<=q*sum(comb(4,i) for i in range(t+1))+3*neg
                assert not U[t] & ~(B|good)
                unions[t].add(U[t])
                tests+=1
    print('arbitrary maps',pairs,'maximal unions checked',tests,'distinct by cutoff',list(map(len,unions)))

def decoder(n,q):
    total,zeros,direct,double=0,0,0,0
    multiplicities=Counter()
    for x in product(range(q),repeat=n):
        if Q(x,q): continue
        zeros+=1
        for i,j in combinations(range(n),2):
            for u,v in product(range(1,q),repeat=2):
                y=list(x)
                y[i]=(x[i]+u)%q
                z=list(x)
                z[j]=(x[j]+v)%q
                t=y[:]
                t[j]=z[j]
                a,b,c=Q(y,q),Q(z,q),Q(t,q)
                assert (c-a-b-2*matrix(i,j)*u*v)%q==0
                total+=1
                if not a and not b: double+=1
                else: direct+=1
                for p in ([k for k in [y,z] if Q(k,q)] or [t]):
                    e=Q(p,q)
                    assert e
                    key=tuple(k for k in range(n) if p[k]!=x[k])
                    reconstructed=list(p)
                    for k in key:
                        r=list(p)
                        r[k]=(r[k]+1)%q
                        slope=(Q(r,q)-e)%q
                        assert slope
                        reconstructed[k]=(p[k]-e*pow(slope,-1,q))%q
                    assert tuple(reconstructed)==x
                    multiplicities.setdefault(tuple(p),set()).add(tuple(x))
    max_size=max(map(len,multiplicities.values()))
    assert max_size<=n+comb(n,2)
    assert 2*q*zeros>=q**n
    print('decoder',n,q,'zeros',zeros,'corners',total,'direct',direct,'double',double,'max charged',max_size)

def ordinary():
    isolated=checks=valid=0
    for q in range(3,514): # the isolation property needs no primality
        w=(q-1).bit_length()
        # candidate bit-selections for each local residue
        for x in range(q):
            h=(q-1-x).bit_length()
            required=x | ((1<<h)-1)
            assert required.bit_count()==h+(x>>h).bit_count()
            assert not any((x&required)==(v&required) for v in range(q) if v!=x)
            assert q-1-x < 1<<required.bit_count()
            isolated+=1
        if q>132: continue
        for m in range(1<<w):
            cells={}
            for x in range(q):
                cells.setdefault(x&m,[]).append(x)
            for values in cells.values():
                checks+=1
                if len(values)==1: valid+=1
                for x in values:
                    h=(q-1-x).bit_length()
                    t=x|((1<<h)-1)
                    assert (len(values)==1) == (m&t==t)
                    if len(values)==1: assert q-1-x<1<<m.bit_count()
                # The first drop below q of the smallest legal value
                # certifies a lower bound on the number of completions.
                x=min(values)
                j=(x^q).bit_length()-1
                pref=(q>>(j+1)).bit_count()
                assert j>=0 and m.bit_count()>=pref
                assert len(values)>=2**max(0,j-m.bit_count()+pref)
    print('ordinary',isolated,'minimum masks',checks,'nonempty cells',valid,'singleton cells')

def product_shape():
    # A size threshold and the number of distinct two-coordinate changes.
    tried=0
    def parts(total, cap, current):
        if not total:
            yield current
        for k in range(min(cap,total),0,-1):
            yield from parts(total-k,k,current+[k])
    for total in range(2,31):
        for a in parts(total,total,[]):
            if len(a)<2: continue
            vol=1
            for t in a: vol*=1+t
            pairs=sum(i*j for i,j in combinations(a,2))
            L=log2(vol)
            assert pairs+1e-10 >= min(L*L/4,sqrt(vol)-1)
            tried+=1
    print('large product shape checks',tried)

def masks():
    # U consists of two coordinates. We range over integer multiples of 1/8
    # for all equal-marginal laws, including all-or-none. Five ordered tables
    # use fixed binary tests. Work with all supports in a three-bit cube.
    X=list(product(range(2),repeat=3))
    def charge(x):
        return [1,2,1,1,2] if x[2] else [1,2,2,2,2]
    def entropy(xs):
        return log2(len(xs))
    def bitent(v):
        return 0 if v in (0,1) else -v*log2(v)-(1-v)*log2(1-v)
    def clock(S,d,s):
        H=L=heavy=0
        for j in range(32):
            count=card(j)
            pr=(1-exp(-s))**count*exp(-s*(5-count))
            cells={}
            for x in S:
                tags=charge(x)
                exposed=(3^d)
                for i,u in enumerate(tags):
                    if j>>i&1: exposed|=u
                obs=x[2],exposed,tuple(x[i] for i in range(2) if exposed>>i&1)
                cells.setdefault(obs,[]).append(x)
            for key,cell in cells.items():
                wt=pr*len(cell)/len(S)
                H+=wt*entropy(cell)
                for i in range(2):
                    if d>>i&1:
                        L+=wt*bitent(sum(x[i] for x in cell)/len(cell))
                        if not key[1]>>i&1:
                            heavy+=wt*sum(charge(x).count(1<<i)>2 for x in cell)/len(cell)
        assert abs(heavy-sum(exp(-s*k) for x in S for i in range(2)
               if d>>i&1 and (k:=charge(x).count(1<<i))>2)/len(S))<1e-10
        assert heavy<=card(d)*exp(-s*2)+1e-10
        return H,L,heavy
    laws=[(8-2*i-j,i,i,j) for i in range(5) for j in range(9-2*i) if i+j]
    s=1.6
    h=0.05
    alpha=0.9999
    counts=0
    for b in range(1,256):
        S=[x for i,x in enumerate(X) if b>>i&1]
        table=[clock(S,d,s)+clock(S,d,s+h) for d in range(4)]
        for law in laws:
            m=(law[1]+law[3])/4
            for x in S:
                ch=charge(x)
                y=sum(law[d]*sum(bool(d&v) for v in ch) for d in range(4))/8
                assert y==m*len(ch)/2
            A=[sum(law[d]*table[d][i] for d in range(4))/8/m for i in range(6)]
            H,L,U,H2,L2,U2=A
            r=2
            assert H<=L+1e-10 and L<=1+1e-10
            assert H-H2<=2*h*r*L+alpha/(1-alpha)*(L-H)+(2+s*r)*exp(-s*r)/log(2)+32*(1-alpha)/log(2)+1e-8
            counts+=1
    # X uniform on {00,11}, mask all or nothing with probability t and 1-t.
    # H(X | outside)=t, sum of marginal entropies=2t, g=1/2, df/dlog t=0.
    print('masks',len(laws),'laws',counts,'support-law pairs, all-or-none derivative 0 versus gap 1/2')

if __name__=='__main__':
    small_covers()
    for n,q in [(2,3),(4,5),(4,7)]: decoder(n,q)
    ordinary()
    product_shape()
    masks()
