"""Checks for Proposition 6.2 and Corollary C. Python 3 and SymPy."""
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from math import comb,prod
import sympy as S

def quartic(x,y):
    def D(i,j):return x[i]*y[j]-x[j]*y[i]
    ans=[]
    for i in range(3):
        j,k=sorted(set(range(3))-{i})
        ans.append(D(i,j)*D(i,k)-D(3,j)*D(3,k))
    return (*ans,0)

x=S.symbols("x0:4")
y=S.symbols("y0:4")
F=quartic(x,y)
for i,j in combinations(range(4),2):
    for sign in (-1,1):
        assert S.expand((F[i]-sign*F[j]).subs({x[i]:sign*x[j],y[i]:sign*y[j]}))==0
for e in product((1,-1),repeat=3):
    if prod(e)!=1:continue
    t=(*e,0)
    z=quartic([a*b for a,b in zip(t,x)],[a*b for a,b in zip(t,y)])
    for i in range(3):
        assert S.expand(z[i]-t[i]*F[i].subs({x[3]:0,y[3]:0}))==0
a=(1,0,1,0)
b=(0,1,1,0)
assert quartic(a,b)==(1,1,-1,0)
assert S.Matrix([a,b,quartic(a,b)]).rank()==3
print('D4: all 12 hyperplanes, sign subgroup, and rank 3 verified')

# Count block labels independently as cyclic translation orbits of multisets.
for n,l in ((2,3),(3,5),(4,5),(4,9),(5,9),(4,15),(5,21)):
    seen=set()
    total=0
    for label in combinations_with_replacement(range(l),n):
        rep=min(tuple(sorted((i+c)%l for i in label)) for c in range(l))
        if rep in seen:continue
        seen.add(rep)
        mult=Counter(label).values()
        term=prod(comb(n+1,j) for j in mult)
        assert term%(n+1)==0
        total+=term//(n+1)
    assert len(seen)*l==comb(l+n-1,n)
    assert total*(n+1)*l==comb((n+1)*l,n)
    print('n, order, blocks, sum',n,l,len(seen),total)
