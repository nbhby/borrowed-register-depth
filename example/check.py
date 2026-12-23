"""Recompute the two-factor example and the inverse at modulus 10. Python 3."""
import json
from itertools import product

def mul(x,y):
    return tuple(sum(x[2*i+k]*y[2*k+j] for k in range(2)) for i,j in product(range(2),repeat=2))

def add(x,y):
    return tuple(a+b for a,b in zip(x,y))

A=(3,10,1,3)
B=(3,5,2,3)
I=(1,0,0,1)
D1,C1=(1,0,0,2),(-4,0,0,-2)
D2=C2=(0,5,1,0)
for D,C in ((D1,C1),(D2,C2)):
    assert mul(B,D)==mul(D,A) and mul(A,C)==mul(C,B)
assert add(mul(C1,D1),mul(C2,D2))==I
residues=sorted({(2*a*a-5*c*c)%5 for a,c in product(range(5),repeat=2)})
assert residues==[0,2,3]
u=5
det=2-5*u*u
v=pow(det,-1,10)
D=(1,5*u,u,2)
C=tuple(v*x for x in (2,-5*u,-u,1))
assert tuple(x%10 for x in mul(C,D))==I
assert mul(A,C)==mul(C,B) and mul(B,D)==mul(D,A)
print(json.dumps(dict(products=[mul(C1,D1),mul(C2,D2)],det_mod5=residues,det=det,inverse_mod10=v),indent=2))
