"""Exact refinement matrices vs the two combinatorial coefficient formulas."""
from collections import Counter,defaultdict
from functools import lru_cache
from fractions import Fraction as Q
from math import comb,factorial
import argparse,os,json

def require(v,reason):
    if not v:raise ArithmeticError(reason)
def multiply(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):out[i+j]+=u*v
    return out

def refine(order,r,bezier):
    # Only one coarse spline is needed. Other columns are translates.
    @lru_cache(None)
    def solve(knots):
        a,b=knots[0],knots[-1]
        require(a<b,'nonempty support')
        c=Counter(knots)
        x=next((t for t in range(a+1,b) if c[t]<(order if bezier else 1)),None)
        if x is None:
            if bezier:
                require(b-a==1,'Bernstein support')
                return {(a,c[b]-1):Q(1)}
            require(b-a==order and len(c)==order+1,'uniform fine spline')
            return {a:Q(1)}
        L=tuple(sorted(knots[:-1]+(x,)))
        R=tuple(sorted(knots[1:]+(x,)))
        y=defaultdict(Q)
        for target,scale in ((L,Q(x-a,L[-1]-a)),(R,Q(b-x,b-R[0]))):
            require(0<scale<=1,'positive insertion')
            for k,w in solve(target).items():y[k]+=w*scale
        return dict(y)
    out=solve(tuple(i*r for i in range(order+1)))
    solve.cache_clear()
    return out

def bmat(n):
    cols={}
    for j in range(n+1):
        cols[j]=[sum((-1)**h*comb(n+1,h)*(i-h)**j*(i-h+1)**(n-j)
           for h in range(i+1)) for i in range(n+1)]
    return cols

def compare(n,r):
    mask=[1]
    for _ in range(n):mask=multiply(mask,[1]*r)
    coeff=refine(n,r,False)
    require(len(coeff)==len(mask) and all(r**(n-1)*coeff[i]==w for i,w in enumerate(mask)),'mask')
    A=bmat(n)
    if r==1:
        check=refine(n+1,1,True)
        for j,line in A.items():
            for k,q in enumerate(line):
                require(factorial(n)*check.get((k,n-j),0)==q,'wave coefficients')
    count=0
    for j,line in A.items():
        p=multiply(line,mask)
        for a in range(r):
            for k in range(n+1):
                z=r*k+a
                v=p[z] if z<len(p) else 0
                w=sum(line[m]*mask[z-m]for m in range(n+1) if 0<=z-m<len(mask))
                require(v==w,'section product')
                count+=1
    return count

if __name__=='__main__':
    os.nice(17)
    p=argparse.ArgumentParser()
    p.add_argument('--degree',type=int,default=10)
    p.add_argument('--colors',type=int,default=8)
    a=p.parse_args()
    require(min(a.degree,a.colors)>0,'ranges')
    n=sum(compare(i,r)for i in range(1,a.degree+1)for r in range(1,a.colors+1))
    print(json.dumps(dict(through=a.degree,colors=a.colors,subselection_entries=n,
                      masks=a.degree*a.colors,bernstein_entries=sum((d+1)**2 for d in range(1,a.degree+1)))))
