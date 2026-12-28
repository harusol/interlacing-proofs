"""Construct the uniform triangulations and recover the Lace minor from faces.

Start from rational barycentric coordinates. No libraries or project imports.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations,permutations
from math import comb
from argparse import ArgumentParser
import json,os

def check(ok,why):
    if not ok:raise ValueError(why)
def det(a):
    d=0
    for p in permutations(range(len(a))):
        x=(-1)**sum(b<c for i,b in enumerate(p) for c in p[:i])
        for i,j in enumerate(p):x*=a[i][j]
        d+=x
    return d
def faces(simplex):
    for k in range(len(simplex)+1):
        for a in combinations(sorted(simplex),k):yield frozenset(a)
def get_h(f):
    n=len(f)-1
    return [sum((-1)**(j-k)*comb(n-k,j-k)*f[k] for k in range(j+1)) for j in range(n+1)]

def construct(s,t):
    check(s>=2 and t>=1,'parameters')
    coords=[tuple(Q(i==j) for i in range(4))for j in range(4)]
    def point(x):
        check(sum(x)==1 and min(x)>=0,'inside')
        coords.append(tuple(x))
        return len(coords)-1
    def center(face):
        return point([sum(coords[k][i]for k in face)/len(face)for i in range(4)])
    def subdivide(target,facet):
        target.remove(facet)
        x=center(facet)
        target.update((facet-{u})|{x}for u in facet)
        return x
    def tri(*a):return frozenset(a)
    edges={}
    for i,j in combinations(range(4),2):
        r=s+1
        mid=[point([(r-l)*x/r+l*y/r for x,y in zip(coords[i],coords[j])])
             for l in range(1,r)]
        edges[i,j]=[i]+mid+[j]
        edges[j,i]=edges[i,j][::-1]
    boundary=set()
    for a,b,c in combinations(range(4),3):
        o=center((a,b,c))
        circle=edges[a,b][:-1]+edges[b,c][:-1]+edges[c,a][:-1]
        target={tri(o,x,y) for x,y in zip(circle,circle[1:]+circle[:1])}
        v=edges[a,b][1]
        for _ in range(2*s-2):
            v=subdivide(target,tri(a,o,v))
        boundary.update(target)
    side=edges[0,1][1]
    link=[q-{side} for q in boundary if side in q]
    check(len(link)==6 and set(Counter(v for e in link for v in e).values())=={2},'hexagon')
    inside=center(range(4))
    cells={q|{inside}for q in boundary}
    for _ in range(t):
        replace=[a for a in cells if side in a and inside in a]
        check({a-{side,inside}for a in replace}==set(link),'fixed link')
        y=center((inside,side))
        for a in replace:
            cells.remove(a)
            cells.update([(a-{inside})|{y},(a-{side})|{y}])
        inside=y
    check(len(coords)==len(set(coords)),'same point twice')
    check(len(cells)==28*s-4+6*t,'cell count')
    volumes=[abs(det([coords[k]for k in a]))for a in cells]
    check(min(volumes)>0 and sum(volumes)==1,'relative volumes')
    inc=Counter(frozenset(x)for q in cells for x in combinations(q,3))
    check(set(inc.values())=={1,2} and {x for x,v in inc.items()if v==1}==boundary,'facet incidences')
    carrier={j:frozenset(k for k,x in enumerate(v)if x)for j,v in enumerate(coords)}
    sets=set(x for q in cells for x in faces(q))
    group=Counter((frozenset().union(*(carrier[j]for j in f)),len(f)) for f in sets)
    vector={};inner={};theta={}
    for q in faces(range(4)):
        n=len(q)
        f=[sum(m for (z,i),m in group.items()if i==j and z<=q)for j in range(n+1)]
        a=[group[q,j]for j in range(n+1)]
        check(f==vector.setdefault(n,f) and a==inner.setdefault(n,a),'uniform')
        if n>0:
            b=get_h([x-y for x,y in zip(f,a)][:-1])+[0]
            h=get_h(f)
            theta[n]=[x-y for x,y in zip(h,b)]
    h={i:get_h(v)for i,v in vector.items()}
    check(h[2]==[1,s,0] and h[3]==[1,5*s-1,2*s-1,0],'lower h')
    check(theta[2]==[0,s-1,0],'theta2')
    check(theta[3]==[0,2*s-2,2*s-2,0] and theta[4]==[0,t,4*t,t,0],'theta')
    check(h[4]==[1,14*s-3+t,14*s-3+4*t,t+1,0],'top h')
    check(sum((-1)**i*x for i,x in enumerate(h[2]))<0,'h2(-1)')
    u,v,w=h[3][:3]
    check((u-w,v-4*w)==(-2*(s-1),-3*(s-1)) and 4-24+9<0,'h3 reduction')
    # Recover the image of x^j by passing through the face transform.
    P=[]
    for j in range(5):
        source=[0 if m<j else comb(4-j,m-j) for m in range(5)]
        target=[sum(source[m]*inner[m][a]for m in range(a,5))for a in range(5)]
        P.append(get_h(target))
    # Independently compute each polynomial via the row-difference recurrence.
    old=[[1]]
    for m in range(1,5):
        p=[h[m]]
        for a in old:p.append([x-y+z for x,y,z in zip(p[-1],a+[0],[0]+a)])
        old=p
    check(old==P,'two h-transforms')
    def value(r,k):
        i,j=divmod(r,5)
        return P[j][k-i] if 0<=k-i<=4 else 0
    mat=[[value(i,k)for k in range(1,5)]for i in range(3,7)]
    d=det(mat)
    check(d==-4*t*(s-1)**2*len(cells)<0,'negative determinant')
    return dict(s=s,t=t,vertices=len(coords),tetrahedra=len(cells),volume=str(sum(volumes)),
                degree=len(link),faces=vector,h=h,theta=theta,P=P,minor=mat,det=d)

if __name__=='__main__':
    os.nice(17)
    a=ArgumentParser()
    a.add_argument('--s',type=int,default=2)
    a.add_argument('--t',type=int,default=1)
    a.add_argument('--test',action='store_true')
    args=a.parse_args()
    if args.test:
        for s,t in [(2,1),(2,2),(3,1),(3,10),(7,3),(12,2)]:
            e=construct(s,t)
            print(s,t,e['vertices'],e['tetrahedra'],e['det'])
    else:print(json.dumps(construct(args.s,args.t),separators=(',',':')))
