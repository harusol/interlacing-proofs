"""Construct full numerator pairs and certify the roots with exact dyadic tests.

Python 3.9+. No dependency on the search, approximate polynomial arithmetic or
root solvers. Floating point is used in trial_grid ONLY to propose dyadic points.
A successful run accounts for every root by exact integral signs.
"""
import hashlib
import json
import math
from collections import Counter
from fractions import Fraction as Q
from math import comb, prod
from pathlib import Path
from diff import atom, cases, check, code, denominator, pattern, terms

def polynomial(n,v):
    """Return the integer coefficients of denom*A(m), and denom.

    The m variable is packed at a power of 2 with a proven no-carry bound.
    Factors involving two trailing zeros are canceled before packing.
    """
    T=terms(v)
    s=(-1)**sum(code(v))
    r=len(next(iter(T)))
    L=comb(n,2)-comb(n-r,2)
    scale=denominator(n)//denominator(n-r)
    maxb=max(max(b,default=0) for b in T)
    norm=sum(map(abs,T.values()))*prod(j-i+maxb for i in range(r) for j in range(i+1,n))
    bits=norm.bit_length()+2
    radix=1<<bits
    acc=0
    for b,c in T.items():
        z=c*s
        beta=b+(0,)*(n-r)
        for i in range(r):
            for j in range(i+1,n):
                z=(z*(j-i)<<bits)+z*(beta[i]-beta[j])
        acc+=z
    result=[0]*comb(n-r,2)
    for _ in range(L+1):
        acc,low=divmod(acc+radix//2,radix)
        low-=radix//2
        check(abs(low)<=norm,'packing bound')
        result.append(low)
    check(acc==0,'packed degree overflow')
    while len(result)>1 and result[-1]==0:
        result.pop()
    return result,scale

def numerator(n,v,d):
    co,den=polynomial(n,v)
    check(len(co)==d+1 and co[-1]>0,'degree of A')
    def eval_A(m):
        y=0
        for c in reversed(co):
            y=y*m+c
        q,r=divmod(y,den)
        check(not r,'nonintegral A')
        return q
    check(eval_A(-1)==(-1)**d,'P(0)')
    vals=[eval_A(m) for m in range(d+3)]
    check(tuple(vals[:4])==atom(n,v,(0,1,2,3)), 'direct values vs packed values')
    wt=[(-1)**i*comb(d+1,i) for i in range(d+2)]
    rev=[sum(wt[i]*vals[m-i] for i in range(min(m,d+1)+1)) for m in range(d+3)]
    check(rev[0]==0 and rev[1]>0 and rev[-3:]==[1,0,0], 'numerator boundary')
    h=rev[-3:0:-1]
    check(sum(h)*den==math.factorial(d)*co[-1], 'leading coefficient of P')
    for m in (1,2,7,d+2):
        check(sum(h[i]*comb(m+d-i,d) for i in range(min(m,len(h)-1)+1))==
              (-1)**d*eval_A(-m-1),'positive reconstruction')
    return h

def dyadic_sign(h,r):
    """Sign of h(-r) by integer Horner evaluation cleared of denominators."""
    p,q=r.numerator,r.denominator
    k=q.bit_length()-1
    check(p>=0 and q==1<<k,'nonnegative dyadic required')
    y=h[-1]
    if k:
        t=k
        for c in h[-2::-1]:
            y=(c<<t)-p*y
            t+=k
    else:
        for c in h[-2::-1]:
            y=c-p*y
    return (y>0)-(y<0)

def trial_grid(d,density):
    """Heuristic samples in order of increasing |t|, including both tails."""
    def r(y):
        e=math.floor(y)-20
        v=round(2**(y-e))
        return Q(v<<e) if e>=0 else Q(v,1<<(-e))
    # No property of the cotangent grid is assumed by the verifier.
    b=d+40
    points={Q(0),Q(1<<b)}
    for j in range(1,(d+1)*density):
        theta=math.pi*j/((d+1)*density)
        y=math.pi/math.log(2)/math.tan(theta)
        if -b<y<b:
            points.add(r(y))
    return sorted(points)

def isolate(f,g):
    """Collect exact alternating-sign intervals, rejecting overlaps."""
    def signs(x): return dyadic_sign(f,x),dyadic_sign(g,x)
    def refine(x,y,s,t,k=0):
        if s==t: return []
        if s[0]==t[0] or s[1]==t[1]:
            return [(y,t)]
        check(k<96, 'unresolved overlapping brackets')
        m=(x+y)/2
        u=signs(m)
        if 0 in u:
            m=(2*x+2*m)/4
            u=signs(m)
            check(0 not in u, 'hit zeros twice')
        return refine(x,m,s,u,k+1)+refine(m,y,u,t,k+1)
    for density in (2,4,8,16):
        x=Q(0)
        s=signs(x)
        cert=[(x,s)]
        for y in trial_grid(len(g)-1,density)[1:]:
            t=signs(y)
            if 0 in t: continue
            cert.extend(refine(x,y,s,t))
            x,s=y,t
        if len(cert)==len(f)+len(g)-1: return [x for x,s in cert]
    raise ArithmeticError('Not all roots isolated. No conclusion.')

def verify(f,g,points):
    check(len(g)==len(f)+1,'consecutive degrees')
    check(points[0]==0 and all(x<y for x,y in zip(points,points[1:])),'ordered endpoints')
    seq=[]
    prev=None
    for x in points:
        s=dyadic_sign(f,x),dyadic_sign(g,x)
        check(0 not in s,'root at endpoint')
        if prev is not None:
            c=[i for i in (0,1) if prev[i]!=s[i]]
            check(len(c)==1,'expected one sign change per interval')
            seq.append('fg'[c[0]])
        prev=s
    seq=''.join(seq)
    check(seq.count('f')==len(f)-1 and seq.count('g')==len(g)-1,'root count shortfall')
    expected='gf'*(len(f)-1)+'g'
    return seq,[j+1 for j,(x,y) in enumerate(zip(seq,expected)) if x!=y]

def data_hash(h):
    return hashlib.sha256((' '.join(map(str,h))+'\n').encode('ascii')).hexdigest()

def process(n,a,left,right,certificate=None):
    (lo,hi),i=cases(n,pattern(a,left),pattern(a,right))
    f,g=(numerator(n,v,d) for w,v,d in (lo,hi))
    if certificate:
        points=[Q(p,1<<k) for p,k in certificate['dyadics']]
    else:
        points=isolate(f,g)
    seq,wrong=verify(f,g,points)
    record=dict(n=n,a=a,patterns=[left,right],reflection=i,
                degrees=[len(f)-1,len(g)-1],positive_coefficients=[min(h)>0 for h in (f,g)],
                sha256=[data_hash(h) for h in (f,g)],root_order_nearest_zero_first=seq,
                positions_different_from_interlacing=wrong,
                dyadics=[[v.numerator,v.denominator.bit_length()-1] for v in points])
    if certificate: check(certificate==record,'wrong certificate contents')
    print(n,a,left,right,'degrees',record['degrees'],'positive coefficients',record['positive_coefficients'],
          'wrong positions',len(wrong),wrong[:10], 'outermost roots',seq[-12:])
    return record,f,g

if __name__=='__main__':
    import argparse
    cli=argparse.ArgumentParser()
    cli.add_argument('--check',type=Path)
    cli.add_argument('--save',type=Path)
    cli.add_argument('--coefficients',type=Path)
    cli.add_argument('n',type=int,nargs='?',default=29)
    cli.add_argument('a',type=int,nargs='?',default=7)
    cli.add_argument('left',nargs='?',default='45312')
    cli.add_argument('right',nargs='?',default='35412')
    args=cli.parse_args()
    if args.check:
        c=json.loads(args.check.read_text())
        out,f,g=process(c['n'],c['a'],*c['patterns'],certificate=c)
    else:
        out,f,g=process(args.n,args.a,args.left,args.right)
    if args.save: args.save.write_text(json.dumps(out,separators=(',',':'))+'\n')
    if args.coefficients: args.coefficients.write_text(json.dumps([f,g])+'\n')
