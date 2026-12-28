"""Check staircase numerators by pure divided differences. No search code needed."""
from collections import defaultdict
from math import comb, prod
from functools import lru_cache

def check(ok, why):
    if not ok: raise ArithmeticError(why)

def code(v):
    check(sorted(v) == list(range(1, len(v)+1)), 'invalid permutation')
    return tuple(sum(y<x for y in v[i+1:]) for i,x in enumerate(v))

def dominant(v):
    """Raise v to a dominant permutation using adjacent right ascents."""
    c=list(code(v))
    word=[]
    # The rightmost increase avoids padding costs for the sample (0^a,2,3,2,...).
    while True:
        i=next((i for i in range(len(c)-2,-1,-1) if c[i]<c[i+1]),None)
        if i is None: break
        c[i],c[i+1]=c[i+1]+1,c[i]
        word.append(i)
    check(all(l<=len(v)-1-i for i,l in enumerate(c)), 'Lehmer digit out of range')
    return tuple(c),tuple(reversed(word))

def apply_pi(p,i):
    # Laurent exponent at x_j is -beta[j]. All beta stay nonnegative.
    q=defaultdict(int)
    for b,c in p.items():
        a,z=b[i:i+2]
        if a<=z:
            mul,idx=c,range(a,z+1)
        else:
            mul,idx=-c,range(z+1,a)
        for r in idx:
            q[b[:i]+(r,a+z-r)+b[i+2:]]+=mul
    return {b:c for b,c in q.items() if c}

def terms(v):
    lam,word=dominant(v)
    # Discard trailing zero slots temporarily.
    p={():1}
    for h in lam[:max([i+2 for i in word]+[i+1 for i,h in enumerate(lam) if h]+[0])]:
        p={b+(j,):c*(-1)**j*comb(h,j) for b,c in p.items() for j in range(h+1)}
    for i in word:
        p=apply_pi(p,i)
    return p

@lru_cache(None)
def denominator(n):
    return prod(j**(n-j) for j in range(1,n))

def weyl(n,m,beta):
    """An unnormalized Weyl evaluation. All trailing entries of beta are zero."""
    r=len(beta)
    b=beta+(0,)*(n-r)
    z=m**comb(n-r,2)*denominator(n-r)
    for i in range(r):
        a=m*(n-1-i)+b[i]
        for j in range(i+1,n):
            z*=a-(m*(n-1-j)+b[j])
            if z==0: return 0
    return z

def atom(n,v,ms=(1,2)):
    p=terms(v)
    sign=(-1)**sum(code(v))
    seq=[]
    for m in ms:
        ans,rem=divmod(sign*sum(c*weyl(n,m,b) for b,c in p.items()),denominator(n))
        if rem: raise ArithmeticError(rem)
        seq.append(ans)
    return tuple(seq)

def pattern(a,s):
    return tuple(range(1,a+1))+tuple(a+int(x) for x in s)


def cases(n,v,u):
    check(len(v)==len(u)<=n,'pair size')
    wt=lambda a: tuple(n+1-x for x in a)+tuple(range(n-len(a),0,-1))
    w,t=wt(v),wt(u)
    i,j=[i for i in range(n) if w[i]!=t[i]]
    check(t[i]==w[j]==w[i]+1 and t[j]==w[i], 'expected a left ascent')
    d,e=sum(code(w)),sum(code(t))
    check(d+1==e and d>=3, 'lengths')
    return ((w,v,d),(t,u,e)),w[i]

def endpoint(n,w,v,d):
    A0,A,B,C=atom(n,v,(0,1,2,3))
    check(A0==0 and A>0, 'wrong leading term')
    # Twice the second elementary symmetric function of the roots
    # subtracted from the square of the first one gives their sum of squares.
    top=(A,B-(d+1)*A,C-(d+1)*B+comb(d+1,2)*A)
    ss=top[1]**2-2*top[0]*top[2]
    check(ss==B*B-2*A*C+(d+1)*A*A,'Newton sum')
    return dict(w=w,d=d,A=[A,B,C],top=top,squares_numerator=ss)

def cover(n,v,u):
    pair,i=cases(n,v,u)
    f,g=[endpoint(n,*row) for row in pair]
    F,G=f['A'][0]**2,g['A'][0]**2
    delta=f['squares_numerator']*G-g['squares_numerator']*F
    return dict(n=n,reflection=i,lower=f,upper=g,gap_numerator=delta,gap_denominator=F*G)

if __name__=='__main__':
    import json,sys
    n,a=(map(int,sys.argv[1:3]) if len(sys.argv)>2 else (29,7))
    v,u=[pattern(a,s) for s in (sys.argv[3:5] or ('45312','35412'))]
    r=cover(n,v,u)
    print(json.dumps(r,indent=2))
    check(r['gap_numerator']>0, 'No obstruction by this test')
