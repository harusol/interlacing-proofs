"""Signed remainder checks for the paired Veronese theorem and its applications."""
from itertools import combinations
from random import Random

from math import gcd
from functools import lru_cache

def rem_test(f,g):
    """Test ordered interleaving f <= g given f real-rooted; includes zeros in common."""
    # a positive multiple of -(g mod f) must have degree deg(f)-1
    # with positive leading coefficient, or vanish identically.
    while len(f)>1:
        if len(g)==len(f)+1:
            a = g[-1]*f[-1]
            b = g[-2]*f[-1]-g[-1]*f[-2]
            c = f[-1]*f[-1]
            r = [(a*f[j-1] if j else 0)+b*f[j]-c*g[j] for j in range(len(f)-1)]
        elif len(g)==len(f):
            r = [g[-1]*x-f[-1]*y for x,y in zip(f[:-1],g[:-1])]
        else:
            return False
        if r[-1]<=0:
            return not any(r)
        div = gcd(*r)
        f,g = [t//div for t in r],f
    return len(g)<=2


@lru_cache(maxsize=30000)
def real(f):
    # Repeated roots: a vanishing remainder can leave a non-real gcd.
    # Test all derivatives, starting at a constant.
    if len(f)<=2:
        return True
    d = tuple(i*f[i] for i in range(1,len(f)))
    return real(d) and rem_test(d,f)


if not __debug__:
    raise RuntimeError("Run without -O so all checks are active")


def strict(f, g):
    while len(f) > 1:
        if len(g) == len(f) + 1:
            a, b, c = g[-1]*f[-1], g[-2]*f[-1]-g[-1]*f[-2], f[-1]**2
            r = [(a*f[j-1] if j else 0)+b*f[j]-c*g[j] for j in range(len(f)-1)]
        elif len(g) == len(f):
            r = [g[-1]*x-f[-1]*y for x, y in zip(f[:-1], g[:-1])]
        else:
            return False
        if r[-1] <= 0:
            return False
        factor = gcd(*r)
        f, g = tuple(x//factor for x in r), f
    return len(g) <= 2


def add(f, g):
    d = max(len(f), len(g))
    return tuple(x+y for x,y in zip(f+(0,)*(d-len(f)), g+(0,)*(d-len(g))))


def mul(f, g):
    v = [0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):
            v[i+j] += x*y
    return tuple(v)


def polynomial(roots):
    f = (1,)
    for c in roots:
        f = mul(f,(c,1))
    return f


def sections(h, r, s):
    for _ in range(s):
        h = mul(h,(1,)*r)
    return tuple(h[i::r] for i in range(r))


def simple_negative(f):
    while f[0] == 0:
        f = f[1:]
    assert real(f)
    if len(f) > 1:
        assert strict(tuple(i*x for i,x in enumerate(f) if i), f)
    return f


def verify(p, q, proportional, r, s):
    assert real(p) and real(q) and rem_test(p,q)
    P, Q = sections(p,r,s), sections(q,r,s)
    occ = 0
    for group in (P,Q):
        normalized = [simple_negative(f) for f in reversed(group)]
        for f,g in combinations(normalized,2):
            # Removing zero factors at the right end can swap the orientation.
            assert strict(f,g) or strict(g,f), (f,g)
    sequence = [f for pair in zip(P[::-1],Q[::-1]) for f in pair]
    for i,j in combinations(range(2*r),2):
        f,g = sequence[i],sequence[j]
        assert rem_test(f,g), (p,q,r,s,i,j,f,g)
        if p[0]*q[0] and (not proportional or i//2 != j//2):
            assert strict(f,g)
        occ += 1
    extra = 0
    for i,g in enumerate(sections(q,r,s+1)):
        direct = (0,)
        for j,f in enumerate(Q):
            direct = add(direct,f if j<=i else (0,)+f)
        assert direct==g
        if p[0]*q[0]:
            assert strict(P[i],g)
            extra += 1
    return occ,extra


def check_edge():
    # h_m for barycentric subdivision, initially equal to the boundary polynomial.
    h = [(1,), (1,)]
    for m in range(2,10):
        old = h[-1]+(0,)
        h.append(tuple((j+1)*old[j]+(m-j)*old[j-1] for j in range(m)))
    boundary = h.copy()
    total = 0
    for r in (2,3,5,4,2):
        for m in range(2,len(h)):
            h[m] = sections(h[m],r,m)[0]
            boundary[m] = sections(boundary[m],r,m-1)[0]
            theta = tuple(x-y for x,y in zip(h[m],boundary[m]))
            assert len(h[m])==len(boundary[m])==m and min(theta)>=0
            assert theta[0]==0 and theta[1]>0 and theta[-1]>0
            assert strict(h[m-1],h[m]) and strict(h[m-1],theta)
            total += 1
    return total


def main():
    rng = Random(720044)
    pairs = comparisons = unequal = 0
    distinct = set()
    for roots in [(), (1,), (0,), (0,0,1), (1,)*4, (1,1,3,4)] + [
            tuple(rng.randrange(j%2,5) for _ in range(rng.randrange(2,9)))
            for j in range(12)]:
        q = polynomial(roots)
        test = [(q,True)]
        if roots:
            terms = [polynomial(roots[:i]+roots[i+1:]) for i in range(len(roots))]
            f = (0,)
            for g in terms:
                f = add(f,g)
            test.extend([(terms[0],False),(f,False),(add(f,q),False)])
        for p,proportional in test:
            distinct.add((p, q))
            pairs += 1
            for r in (2,3,4,6):
                for s in (1,2,5):
                    checks,other = verify(p,q,proportional,r,s)
                    comparisons += checks
                    unequal += other
    print("Input cases:", pairs)
    print("Distinct coefficient pairs:", len(distinct))
    print("Section comparisons:",comparisons)
    print("Strict unequal-order comparisons:",unequal)
    print("Iterated edgewise checks:",check_edge())


if __name__=='__main__':
    main()
