"""Exact Lace minors for the four-parameter tetrahedron family."""
from itertools import combinations


def block(s, B, d, c):
    # Numbers of interior vertices in dimensions 1,2,3; middle theta_4 coefficient.
    w = 1+6*s+4*B
    h = [[1, 0], [1,s,0], [1,3*s+B,B,0], [1,w+d-1,w+c,d,0]]
    P = [[1,0], [0,1]]
    for row in h[1:]:
        Q = [row]
        for p in P:
            Q.append([x+y-z for x,y,z in zip(Q[-1], [0]+p, p+[0])])
        P = Q
    assert P == [p[::-1] for p in P[::-1]]
    return P


def det(A):
    a = [list(row) for row in A]
    sign = prev = 1
    n = len(a)
    for j in range(n-1):
        if not a[j][j]:
            k = next((k for k in range(j+1,n) if a[k][j]), None)
            if k is None:
                return 0
            a[j],a[k] = a[k],a[j]
            sign *= -1
        t = a[j][j]
        for i in range(j+1,n):
            for k in range(j+1,n):
                u = a[i][k]*t-a[i][j]*a[j][k]
                assert u % prev == 0
                a[i][k] = u // prev
        prev = t
    return sign*a[-1][-1]


def minor(P, I, J):
    def row(i):
        u,j = divmod(i,len(P))
        return [P[j][k-u] if 0 <= k-u < len(P[j]) else 0 for k in J]
    return det([row(i) for i in I])


def group(s,B,d,c):
    P = block(s,B,d,c)
    assert d > 1
    # Clear d^2 - 1.
    _,f,e,_,_ = P[0]
    A = [d*d-1, d*e-f, d*f-e]
    return [A[::-1]]+[row[1:4] for row in P[1:4]]+[A]


def predicted(s,B,d,c):
    y = c-2*(d-1)
    return (min(s,B,d) >= 1 and y*(B+1) >= (d-1)*(6*s-2)
            and y*(s+B) <= (d-1)*(3*s*s+(2*s-2)*B+1))


def witness(P):
    tests = [((4,5),(1,4)), ((4,5),(1,2)), ((4,5),(1,3)),
             ((3,4),(1,2)), ((1,2),(2,3)),
             ((-1,0,1),(0,2,3)), ((-1,0,1),(0,1,3)),
             ((-1,0,1,2),(0,1,2,3)), ((3,4,5,6),(1,2,3,4)),
             ((2,3,6,7),(1,2,3,4))]
    for I,J in tests:
        v = minor(P,I,J)
        if v < 0:
            return I,J,v


def factored(P,s,B,d,c):
    F = sum(P[0])
    y = c-2*(d-1)
    low = (B+1)*y-(6*s-2)*(d-1)
    high = (d-1)*(3*s*s+(2*s-2)*B+1)-(s+B)*y
    assert cross(P) == F*(B-1)*low
    assert minor(P,(-1,0,1,2),range(4)) == F*high
    u,v = [minor(P,(-1,0,1),(0,k,3)) for k in (2,1)]
    assert u+v == F*(B-1)*(d-1) and u-v == (d+1)*low
    u,v = [minor(P,(1,2),(k,3)) for k in (2,1)]
    assert u+v == F*(s+B) and u-v == (s+B)*(6*s-2+y)-(2*s+2)*(B+d)
    assert minor(P,(2,3,6,7),range(1,5)) == u*u-v*v


def local(s,B,d,c):
    G = group(s,B,d,c)
    H = [(a,b-a-c,c) for a,b,c in G]
    for n in (1,2,3):
        for I in combinations(H,n):
            for J in combinations(range(3),n):
                if det([[row[j] for j in J] for row in I]) < 0:
                    return False
    return True


def cross(P):
    return minor(P,range(3,7),range(1,5))


if __name__ == '__main__':
    for s in range(1,9):
        for t in range(1,9):
            P = block(s,2*s-1,1+t,4*t)
            assert cross(P) == -4*t*(s-1)**2*(28*s-4+6*t)
    print('cross minor calibration:', cross(block(2,3,2,4)))
    num = valid = 0
    for s in range(7):
        for B in range(8):
            for d in range(7):
                for c in range(-4,71):
                    h = s,B,d,c
                    P = block(*h)
                    ok = predicted(*h)
                    factored(P,*h)
                    if d > 1:
                        assert local(*h) == ok, h
                    # Include 3,4 on nonconsecutive pairs for the singular case.
                    assert (witness(P) is None) == ok, (h,witness(P))
                    num += 1
                    valid += ok
    print('tested, accepted',num,valid)
