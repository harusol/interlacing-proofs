"""Check the polynomial identities and the 55 local minors in the tetrahedron proof.
Run with Python 3.9+ using only the standard library. No sampling or floats.
"""
from itertools import combinations, permutations
from math import prod


class Poly(dict):
    """Sparse Z[S,T,D,u,v]. Keys are exponent tuples."""
    @staticmethod
    def of(x):
        if isinstance(x, Poly):
            return x
        if type(x) != int:
            raise TypeError(x)
        return Poly({(0,)*5: x}) if x else Poly()

    def __add__(self, other):
        out = Poly(self)
        for m, a in self.of(other).items():
            out[m] = out.get(m, 0) + a
            if out[m] == 0:
                del out[m]
        return out

    __radd__ = __add__

    def __neg__(self):
        return Poly((m, -a) for m, a in self.items())

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        out = Poly()
        other = self.of(other)
        for x, a in self.items():
            for y, b in other.items():
                m = tuple(i+j for i,j in zip(x,y))
                out[m] = out.get(m,0) + a*b
                if not out[m]:
                    del out[m]
        return out

    __rmul__ = __mul__


def check(test, label):
    if not test:
        raise ValueError(label)


def det(rows, cols):
    n = len(cols)
    def term(p):
        inv = sum(x > y for i,x in enumerate(p) for y in p[i+1:])
        return (-1)**inv * prod(row[j] for row,j in zip(rows,p))
    return sum(term(p) for p in permutations(cols))


def main():
    S,T,D,u,v = (Poly({tuple(int(i==j) for j in range(5)):1}) for i in range(5))
    s,B,d = 1+S,1+T,1+D
    lo,hi = 6*s-2, 3*s*s+(2*s-2)*B+1
    check(hi*(B+1)-lo*(s+B) == S*T*(2*B+3*s+1), 'ordered endpoints')
    # x = X/N is the weighted average of lo/(B+1) and hi/(s+B).
    N = (B+1)*(s+B)*(u+v)
    X = lo*(s+B)*u + hi*(B+1)*v
    Nc = D*(2*N+X)
    # These are the five rows of H multiplied by N.
    A = [(6*s+4*B+d-1)*N-X, (d+1)*X, (d+1)*N]
    R = [(1+3*s+3*B+d)*N, lo*N+D*X, (B+d)*N]
    C = [(s+2*B+d)*N, 8*s*N+D*X, (s+2*B+d)*N]
    H = [A,R,C,R[::-1],A[::-1]]
    counts = []
    for k in range(1,4):
        count = 0
        for I in combinations(range(5), k):
            for J in combinations(range(3), k):
                z = det([H[i] for i in I], J)
                check(all(a >= 0 for a in z.values()), ('negative coefficient', I,J))
                count += 1
        counts.append(count)
    check(counts == [15,30,10], 'incomplete list')
    # Independently build the target rows by P[m,j+1]=P[m,j]+(x-1)P[m-1,j].
    # Each row is multiplied by N. The polynomial variable here is distinct from X.
    zero = Poly()
    P = [[N]]
    for start in ([N,zero], [N,s*N,zero], [N,(3*s+B)*N,B*N,zero],
                  [N,(6*s+4*B+d)*N,(1+6*s+4*B)*N+Nc,d*N,zero]):
        rows = [start]
        for prev in P:
            rows.append([a+b-c for a,b,c in zip(rows[-1],[zero]+prev,prev+[zero])])
        P = rows
    # Right factor maps (a,z,b) to (a,a+z+b,b). Undo the d+1 scale
    # on the two outer rows by clearing denominators on both sides.
    G = [[a,a+z+b,b] for a,z,b in H]
    for i in (1,2,3):
        check(P[i] == [zero]+G[i]+[zero], ('interior row', i))
    prev, nxt = G[-1]+[zero], [zero]+G[0]
    for i,l,r in ((4,d,1),(0,1,d)):
        target = P[i][1:] if i == 4 else P[i][:-1]
        check(P[i][0 if i==4 else -1] == zero, 'support')
        check([l*a+r*b for a,b in zip(prev,nxt)] == [(d+1)*a for a in target], ('join',i))
    print('Local minors with nonnegative coefficients:', counts, 'total',sum(counts))
    print('Interval, five recurrence rows and both joins: exact identities verified.')


if __name__ == '__main__':
    main()
