"""Recheck the example from the geometric instructions, with the standard library only."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import comb, prod


def det(a):
    n = len(a)
    return sum((-1) ** sum(p[i] > p[j] for i, j in combinations(range(n), 2))
               * prod(a[i][p[i]] for i in range(n)) for p in permutations(range(n)))


def mean(*points):
    return tuple(sum(xs) / len(points) for xs in zip(*points))


def faces(cells, k):
    return {frozenset(f) for c in cells for f in combinations(c, k)}


def counts(cells):
    return [len(faces(cells, k)) for k in range(len(cells[0]) + 1)]


def split(cells, target):
    containing = [c for c in cells if set(target) <= set(c)]
    assert containing
    new = mean(*target)
    assert all(new not in c for c in cells)
    return ([c for c in cells if c not in containing] +
            [tuple(new if x == t else x for x in c) for c in containing for t in target])


def triangle(a, b, c):
    o = mean(a, b, c)
    path = [v for x, y in ((a, b), (b, c), (c, a)) for v in (x, mean(x, x, y), mean(x, y, y))]
    fan = [(o, u, v) for u, v in zip(path, path[1:] + path[:1])]
    first = (a, o, path[1])
    return split(split(fan, first), (a, o, mean(*first)))


def build():
    vertices = [tuple(Q(i == j) for j in range(4)) for i in range(4)]
    boundary = [t for abc in combinations(vertices, 3) for t in triangle(*abc)]
    origin, p = mean(*vertices), mean(vertices[0], vertices[0], vertices[1])
    cone = [(origin,) + t for t in boundary]
    tet = split(cone, (origin, p))
    old, new = faces(cone, 2), faces(tet, 2)
    assert old - new == {frozenset((origin, p))}
    assert len(new - old) == 8
    assert all(det(t) for t in tet) and sum(abs(det(t)) for t in tet) == 1
    print('Boundary, cone, final:', counts(boundary), counts(cone), counts(tet))
    print('New, deleted, net edges:', len(new-old), len(old-new), len(new)-len(old))
    f = []
    for m in range(5):
        restrictions = set()
        for support in combinations(range(4), m):
            restrictions.add(tuple(sum(all(x[i] == 0 for x in t for i in range(4) if i not in support)
                                       for t in faces(tet, k)) for k in range(m+1)))
        assert len(restrictions) == 1
        f.append(restrictions.pop())
    return f


def h(f):
    m = len(f) - 1
    return [sum(f[i] * (-1)**(j-i) * comb(m-i, j-i) for i in range(j+1)) for j in range(m+1)]


def polynomials(f):
    # Unroll the difference relation to p[n,j] = sum binom(j,r) (x-1)^r h[n-r].
    n, hs = len(f)-1, list(map(h,f))
    block = []
    for j in range(n+1):
        row = [0]*(n+1)
        for r in range(j+1):
            for i, a in enumerate(hs[n-r]):
                for k in range(r+1):
                    row[i+k] += comb(j,r)*a*comb(r,k)*(-1)**(r-k)
        block.append(row)
    return block


def window(block):
    return [r[1:] for r in block[1:]] + [r[:-1] for r in block[:-1]]


def minors(a):
    for k in range(1, min(len(a), len(a[0]))+1):
        for rows in combinations(range(len(a)), k):
            for cols in combinations(range(len(a[0])), k):
                v = det([[a[i][j] for j in cols] for i in rows])
                yield tuple(i+1 for i in rows), tuple(j+1 for j in cols), v


def mask(block):
    n = len(block)-1
    a = {(n+1)*k-i:v for i, r in enumerate(block) for k,v in enumerate(r) if v}
    assert min(a) == 0 and max(a) == n*n
    assert window(block) == [[a.get((n+1)*k-i, 0) for k in range(1, n+1)] for i in range(1, 2*n+1)]
    return a


def special(block):
    """The n**2 Goodman–Sun special minors, listed in their index order."""
    a = mask(block)
    n = len(block)-1
    def delta(alpha, beta):
        return det([[a.get((n+1)*j-i+beta, 0) for j in range(alpha+1)]
                    for i in range(alpha+1)])
    return [[delta(alpha,beta) for beta in range(1,n+1)] for alpha in range(n)]


def run():
    f = build()
    assert f == [(1,), (1,1), (1,4,3), (1,12,24,13), (1,30,113,142,58)]
    assert list(map(h, f))[-3:] == [[1,2,0], [1,9,3,0], [1,26,29,2,0]]
    print('f:', f, '\nh:', list(map(h,f)))
    block = polynomials(f)
    w = window(block)
    print('Tetrahedron special minors:', special(block))
    assert special(block)[-1] == [522, -232, 522, 2262]
    print('W:', w)
    assert det(block) == det(w[:4]) == det(w[4:]) == 2262
    table = list(minors(w))
    neg = [(r,c,d) for r,c,d in table if d < 0]
    sizes = [sum(len(r) == k for r,_,_ in table) for k in range(1,5)]
    contiguous = sum(max(c)-min(c)+1 == len(c) for _,c,_ in table)
    assert sizes == [32,168,224,70] and contiguous == 298
    assert [(r,d) for r,c,d in neg] == [((2,4,5,6),-290), ((3,4,5,6),-232), ((3,4,5,7),-290)]
    print('W counts by order:', sizes, 'with consecutive columns:', contiguous, 'negative:', neg)
    small = list(minors(block))
    assert len(small) == 251 and min(d for _,_,d in small) == 0
    print('Finite coefficient matrix:', len(small), 'minors, all nonnegative')
    hand = {(1,2): [334,160,75,23,18,0,0], (2,3): [160,334,388,165,388,334,160],
            (1,2,3): [2262,1058,119,229,334,0]}
    for cols, values in hand.items():
        assert [v for r,c,v in table if c == cols and max(r)-min(r)+1 == len(r)] == values
        print(cols, values)

    # An edge bisected once. Goodman-Sun condition (I) has Delta_3 = 0.
    tiny = polynomials([(1,), (1,1), (1,3,2)])
    a = mask(tiny)
    assert all(v >= 0 for _,_,v in minors(window(tiny)))
    assert [a[i] for i in range(5)] == [1,1,2,1,1]
    assert det([[a[1], a[4]], [a[0],a[3]]]) == 0
    assert special(tiny) == [[1,2],[0,2]]
    print('Bisected edge:', window(tiny), 'mask:', [a[i] for i in range(5)], 'Delta_3 = 0')

    # Weakening all strict signs to non-strict in (I) does not give a test.
    tri = polynomials([(1,), (1,1), (1,2,1), (1,3,3,1)])
    assert special(tri) == [[0,0,1], [0,0,1], [1,1,1]]
    assert det([window(tri)[i][:2] for i in (1,3)]) == -1
    print('Trivial triangle:', special(tri), 'W rows 2 and 4, columns 1 and 2 give -1')


if __name__ == '__main__':
    run()
