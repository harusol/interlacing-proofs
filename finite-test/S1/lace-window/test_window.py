"""Independent checks, including singular cases, negative controls and full enumeration."""
import itertools
import math
from pathlib import Path
import random
import sys

from window import barycentric, det, edgewise, from_faces, negative, tn, transform, window

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "interlacing" / "checks"))
import General as four  # independent four-parameter characterization in FourCriterion.lean


def lace(p, start, end):
    n = len(p)-1
    return [[row[k-t] if t <= k <= t+n else 0 for k in range(start, end+n+1)]
            for t in range(start, end+1) for row in p]


def small_tests():
    total = 0
    for m, n, alphabet in [(3, 4, 2), (4, 3, 2), (3, 3, 3), (2, 2, 5)]:
        for values in itertools.product(range(alphabet), repeat=m*n):
            a = [values[i*n:(i+1)*n] for i in range(m)]
            assert tn(a) == (negative(a) is None), a
            total += 1
    print("exhaustive rectangular test matrices", total)


def faces_from_h(h):
    return [[sum(math.comb(m-j, i-j)*row[j] for j in range(i+1)) for i in range(m+1)]
            for m, row in enumerate(h)]


def via_carriers(f):
    """Invert the binomial totals, act on face counts, change basis back."""
    n = len(f)-1
    b = [[0]*(n+1) for _ in f]
    for m, row in enumerate(f):
        for i, x in enumerate(row):
            b[m][i] = x - sum(math.comb(m, k)*b[k][i] for k in range(m))
    out = []
    for j in range(n+1):
        refined = [sum(math.comb(n-j, s-j)*b[s][i] for s in range(j, n+1))
                   for i in range(n+1)]
        out.append([sum((-1)**(k-i)*math.comb(n-i, k-i)*refined[i] for i in range(k+1))
                    for k in range(n+1)])
    return out


def positive_tests():
    rng = random.Random(6402)
    for _ in range(100):
        m, n = rng.randint(2, 6), rng.randint(2, 6)
        a = [[int(i == j) for j in range(n)] for i in range(m)]
        for _ in range(24):
            i = rng.randrange(m-1)
            j = i+1
            if rng.getrandbits(1):
                i, j = j, i
            c = rng.randint(1, 5)
            a[i] = [x+c*y for x, y in zip(a[i], a[j])]
            a = list(map(list, zip(*a)))
            m, n = n, m
        j = rng.randrange(m)
        a.insert(j, a[j][:])
        a.insert(rng.randrange(m+2), [0]*n)
        assert tn(a) and negative(a) is None
    print("positive products with repeated and zero rows", 100)


def transformed_tests():
    rng = random.Random(6401)
    total = 0
    for n in range(1, 6):
        for _ in range(80):
            h = [[1]] + [[1] + [rng.randrange(0, 12) for _ in range(m-1)] + [0]
                         for m in range(1, n+1)]
            p = transform(h)
            f = faces_from_h(h)
            assert from_faces(f) == via_carriers(f) == p
            w = window(p)
            assert det(p) == math.prod(map(sum, h))
            assert w == [row[1:-1] for row in lace(p, 0, 1)[1:-1]]
            all_cols = negative(w)
            contiguous = negative(w, consecutive=True)
            assert tn(w) == (all_cols is None) == tn(lace(p, -2, 2)), h
            assert det(w[:n]) == det(w[n:]) == det(p) != 0
            assert (contiguous is None) == (all_cols is None)
            if contiguous:
                assert len(contiguous["rows"]) == len(all_cols["rows"])
                cols = contiguous["columns"]
                assert cols == list(range(cols[0], cols[-1]+1))
            total += 1
    print("recurrence arrays with matching least orders, ranks and five-block checks", total)


def four_tests():
    counts = [0, 0]
    for s, b, d, c in itertools.product(range(7), range(8), range(7), range(-4, 71)):
        p = four.block(s, b, d, c)
        if sum(p[0]) <= 0:
            continue
        ok = tn(window(p))
        assert ok == four.predicted(s, b, d, c), (s, b, d, c)
        counts[ok] += 1
    print("size-four arrays with positive mass", sum(counts), "accepted", counts[1])


def families():
    for n in range(1, 25):
        p = barycentric(n)
        assert tn(window(p)) and tn(lace(p, -2, 2))
        assert det(p) == math.prod(math.factorial(i) for i in range(1, n+1))
        if n <= 6:
            assert negative(window(p)) is None
    count = 0
    for n in range(1, 21):
        for r in range(1, 23):
            p = edgewise(n, r)
            a = window(p)
            assert det(p) == r**(n*(n-1)//2)
            assert tn(a) == (n <= r) == tn(lace(p, -1, 1)), (n, r)
            if n <= 5:
                assert (negative(a) is None) == (n <= r)
            if n > r:
                w = [a[r][:2], a[n][:2]]
                assert det(w) == -math.comb(n+r-2, r-1)
            count += 1
    print("barycentric sizes", 24, "edgewise pairs", count)


def example():
    a = from_faces([[1], [1, 1], [1, 4, 3], [1, 12, 24, 13], [1, 30, 113, 142, 58]])
    assert a == four.block(2, 3, 2, 4)
    w = window(a)
    w0 = negative(w)
    assert not tn(w) and tn(a)
    assert w0["rows"] == [2, 4, 5, 6] and w0["determinant"] == -290
    assert det(w[2:6]) == -232
    assert negative(w, consecutive=True) == w0
    for k, j, expected in (
        (2, 0, [334,160,75,23,18,0,0]),
        (2, 1, [160,334,388,165,388,334,160]),
        (3, 0, [2262,1058,119,229,334,0]),
    ):
        assert [det([r[j:j+k] for r in w[i:i+k]]) for i in range(9-k)] == expected
    assert w == [r[::-1] for r in w[::-1]]
    assert sum(math.comb(8,k)*(5-k) for k in range(1,5)) == 298
    # With a zero middle column the consecutive test alone is unsound.
    dependent = [[0,0,1],[1,0,0],[0,0,0]]
    assert negative(dependent, consecutive=True) is None
    assert negative(dependent)["determinant"] == -1
    gap = [[1, 1, 1, 0, 0], [0, 1, 1, 1, 0], [0, 0, 1, 1, 1]]
    assert tn(gap[:2]) and tn(gap[1:])
    assert det([row[1:4] for row in gap]) == -1
    print("paper: 20 local determinants, reversal and two rank-deficient controls passed")
    print("tetrahedron: first negative order", len(w0["rows"]), "values", -290, -232)
    # Dropping full rank makes the conclusion false. The zero interior rows
    # leave a scalar Toeplitz band with stencil (1,1,1).
    singular = [[1, 1, 1, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 1, 1, 1]]
    assert det(singular) == 0
    assert tn(window(singular)) and negative(window(singular)) is None
    t = lace(singular, 0, 2)
    assert det([t[i][1:4] for i in (0, 4, 8)]) == -1
    print("singular negative control: window passes, three-block determinant -1")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("tests require Python assertions")
    example()
    small_tests()
    positive_tests()
    transformed_tests()
    four_tests()
    families()
