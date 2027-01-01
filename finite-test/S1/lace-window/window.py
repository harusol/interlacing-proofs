"""Decide full interlacing for a feasible f-triangle. Python 3.9+, exact integers."""
import argparse
import json
from itertools import combinations
from math import comb, gcd
from pathlib import Path


def _echelon(matrix):
    """One pass of adjacent Neville elimination, with positive row rescaling."""
    a = [list(row) for row in matrix if any(row)]
    if any(x < 0 for row in a for x in row):
        return None
    if not a:
        return []
    start = 0
    for j in range(len(a[0])):
        if start == len(a):
            break
        end = start
        while end < len(a) and a[end][j]:
            end += 1
        if any(row[j] for row in a[end:]):
            return None
        if end == start:
            continue
        for i in range(end - 1, start, -1):
            p, q = a[i - 1], a[i]
            row = [p[j] * y - q[j] * x for x, y in zip(p, q)]
            if min(row) < 0:
                return None
            scale = gcd(*row)
            a[i] = [x // scale for x in row] if scale else row
        a = [row for row in a if any(row)]
        start += 1
    return a


def tn(matrix):
    """Test a rectangular integer matrix, including singular and zero cases."""
    if (matrix and any(len(row) != len(matrix[0]) for row in matrix)) or any(
            type(x) is not int for row in matrix for x in row):
        raise ValueError("expected a rectangular matrix of integers")
    u = _echelon(matrix)
    if u is None:
        return False
    v = _echelon(list(zip(*u)))
    return v is not None and len(v) == len(u) and all(
        (x > 0 if i == j else x == 0) for i, row in enumerate(v) for j, x in enumerate(row))


def transform(h):
    """Input rows h_m in ascending powers, padded through degree m."""
    if len(h) < 2 or h[0] != [1]:
        raise ValueError("need positive size and h_0 = 1")
    rows = [[1]]
    for m, p in enumerate(h[1:], 1):
        if (len(p) != m + 1 or any(type(x) is not int for x in p)
                or p[0] != 1 or p[-1] != 0 or sum(p) == 0):
            raise ValueError(f"invalid polynomial in size {m}")
        old = rows
        rows = [p[:]]
        for prev in old:
            rows.append([a + b - c for a, b, c in zip(rows[-1], [0] + prev, prev + [0])])
    return rows


def from_faces(faces):
    """Face counts including the empty face. Feasibility is an input assumption."""
    h = []
    for m, f in enumerate(faces):
        if (len(f) != m + 1 or any(type(x) is not int or x < 0 for x in f)
                or f[0] != 1 or f[-1] == 0):
            raise ValueError(f"invalid face counts in size {m}")
        h.append([sum((-1)**(k-i) * comb(m-i, k-i) * f[i] for i in range(k+1))
                  for k in range(m+1)])
    return transform(h)


def window(p):
    """Lace row labels 1..2n and column labels 1..n, both inclusive."""
    return [row[1:] for row in p[1:]] + [row[:-1] for row in p[:-1]]


def edgewise(n, r):
    if min(n, r) < 1:
        raise ValueError("positive size and stride required")
    b = [1]
    for _ in range(n):
        partial = [0]
        for x in b:
            partial.append(partial[-1] + x)
        b = [partial[min(k+1, len(b))] - partial[max(0, k+1-r)]
             for k in range(len(b)+r-1)]
    return [[b[r*k-j] if 0 <= r*k-j < len(b) else 0 for k in range(n+1)]
            for j in range(n+1)]


def barycentric(n):
    if n < 1:
        raise ValueError("positive size required")
    return [[sum((-1)**a * comb(n+1, a) * (k-a)**j * (k-a+1)**(n-j)
                 for a in range(k+1)) for k in range(n+1)] for j in range(n+1)]


def det(a):
    """Fraction-free elimination with row pivoting. Independent of the TN test."""
    if not a:
        return 1
    a = list(map(list, a))
    sign = divisor = 1
    for j in range(len(a)-1):
        if not a[j][j]:
            i = next((i for i in range(j+1, len(a)) if a[i][j]), None)
            if i is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign *= -1
        for i in range(j+1, len(a)):
            for k in range(j+1, len(a)):
                x = a[i][k]*a[j][j] - a[i][j]*a[j][k]
                if x % divisor:
                    raise ArithmeticError("non-exact division")
                a[i][k] = x // divisor
        divisor = a[j][j]
    return sign * a[-1][-1]


def negative(a, *, consecutive=False):
    """Find a least-order obstruction. Restrict columns only with full column rank.

    The default keeps the unrestricted enumeration as a reference, including
    for matrices with dependent columns. Both variants take exponential time.
    """
    if not a:
        return None
    n = len(a[0])
    for d in range(1, min(len(a), n) + 1):
        for ii in combinations(range(len(a)), d):
            sets = ((range(j, j+d) for j in range(n-d+1)) if consecutive
                    else combinations(range(n), d))
            for jj in sets:
                minor = [[a[i][j] for j in jj] for i in ii]
                value = det(minor)
                if value < 0:
                    return dict(rows=[i+1 for i in ii], columns=[j+1 for j in jj],
                                determinant=value, matrix=minor)
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--faces", type=Path, help="JSON array, or object containing faces")
    group.add_argument("--edgewise", nargs=2, type=int, metavar=("N", "R"))
    group.add_argument("--barycentric", type=int, metavar="N")
    parser.add_argument("--witness", action="store_true",
                        help="find a least-order negative minor using consecutive columns")
    args = parser.parse_args()
    if args.edgewise:
        p = edgewise(*args.edgewise)
    elif args.barycentric is not None:
        p = barycentric(args.barycentric)
    else:
        f = (json.loads(args.faces.read_text()) if args.faces else
             [[1], [1, 1], [1, 4, 3], [1, 12, 24, 13], [1, 30, 113, 142, 58]])
        if isinstance(f, dict):
            f = f["faces"]
        if isinstance(f, dict):
            f = [f[str(i)] for i in range(len(f))]
        p = from_faces(f)
    a = window(p)
    result = {"n": len(p)-1, "fully_interlacing": tn(a)}
    if args.witness and not result["fully_interlacing"]:
        # The first n rows are a basis. Check this before using the shortcut
        # so that an invalid externally supplied table cannot silently pass.
        if not det(a[:len(p)-1]):
            raise ArithmeticError("singular top half of window")
        result["negative_minor"] = negative(a, consecutive=True)
        if result["negative_minor"] is None:
            raise ArithmeticError("inconsistent tests")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
