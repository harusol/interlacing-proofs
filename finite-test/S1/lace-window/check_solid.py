"""Check Proposition 2 on trivial subdivisions, directly from the face numbers."""
from math import comb
from window import det, from_faces, window


def check(n):
    faces = [[comb(m, i) for i in range(m + 1)] for m in range(n + 1)]
    w = window(from_faces(faces))
    assert w == [[int((i - j) % n == 0) for j in range(n)] for i in range(2*n)]
    assert det([[w[i][j] for j in [0, 1]] for i in [1, n]]) == -1
    solid = special = 0
    least = None
    for r in range(1, n + 1):
        for row in range(2*n-r+1):
            for col in range(n-r+1):
                v = det([t[col:col+r] for t in w[row:row+r]])
                solid += 1
                if r < n:
                    assert v in (0, 1)
                else:
                    assert v == (-1)**((n-1)*row)
                if col == 0 and row < n:
                    special += 1
                    if v < 0 and least is None:
                        least = r
    assert special == n*n
    assert least == (n if n % 2 == 0 else None)
    return solid, special


if __name__ == "__main__":
    totals = [check(n) for n in range(3, 25)]
    print("Trivial simplex, sizes 3 to 24. Negative order-two witness in every size.")
    print(sum(x for x, _ in totals), "solid minors checked, including",
          sum(y for _, y in totals), "Goodman-Sun special minors.")
    print("First negative special minor at order n in even sizes, none in odd sizes.")
