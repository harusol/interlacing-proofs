"""Test the eight Lace minors in tetrahedron.md. Python 3.9+, integer arithmetic."""
from argparse import ArgumentParser
from itertools import permutations, product
from math import prod

# Zero-based, in the order of the table in tetrahedron.md.
MINORS = (
    ((4, 5), (1, 4)),
    ((3, 4), (1, 2)),
    ((1, 2), (2, 3)),
    ((-1, 0, 1), (0, 2, 3)),
    ((-1, 0, 1), (0, 1, 3)),
    ((2, 3, 6, 7), (1, 2, 3, 4)),
    ((3, 4, 5, 6), (1, 2, 3, 4)),
    ((-1, 0, 1, 2), (0, 1, 2, 3)),
)


def column_polynomials(s, B, d, c):
    """Reconstruct coefficient lists by the subdivision recurrence."""
    columns = [[1]]
    for first in ([1, 0], [1, s, 0], [1, 3*s+B, B, 0],
                  [1, 6*s+4*B+d, 1+6*s+4*B+c, d, 0]):
        rows = [first]
        for old in columns:
            rows.append([a+b-c0 for a, b, c0 in zip(rows[-1], [0]+old, old+[0])])
        columns = rows
    return columns


def selection(rows, cols):
    for p in permutations(cols):
        inversions = sum(i > j for k, i in enumerate(p) for j in p[k+1:])
        yield (-1)**inversions, tuple(zip(rows, p))


TERMS = [list(selection(*m)) for m in MINORS]


def test(s, B, d, c):
    """Return the eight determinants, checking the independent parameter test."""
    F = 2+12*s+8*B+2*d+c
    if min(s, B, d) < 0 or F <= 0:
        raise ValueError('The theorem requires s, B, d >= 0 and F > 0.')
    y = c-2*(d-1)
    L = (B+1)*y-(6*s-2)*(d-1)
    K = (d-1)*(3*s*s+(2*s-2)*B+1)-(s+B)*y
    P = column_polynomials(s, B, d, c)

    def entry(i, j):
        u, row = divmod(i, 5)
        return P[row][j-u] if 0 <= j-u < 5 else 0

    values = [sum(sign*prod(entry(i, j) for i, j in edges)
                  for sign, edges in terms) for terms in TERMS]
    allowed = min(s, B, d) >= 1 and min(L, K) >= 0
    if (min(values) >= 0) != allowed or values[-2:] != [F*(B-1)*L, F*K]:
        raise ArithmeticError((s, B, d, c, values))
    return values


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('parameters', type=int, nargs='*', help='s B d c')
    parser.add_argument('--test', action='store_true', help='also check a finite parameter grid')
    args = parser.parse_args()
    data = args.parameters or [2, 3, 2, 4]
    if len(data) != 4:
        parser.error('expected four integers s B d c')
    try:
        values = test(*data)
    except ValueError as exc:
        parser.error(str(exc))
    print('s B d c:', *data)
    for (rows, cols), value in zip(MINORS, values):
        print('rows', rows, 'columns', cols, 'det', value)
    print('Fully interlacing:', min(values) >= 0)
    if args.test:
        count = positive = 0
        for s, B, d, c in product(range(7), range(8), range(7), range(-4, 71)):
            if 2+12*s+8*B+2*d+c > 0:
                positive += min(test(s, B, d, c)) >= 0
                count += 1
        print('Admissible inputs checked:', count, 'passing:', positive)


if __name__ == '__main__':
    main()
