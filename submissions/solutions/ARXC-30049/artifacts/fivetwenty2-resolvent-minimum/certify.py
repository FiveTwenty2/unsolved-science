"""Run with python3 certify.py < candidates.txt (requires SymPy)."""

import sys
from collections import Counter
from functools import lru_cache

from sympy import Matrix, Symbol, intervals


X = Symbol("x")


@lru_cache(maxsize=1)
def graph_polynomials(code):
    """Rebuild the graph and compute its and its vertex deletions' determinants."""
    n = ord(code[0]) - 63
    matrix = Matrix.zeros(n)
    bit = 0
    for j in range(1, n):
        for i in range(j):
            if (ord(code[1 + bit // 6]) - 63) & (1 << (5 - bit % 6)):
                matrix[i, j] = matrix[j, i] = 1
            bit += 1
    minors = [matrix.minor_submatrix(i, i).charpoly(X).as_poly() for i in range(n)]
    return matrix.charpoly(X).as_poly(), minors


def roots_above_radius(charpoly, difference):
    if difference.is_zero:
        raise ValueError("identically tied pair reached the exact root counter")
    # Joint isolation sorts the distinct real roots using rational arithmetic.
    # Each dictionary identifies which input polynomials vanish at that root.
    roots = intervals([charpoly.as_expr(), difference.as_expr()])
    count = 0
    for _, owners in reversed(roots):
        if 0 in owners:
            return count  # Largest eigenvalue reached; an equality here is excluded.
        if 1 in owners:
            count += 1
    raise ValueError("symmetric adjacency matrix has no real eigenvalue")


def check_upper_bound():
    # Figure 2 of Deniskin & Benzi, vertices numbered as in the paper.
    edges = [(1, 7), (1, 8), (1, 9), (1, 10), (2, 7), (2, 8),
             (2, 9), (2, 10), (3, 7), (3, 8), (4, 8), (4, 9),
             (5, 9), (5, 10), (6, 9), (6, 10), (7, 10)]
    matrix = Matrix.zeros(10)
    for i, j in edges:
        matrix[i - 1, j - 1] = matrix[j - 1, i - 1] = 1
    gap = matrix.minor_submatrix(3, 3).charpoly(X).as_expr()
    gap -= matrix.minor_submatrix(2, 2).charpoly(X).as_expr()
    expected = X**2 * (X - 4) * (X**2 - 4*X - 2)
    if (gap - expected).expand() != 0:
        raise ArithmeticError("witness numerator differs from the claimed factorization")
    v = Matrix([10, 10, 5, 5, 5, 5, 9, 8, 9, 10])
    if min(4*v - matrix*v) <= 0:
        raise ArithmeticError("spectral radius bound failed")
    print("Ten-vertex witness verified.")


if __name__ == "__main__":
    check_upper_bound()
    histogram = Counter()
    for line in sys.stdin:
        code, u, v = line.split()
        charpoly, minors = graph_polynomials(code)
        count = roots_above_radius(charpoly, minors[int(u)] - minors[int(v)])
        histogram[count] += 1
        if count >= 2:
            print("Smaller witness:", code, u, v, count)
    print("Residual pairs by number of distinct admissible roots:", sorted(histogram.items()))
