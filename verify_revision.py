"""Exact independent checks for the free-extension and determinant-size theorems.

Run with Python 3.10+, NetworkX 3.6 and SymPy 1.14. No internet access is used.
"""
import sys
from collections import Counter
from itertools import combinations
from math import comb

import networkx as nx
import sympy as sp

if not __debug__:
    sys.exit("Run without -O, since the checks use assertions.")


def bipartitions(graph):
    """Connected shores avoiding the highest numbered vertex, one per bond."""
    vertices = set(graph)
    for k in range(1, len(vertices)):
        for shore in combinations(sorted(vertices)[:-1], k):
            if nx.is_connected(graph.subgraph(shore)) and nx.is_connected(
                graph.subgraph(vertices.difference(shore))
            ):
                yield shore


def forced_vertex_form(graph):
    """Twice the conjectured Gram matrix, computed from vertex deletions."""
    n = len(graph)
    gram = 2 * sp.eye(n)
    for u, v in combinations(range(n), 2):
        components = nx.number_connected_components(graph.subgraph(set(graph) - {u, v}))
        entry = components - 2
        if components == 1 and not graph.has_edge(u, v):
            entry = 0
        gram[u, v] = gram[v, u] = entry
    return gram


def has_k4_minor(graph):
    """Search connected branch sets by edge contractions, without using degrees."""
    if len(graph) < 4 or graph.number_of_edges() < len(graph) + 2:
        return False
    if len(graph) == 4:
        return graph.number_of_edges() == 6
    # Every unused vertex can be absorbed into a branch set by connectivity.
    for u, v in graph.edges():
        if has_k4_minor(nx.contracted_nodes(graph, u, v, self_loops=False)):
            return True
    return False


def inertia(matrix):
    """For a real symmetric matrix, Descartes' rule is exact on its characteristic polynomial."""
    coeffs = [v for v in matrix.charpoly().all_coeffs() if v]
    positive = sum(1 for x, y in zip(coeffs, coeffs[1:]) if x * y < 0)
    rank = matrix.rank()
    return positive, rank - positive, matrix.rows - rank


def solve_bonds(graph):
    """Solve for all entries independently, keeping the zero-sum equations."""
    n = len(graph)
    pairs = list(combinations(range(n), 2))
    pairs += [(i, i) for i in range(n)]
    rows = []
    for vertex in graph:
        rows.append([int(vertex in pair) for pair in pairs] + [0])
    for shore in bipartitions(graph):
        rows.append([(1 + int(i != j)) * int(i in shore and j in shore)
                     for i, j in pairs] + [2])
    reduced, pivots = sp.Matrix(rows).to_DM().rref()
    assert tuple(pivots[:len(pairs)]) == tuple(range(len(pairs)))
    if len(pivots) > len(pairs):
        return None
    solution = sp.zeros(n)
    rhs = reduced.to_Matrix()[:, -1]
    for (i, j), value in zip(pairs, rhs):
        solution[i, j] = solution[j, i] = value
    return solution


def graph_checks():
    counts = Counter()
    rows = []
    for n in range(2, 8):
        tally = Counter()
        for graph in nx.graph_atlas_g():
            if len(graph) != n or not nx.is_biconnected(graph):
                continue
            matrix = solve_bonds(graph)
            obstruction = has_k4_minor(graph)
            if obstruction:
                # A K4 minor forbids even an indefinite solution of the unit-bond equations.
                assert matrix is None
                tally["K4"] += 1
            else:
                assert matrix == forced_vertex_form(graph)
                positive, negative, null = inertia(matrix)
                assert null >= 1
                if negative:
                    tally["indefinite"] += 1
                elif null == 1:
                    tally["full"] += 1
                else:
                    tally["boundary"] += 1
            rows.append((n, graph.number_of_edges()))
        counts.update(tally)
        print(f"n={n}: {sum(tally.values())} graphs, {dict(tally)}")
    print(f"Graph atlas: {len(rows)} graphs, {dict(counts)}")
    for lengths in [(2, 3, 5), (2, 3, 6), (2, 3, 7), (2,) * 5, (1, 1), (1, 1, 2)]:
        graph = nx.Graph()
        start = 2
        for length in lengths:
            nx.add_path(graph, [0, *range(start, start + length - 1), 1])
            start += length - 1
        gram = solve_bonds(graph)
        assert gram == forced_vertex_form(graph)
        sign = 2 - len(lengths) + sum(sp.Rational(1, k) for k in lengths)
        assert inertia(gram)[1:] == (int(bool(sign < 0)), 1 + int(sign == 0))
    print("Six additional path lists, including parallel edges, passed.")


def symmetric_basis(dimension):
    for i in range(dimension):
        for j in range(i, dimension):
            mat = sp.zeros(dimension)
            mat[i, j] = mat[j, i] = 1
            yield mat


def simplex_grid(variables, total):
    if variables == 1:
        yield (total,)
        return
    for value in range(total + 1):
        for suffix in simplex_grid(variables - 1, total - value):
            yield (value, *suffix)


def determinant(entries):
    """Bareiss elimination with exact integer divisions."""
    a = [row[:] for row in entries]
    previous = sign = 1
    for k in range(len(a) - 1):
        if not a[k][k]:
            pivot = next((i for i in range(k + 1, len(a)) if a[i][k]), None)
            if pivot is None:
                return 0
            a[k], a[pivot] = a[pivot], a[k]
            sign *= -1
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                numerator = a[i][j] * a[k][k] - a[i][k] * a[k][j]
                a[i][j], remainder = divmod(numerator, previous)
                assert remainder == 0
        previous = a[k][k]
    return sign * a[-1][-1]


def verify_on_grid(variables, compressed, border, p, h, r):
    # p*(det(C+bb')-det(C))-h*det(C) is homogeneous of degree d+r-1.
    # The simplex lattice is unisolvent by the falling-factorial basis.
    # Since p is irreducible and h has smaller degree, p divides det(C).
    d = compressed.rows
    coefficients = [tuple(map(int, compressed.diff(z))) for z in variables]
    bb = tuple(map(int, border * border.T))
    evaluate = sp.lambdify(variables, [p, h], "math")
    degree = d + r - 1
    count = 0
    for point in simplex_grid(len(variables), degree):
        matrix = [sum(t * c for t, c in zip(point, entry)) for entry in zip(*coefficients)]
        plus = [a + b for a, b in zip(matrix, bb)]
        a0 = determinant([matrix[j:j+d] for j in range(0, d*d, d)])
        a1 = determinant([plus[j:j+d] for j in range(0, d*d, d)])
        p0, h0 = evaluate(*point)
        assert p0 * (a1 - a0) == h0 * a0
        count += 1
    assert count == comb(degree + len(variables) - 1, len(variables) - 1)
    assert compressed.subs(dict.fromkeys(variables, 1)).det() > 0
    print(f"  Homogeneous polynomial identity verified on {count} simplex nodes.")


def verify_partial_inversion(columns, factor, variables, x, compressed, border):
    """Check both Schur identities and the polarized slopes across distinct slices."""
    r, n = columns.shape
    c = columns[:, r:]
    b = factor * factor.T
    lifted_b = sp.diag(b, sp.zeros(n-r))
    data = []
    for k in (1, 2, 4):
        z = [sp.Rational(i + k + 1, i + 2) for i in range(n)]
        values = dict(zip(variables, z))
        m = x.subs(values)
        xi = [-1 / t for t in z[r:]]
        lift = sp.diag(*z[:r]).row_join(-c).col_join((-c.T).row_join(sp.diag(*xi)))
        det = lift.det()
        adj = det * lift.inv()
        scale = sp.prod(xi)
        assert det == scale * m.det()
        assert sp.trace(lifted_b * adj) == scale * sp.trace(b * m.adjugate())
        vectors = []
        for i in range(n):
            cleared = scale if i < r else scale / xi[i-r]
            v = adj[:r, i] / cleared
            assert v == m.adjugate() * columns[:, i]
            vectors.append(v)
        data.append((m.det() * compressed.subs(values).inv() * border, vectors))
    for i, var in enumerate(variables):
        slope = compressed.diff(var)
        for a, v in data:
            for a2, v2 in data:
                assert (a.T * slope * a2)[0] == (v[i].T * b * v2[i])[0]
    return len(data)**2 * n


def verify_slice(columns, factor, variables, x, basis, compressed, border):
    """Compare compressed and repeated-block pencils on a fixed affine slice."""
    r, s = factor.shape
    assert columns[:, :r] == sp.eye(r)
    # Only the first r coordinates vary. All other summands remain in the intercept.
    points = [dict(zip(variables, [1 + ((i + 1) * j) % 7 if i < r else i + 1
                                   for i in range(len(variables))])) for j in (0, 1, 3)]
    b = factor * factor.T
    data = []
    for z in points:
        m = x.subs(z)
        p, adj = m.det(), m.adjugate()
        h = sp.trace(b * adj)
        c = compressed.subs(z)
        a = p * c.inv() * border
        full = p * sp.kronecker_product(sp.eye(s), m.inv()) * factor.vec()
        assert basis * a == full == (adj * factor).vec()
        assert (border.T * a)[0] == h
        data.append((z, p, adj, h, a, full))
    for z, p, adj, _, a, full in data:
        for _, _, adj2, h2, a2, full2 in data:
            for t in points:
                expected = p * h2 + sum((t[u] - z[u]) * (adj * b * adj2)[i, i]
                                         for i, u in enumerate(variables[:r]))
                assert (a.T * compressed.subs(t) * a2)[0] == expected
                repeated = sp.kronecker_product(sp.eye(s), x.subs(t))
                assert (full.T * repeated * full2)[0] == expected
    return len(data) ** 3


def verify_compression(columns, factor):
    """Use a rational basis of W, allowing a nonidentity metric."""
    r, s = factor.shape
    variables = sp.symbols(f"z0:{columns.cols}")
    w = sp.Symbol("w")
    x = columns * sp.diag(*variables) * columns.T
    p = x.det()
    h = sp.trace(factor.T * x.adjugate() * factor)
    image = sp.Matrix.hstack(*[(mat * factor).vec() for mat in symmetric_basis(r)])
    basis = sp.Matrix.hstack(*image.columnspace())
    d = r * s - comb(s, 2)
    assert basis.cols == d
    compressed = basis.T * sp.kronecker_product(sp.eye(s), x) * basis
    border = basis.T * factor.vec()
    triples = verify_slice(columns, factor, variables, x, basis, compressed, border)
    pairs = verify_partial_inversion(columns, factor, variables, x, compressed, border)
    if d >= 9:
        verify_on_grid(variables, compressed, border, p, h, r)
    else:
        det_base = compressed.det(method="domain-ge")
        multiplier = sp.cancel(det_base / p)
        assert sp.denom(multiplier).is_number
        assert sp.Poly(multiplier, *variables).total_degree() == d - r
        det_extension = (compressed + w * border * border.T).det(method="domain-ge")
        assert sp.expand(det_extension - multiplier * (p + w * h)) == 0
    # Independently compute the span of adj(X)V from its polynomial coefficients.
    polynomials = [sp.Poly(t, *variables) for t in (x.adjugate() * factor).vec()]
    monomials = sorted(set().union(*(poly.monoms() for poly in polynomials)))
    coeffs = sp.Matrix([[poly.coeff_monomial(m) for m in monomials] for poly in polynomials])
    assert coeffs.rank() == d
    for i, z in enumerate(variables):
        v = x.adjugate() * columns[:, i]
        mixed = h * sp.diff(p, z) - p * sp.diff(h, z)
        assert sp.expand(mixed - (v.T * factor * factor.T * v)[0]) == 0
        assert compressed.diff(z).rank() == s
    coefficients = [compressed.diff(z) for z in variables]
    for mask in range(1 << columns.cols):
        indices = [i for i in range(columns.cols) if mask & (1 << i)]
        selected = columns.extract(range(r), indices)
        t = selected.rank()
        j = t + s - selected.row_join(factor).rank()
        block = sum((coefficients[i] for i in indices), sp.zeros(d))
        assert block.rank() == t * s - comb(j, 2)
    print(f"r={r}, s={s}, variables={len(variables)}, dimension={d}, "
          f"multiplier degree={d-r}, subsets={1 << columns.cols}, slice triples={triples}, "
          f"polarized slope checks={pairs}")


def size_checks():
    for r in range(1, 5):
        u = sp.eye(r).row_join(sp.ones(r, 1))
        for s in range(1, r + 1):
            # Dense factors including proper intermediate ranks.
            factor = sp.Matrix(r, s, lambda i, j: (i+1) ** j)
            verify_compression(u, factor)
    u = sp.Matrix([[1, 0, 0, 1, 0, 1, 0],
                   [0, 1, 0, -1, 1, 0, 0],
                   [0, 0, 1, 0, -1, 0, 0]])
    # Signed edges, a repeated column and a loop.
    verify_compression(u[:, :6], sp.Matrix([[1, 0], [0, 1], [1, -1]]))
    assert (u * sp.diag(*sp.symbols("y0:7")) * u.T).diff(sp.Symbol("y6")) == sp.zeros(3)


if __name__ == "__main__":
    print(f"Python {sys.version.split()[0]}, NetworkX {nx.__version__}, SymPy {sp.__version__}")
    graph_checks()
    size_checks()
    print("All checks passed.")
