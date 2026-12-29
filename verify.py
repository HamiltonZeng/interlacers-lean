"""Exact, finite consistency checks for interlacers.tex. Python 3.10+, SymPy 1.14.
Run with python3 verify.py. This is not a proof of the general statements.
"""
import sys
from functools import lru_cache
from itertools import combinations
from math import prod
import sympy as sp

if not __debug__:
    sys.exit("Run without -O. Checks use assert.")


def edge(i, j):
    return (i, j) if i < j else (j, i)


def matching(vertices, weights, widths):
    """First-vertex recurrence, with weights a_e (energy a_e**2)."""
    @lru_cache(None)
    def m(order):
        if not order:
            return sp.S.One
        i, tail = order[0], order[1:]
        total = widths[i] * m(tail)
        for j in tail:
            a = weights.get(edge(i, j), 0)
            if a:
                total -= a**2 * m(tuple(v for v in tail if v != j))
        return total
    return m(tuple(sorted(vertices)))


def same(left, right):
    difference = sp.expand(left - right)
    assert difference == 0, difference


def components(n, edges):
    todo = set(range(n))
    answer = []
    while todo:
        block = {todo.pop()}
        while True:
            new = {j for j in todo if any(edge(i, j) in edges for i in block)}
            if not new:
                break
            todo -= new
            block |= new
        answer.append(sorted(block))
    return answer


def fixed_slices():
    """All 75 labelled simple supports of orders 1 through 4, one signed assignment each."""
    supports = connected = differences = 0
    for n in range(1, 5):
        z = sp.symbols("z0:" + str(n))
        t = sp.Symbol("t")
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            supports += 1
            weights = {e: (-1)**k * (1 + k % 3)
                       for k, e in enumerate(pairs) if mask & (1 << k)}
            blocks = components(n, weights)
            A = sp.Matrix(n, n, lambda i, j: weights.get(edge(i, j), 0))
            M = sp.diag(*z) - A
            adj = M.adjugate()
            p = sp.expand(M.det())
            # Each independent block coefficient should be recoverable.
            columns = [sp.Poly(adj[i, j], *z) for i in range(n) for j in range(i, n)]
            monoms = sorted({m for f in columns for m in f.monoms()})
            coeff = sp.Matrix([[f.coeff_monomial(m) for f in columns] for m in monoms])
            assert coeff.rank() == sum(len(U) * (len(U)+1)//2 for U in blocks)
            if len(blocks) != 1:
                continue
            connected += 1
            B = sp.eye(n) + sp.ones(n)
            q = sp.expand((B*adj).trace())
            F = t*p - q
            for i in range(n):
                v = adj[:, i]
                same(F.diff(t)*F.diff(z[i])-F*F.diff(t,z[i]), (v.T*B*v)[0])
                differences += 1
            # Pick a full-support integer kernel vector with nonzero cofactor.
            # Do not assume a random trial works for a signed graph.
            for a in range(1, 16):
                x = sp.Matrix([a**(2**j) for j in range(n)])
                b = {z[i]:(A*x)[i]/x[i] for i in range(n)}
                J = adj.subs(b)
                if J[0, 0]:
                    k = J[0, 0]/x[0]**2
                    assert J == k*x*x.T
                    assert q.subs(b)/k == (x.T*B*x)[0]
                    assert sum(p.diff(zi).subs(b) for zi in z) == k*x.dot(x)
                    break
            else:
                raise AssertionError("No sample in finite test list")
    print(f"Adjugate span: {supports} supports. Kernel identities: {connected} connected supports.")
    print(f"Rayleigh identities: {differences} symbolic checks.")


def graph_case(n, edges, neighbors):
    """Independent matching recurrence versus adjugate expansion, all deletion sets."""
    z = sp.symbols("z0:" + str(n))
    t = sp.Symbol("t")
    w = z + (t,)
    vertices = set(range(n+1))
    weights = {edge(i,j): 1+(i+2*j)%3 for i,j in edges}
    A = sp.Matrix(n, n, lambda i, j: weights.get(edge(i,j),0))
    for i in neighbors:
        weights[(i,n)] = 1+i%2
    M = sp.diag(*z) - A
    B = sp.zeros(n)
    for i in neighbors:
        B[i, i] = weights[i,n]**2
    corrections = []
    cycles = []
    for i,j in combinations(neighbors, 2):
        stack = [(i, [i])]
        while stack:
            v, path = stack.pop()
            if v == j:
                break
            for u in range(n):
                if A[v,u] and u not in path:
                    stack.append((u, path+[u]))
        else:
            continue
        c = sp.Symbol(f"c{i}{j}")
        B[i,j] = B[j,i] = c * weights[i,n] * weights[j,n]
        C = set(path) | {n}
        cycles.append(C)
        a_C = weights[i,n]*weights[j,n]*prod(A[u,v] for u,v in zip(path,path[1:]))
        corrections.append(-2*c*a_C*matching(vertices-C, weights, w))
    F = sp.expand(t*M.det(method="berkowitz")-(B*M.adjugate(method="berkowitz")).trace())
    same(F, matching(vertices, weights, w)+sum(corrections))
    count = 0
    # F is multiaffine, so derivatives equal unit forward differences.
    assert all(sp.degree(F, wi) <= 1 for wi in w)
    for size in range(n+2):
        for S in combinations(vertices, size):
            if all(C.intersection(S) for C in cycles):
                same(F.diff(*(w[i] for i in S)) if S else F,
                     matching(vertices-set(S), weights, w))
                count += 1
    return count


def cycle_bounds():
    """Check the expansions in the inertia proof with symbolic energies E_e."""
    u, v, b, c = sp.symbols("u v b c")
    for n in range(3, 15):
        V = set(range(n))
        E = sp.symbols("E0:" + str(n))
        weights = {edge(i, (i+1)%n):sp.sqrt(E[i]) for i in V}
        zero = [0]*n
        k = n//2
        if n%2:
            P1 = prod(E[1:n-1:2])
            P2 = prod(E[2:n-1:2])*E[-1]
            for sign in (-1, 1):
                w = [sign*u,sign*v]+zero[2:]
                same(matching(V, weights, w), (-1)**k*sign*(u*P1+v*P2))
        else:
            P, Q = prod(E[::2]), prod(E[1::2])
            P12, P23 = prod(E[2::2]), prod(E[3::2])
            same(matching(V, weights, zero), (-1)**k*(P+Q))
            w = [u,v+b,c]+zero[3:]
            same(matching(V, weights, w),
                 (-1)**k*(P+Q-(v+b)*(u*P12+c*P23)))
    print("Cycle expansions: 24 symbolic checks, lengths 3 through 14.")


def reconstruction():
    """Linear proof on an abstract corner table; no assumed cycle expansion.
    Then build the multiaffine interpolant independently from the matching recurrence.
    """
    totals = tables = 0
    for k in range(2, 9):
        V = set(range(k))
        full = (1 << k)-1
        # At a corner let the one-bits denote branches set to the upper endpoint.
        # Leave all values on codimension-two faces formal and independent.
        columns = {}
        for r in range(k-2, k+1):
            for S in combinations(V, r):
                mask = sum(1 << i for i in S)
                if r == k-2:
                    columns[mask] = sp.Symbol("H%d" % mask)
                else:
                    # Solve the vanishing order-(k-1) and order-k differences at zero.
                    columns[mask] = -sum((-1)**(r-m.bit_count())*h
                                        for m,h in columns.items() if m & mask == m)
        same(columns[full], sum(h for m,h in columns.items() if m.bit_count()==k-2))
        tables += 1
        # Compare a second calculation, including nonzero terminal widths.
        a = [i%3+1 for i in range(k)]
        b = [i%4+2 for i in range(k)]
        widths = [i+2 for i in range(k)]
        weights = {(i, k):a[i] for i in V}
        weights.update({(i,k+1):b[i] for i in V})
        coeff = {}
        for i,j in combinations(V,2):
            s = full-(1<<i)-(1<<j)
            mass = prod(widths[l] for l in V-{i,j})
            L = (a[i]*b[j])**2 + (a[j]*b[i])**2
            d = a[i]*a[j]*b[i]*b[j]
            coeff[i,j] = (L-columns[s]/mass)/(2*d)
        for mask in range(1 << k):
            x = [widths[l] if mask & (1<<l) else 0 for l in range(k)]
            u,v = 3,-2
            reconstructed = u*v*prod(x) + columns.get(mask,0)
            reconstructed -= sum((v*a[i]**2 + u*b[i]**2)*prod(x[j] for j in V-{i}) for i in V)
            candidate = matching(range(k+2), weights, x+[u,v])
            candidate -= 2*sum(c*a[i]*a[j]*b[i]*b[j]*prod(x[l] for l in V-{i,j})
                               for (i,j),c in coeff.items())
            same(candidate, reconstructed)
            totals += 1
    print(f"Two-terminal reconstruction: {tables} formal tables (k=2..8), {totals} corner identities.")


def test_screen():
    from screen import negative_witness
    from itertools import product
    count = 0
    for a,b,c in product(range(-3,4), repeat=3):
        S = sp.Matrix([[2,a,b],[a,2,c],[b,c,2]])
        w = negative_witness(S)
        # Independent criterion by all principal minors of this order-three family.
        assert (w is None) == (max(abs(a),abs(b),abs(c)) <= 2 and S.det() >= 0)
        assert w is None or (w.T*S*w)[0] < 0
        count += 1
    print(f"PSD tool: {count} exact comparisons to principal minors and witness checks.")


def counterexample():
    s = sp.Symbol("s")
    E = {(i,j):1 for i in (0,1) for j in (2,3,4)}
    c = -sp.Rational(3,4)
    C = (1-c)*sp.eye(3)+c*sp.ones(3)
    assert C.eigenvals() == {sp.Rational(7,4):2, -sp.Rational(1,2):1}
    assert abs(c)<1
    f = sp.expand(matching(range(5),E,[s]*5)-6*c*s)
    same(f, s*((s**2-3)**2+sp.Rational(3,2)))
    assert sp.Poly(f,s).count_roots(-sp.oo,sp.oo) == 1
    print("K(2,3):", f, "has one simple real root and four nonreal roots.")


if __name__ == "__main__":
    print("Python", sys.version.split()[0], "SymPy", sp.__version__)
    fixed_slices()
    cases = [(4, [(0,1),(0,2),(0,3)], [1,2,3]),            # K(2,3)
             (5, [(0,1),(1,2),(1,3),(3,4)], [0,1,2,4]),   # chords
             (5, [(0,1),(1,2),(3,4)], [0,2,3,4])]         # disconnected forest
    checks = sum(graph_case(*case) for case in cases)
    print(f"Cycle expansions with formal correlations: {len(cases)} graphs, {checks} deletion identities.")
    cycle_bounds()
    counterexample()
    reconstruction()
    test_screen()
    print("All finite checks passed.")
