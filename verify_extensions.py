"""Independent exact checks for Section 5. Python 3.10+ with SymPy."""

from itertools import combinations, combinations_with_replacement, product
from fractions import Fraction as F
from sympy import Matrix, Rational


def paths_graph(lengths):
    # Vertices 0 and 1 are poles, with 1 the omitted vertex.
    edges, paths = [], []
    k = 2
    for ell in lengths:
        middle = list(range(k, k + ell - 1))
        k += ell - 1
        walk = [0] + middle + [1]
        edges.extend(zip(walk, walk[1:]))
        paths.append(middle)
    return list(range(k)), edges, paths


def components(vertices, edges):
    sets = [{v} for v in vertices]
    for a,b in edges:
        c = next(s for s in sets if a in s)
        d = next(s for s in sets if b in s)
        if c is not d:
            sets.remove(d)
            c.update(d)
    return sets


def connected(shore, edges):
    return len(components(shore, [(a,b) for a,b in edges if a in shore and b in shore])) == 1


def bonds(V, E):
    """Enumerate connected shores directly, without using the path classification."""
    rest = set(V) - {1}
    for j in range(1, len(V)):
        for S in combinations(sorted(rest), j):
            S = set(S)
            if connected(S,E) and connected(set(V)-S,E):
                yield S


def check_gram(ell):
    V,E,paths = paths_graph(ell)
    indices = [i for i in V if i != 1]
    pos = {v:i for i,v in enumerate(indices)}
    # Independent linear constraints on the unknown inner products.
    pairs = list(combinations(indices,2))
    G = Matrix.eye(len(indices))
    adj_pairs = {tuple(sorted((a,b))) for a,b in E if 1 not in {a,b}}
    for a,b in adj_pairs:
        G[pos[a],pos[b]]=G[pos[b],pos[a]]=Rational(-1,2)
    shores = list(bonds(V,E))
    assert all({v} in shores for v in indices)
    for S in shores:
        assert sum(G[pos[a],pos[b]] for a,b in product(S,repeat=2)) == 1
    if pairs:
        H = Matrix([[int(a in S and b in S) for a,b in pairs] for S in shores])
        assert H.to_DM().rank() == len(pairs)
    # Independent elimination in the vertex basis, internal vertices first.
    C = G[1:,1:]
    for d in range(1,C.rows+1):
        assert C[:d,:d].det(method="domain-ge") > 0
    schur = G.det(method="domain-ge") / C.det(method="domain-ge")
    expected = (2-len(ell)+sum(F(1,k) for k in ell))/2
    assert F(schur) == expected
    assert G.rank() == len(indices) - int(expected==0)
    return len(shores),expected,G.rank()


def sz_example():
    V,E,_ = paths_graph((2,2,2,2))
    special = [{0}, {0,2,3}, {0,4,5}]
    new = len(E)
    bases = set()
    for j in (4,5):
        for T in combinations(range(new),j):
            blocks = components(V, [E[k] for k in T])
            if len(blocks) != len(V)-j:
                continue
            if j == 5:
                bases.add(frozenset(T))
            elif next(S for S in blocks if 0 in S) not in special or any(1 in S and 0 in S for S in blocks):
                bases.add(frozenset((*T,new)))
    old = sum(new not in b for b in bases)
    assert old == 32
    for X,Y in product(bases, repeat=2):
        for i in X-Y:
            assert any((X-{i})|{j} in bases for j in Y-X)
    cuts = list(bonds(V,E))
    assert all(S in cuts for S in special)
    R = Matrix([[int(k in S) for k in V if k!=1] for S in special])
    missing = Matrix.ones(1,len(V)-1)
    assert R[1,:]+R[2,:]-R[0,:] == missing
    assert set(V)-{1} in cuts and set(V)-{1} not in special
    print(f"K2,4 designated bonds: {len(bases)} bases, {old} old, "
          f"{len(bases)**2} ordered basis pairs passed exchange. Fourth zero forced.")


if __name__ == "__main__":
    sz_example()
    tests={(2,3,5),(2,3,6),(2,3,7),(2,4,4),(3,3,3),(2,)*5}
    for n in range(2,6):
        tests.update(t for t in combinations_with_replacement(range(1,6),n) if sum(t)-n<=8)
    signs=[0,0,0]
    for t in sorted(tests):
        count,S,rk=check_gram(t)
        signs[0 if S<0 else (1 if S==0 else 2)] += 1
        if t in ((2,3,5),(2,3,6),(2,3,7),(2,)*3,(2,)*4,(2,)*5):
            print(f"{t}  bonds={count}, Schur={S}, rank={rk}, HPP={S>=0}")
    print(f"{len(tests)} tuples: negative={signs[0]}, zero={signs[1]}, positive={signs[2]}.")
    print("All cut constraints, uniqueness, inertia and rank checks passed.")
