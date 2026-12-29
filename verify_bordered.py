"""Exact checks for the supplement. Requires Python 3.10+ and SymPy 1.14."""
from collections import Counter
from itertools import combinations
import sympy as S
from verify import matching


def fourier(k):
    # Work modulo Phi_(2k) with x = exp(pi i / k). No numerical trigonometry.
    x = S.Symbol('x')
    modulus = S.cyclotomic_poly(2*k,x,polys=True)
    # Conjugate frequencies give the same real Gram matrix. Count orbit sizes.
    counts = Counter(min(e,(-e)%(2*k)) for e in
                     (2*l+int(k%2==0) for l in range(k)))
    assert len(counts)==(k+1)//2
    for d in range(k):
        f = sum(w*(x**(e*d%(2*k))+x**((-e*d)%(2*k))) for e,w in counts.items())
        assert S.Poly(f-2*k*int(d==0),x).rem(modulus).is_zero


def k23():
    z = S.symbols("z0:5")
    weights = {(i,j):1 for i in (0,1) for j in (2,3,4)}
    goal = S.expand(matching(range(5),weights,z))
    def det(row):
        M = S.diag(*z)
        for i,j in weights:
            M[i,j] = -row[j-2] if i==0 else -1
            M[j,i] = S.conjugate(M[i,j])
        return M.det(method="berkowitz")
    rows=[(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1)]
    assert S.expand(sum(map(det,rows))/4-goal)==0
    w=(-1+S.I*S.sqrt(3))/2
    assert S.expand((det(rows[0])+2*det([1,w,S.conjugate(w)]))/3-goal)==0
    # Each entry in the sign distribution is forced to be 1/4.
    T=S.Matrix([[1,*(v[i]*v[j] for i,j in combinations(range(3),2))] for v in rows])
    assert T.T.inv()*S.Matrix([1,0,0,0])==S.ones(4,1)/4


def blocks():
    # A signed cycle and a separate edge. Block ranks are 3 and 2.
    A=S.diag(S.Matrix([[2,1,3],[1,0,-1],[3,-1,4]]),S.Matrix([[0,2],[2,0]]))
    V=S.Matrix([[1,1,1,0],[0,1,2,0],[0,0,1,0],[2,0,0,0],[1,1,1,0]])
    B=S.diag((V*V.T)[:3,:3], (V*V.T)[3:,3:])
    assert (B[:3,:3].rank(),B[3:,3:].rank())==(3,2)
    t,*z=S.symbols("t z0:5")
    M=S.diag(*z)-A
    target=t*M.det(method="berkowitz")-(B*M.adjugate(method="berkowitz")).trace()
    def term(w):
        H=S.Matrix([[t]]).row_join(-w.H).col_join((-w).row_join(M))
        return H.det(method="berkowitz")
    real=sum(term(S.sqrt(3)*V[:,i]) for i in range(3))/3
    comp=sum(term(S.sqrt(2)*(V[:,i]+S.I*V[:,i+1])) for i in (0,2))/2
    assert S.expand(real-target)==0 and S.expand(comp-target)==0


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Do not use -O")
    for k in range(2,33):
        fourier(k)
    print("Exact Fourier Gram averages verified for 2 <= k <= 32.")
    k23()
    print("K(2,3): 2 phase terms, 4 sign terms and unique sign-type masses checked.")
    blocks()
    print("Disconnected signed example with ranks (3,2): 3 real and 2 complex terms checked.")
