"""Exact test of the finite interpolant in Section 6. Python >=3.10, SymPy 1.14.
python3 screen.py                 # formal K(2,3) example, not measured cohomology
python3 screen.py example.json    # use positive rational A, B, b and pair lengths h
Pair indices in JSON start at 1. Use strings for fractions.
"""
import json
from pathlib import Path
import sys
import sympy as sp


def rational(a):
    if not isinstance(a, (str, int)) or isinstance(a, bool):
        raise ValueError("Enter exact integers or rational strings, e.g. \"7/2\".")
    r = sp.Rational(a)
    if not r.is_finite:
        raise ValueError("Finite values required.")
    return r


def scaled_matrix(data):
    """Returns D C D, D_ii=sqrt(A_i B_i); this avoids square roots in the PSD test."""
    A, B, b = ([rational(x) for x in data[k]] for k in ("A", "B", "b"))
    n = len(b)
    if n < 2 or len(A) != n or len(B) != n or min(A+B+b) <= 0:
        raise ValueError("A, B and b must have the same length >=2 and positive entries.")
    H = data["h"]
    expected = {f"{i+1},{j+1}" for i in range(n) for j in range(i+1,n)}
    if set(H) != expected:
        raise ValueError("Supply precisely these pair keys in h: " + ", ".join(sorted(expected)))
    S = sp.zeros(n)
    for i in range(n):
        S[i,i] = A[i]*B[i]
        for j in range(i+1,n):
            h = rational(H[f"{i+1},{j+1}"])
            mass = sp.prod([b[l] for l in range(n) if l not in (i,j)])
            S[i,j] = S[j,i] = (A[i]*B[j]+A[j]*B[i]-h/mass)/2
    return S, A, B, b


def negative_witness(S):
    """Exact symmetric elimination. Return v with v.T*S*v<0, or None if PSD."""
    U = sp.eye(S.rows)
    while U.cols:
        T = U.T*S*U
        for i in range(T.rows):
            if T[i,i] < 0:
                return U[:,i]
        pivots = [i for i in range(T.rows) if T[i,i] > 0]
        if not pivots:
            for i in range(T.rows):
                for j in range(i+1, T.rows):
                    if T[i,j]:
                        return U[:,i]-sp.sign(T[i,j])*U[:,j]
            return None
        i = pivots[0]
        if U.cols == 1:
            return None
        U = sp.Matrix.hstack(*(U[:,j] - (T[i,j]/T[i,i])*U[:,i]
                               for j in range(U.cols) if j != i))
    return None


def report(data):
    S,A,B,b = scaled_matrix(data)
    print("D C D =")
    print(S)
    w = negative_witness(S)
    if w is None:
        print("Stable interpolant. Rank =", S.rank())
    else:
        w *= sp.ilcm(*(sp.denom(a) for a in w))
        w /= sp.igcd(*(int(a) for a in w))
        value = (w.T*S*w)[0]
        assert value < 0
        print("Unstable interpolant. Witness w =", list(w), "with w^T (D C D) w =", value)
    if S.rows == 3:
        # Fix entries 12 and 13. Eliminate index 1 in D C D, then solve for h23.
        a,c = (S[i,i]-S[0,i]**2/S[0,0] for i in (1,2))
        if min(a,c)<0:
            print("No feasible h23 for the fixed h12, h13.")
            return
        centre = b[0]*(A[1]*B[2]+A[2]*B[1]-2*S[0,1]*S[0,2]/S[0,0])
        radius = 2*b[0]*sp.sqrt(a*c)
        print(f"Allowed h23 for the fixed h12, h13: [{centre-radius}, {centre+radius}]")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        sys.exit("Usage: python3 screen.py [input.json]")
    file = Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).with_name("example.json")
    try:
        report(json.loads(file.read_text(encoding="utf-8")))
    except (ValueError, TypeError, KeyError, OSError, ZeroDivisionError) as e:
        sys.exit(f"Input error: {e}")
