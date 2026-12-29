module

public import SAC.Delta
import all SAC.Delta
import Mathlib.Tactic.Ring

public section

namespace SAC

open Matrix Polynomial

private lemma rayleighF_poly_eq (p q : Polynomial ℝ) (t : ℝ) :
    let f : Polynomial (Polynomial ℝ) := Polynomial.X * Polynomial.C p - Polynomial.C q
    let u : Polynomial ℝ := f.eval (Polynomial.C t)
    let v : Polynomial ℝ := f.derivative.eval (Polynomial.C t)
    v.eval 0 * u.derivative.eval 0 - u.eval 0 * v.derivative.eval 0 =
      q.eval 0 * p.derivative.eval 0 - p.eval 0 * q.derivative.eval 0 := by
  dsimp only
  simp [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C]
  ring

@[expose] noncomputable def rayleighF {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (t : ℝ) (z : Fin n → ℝ) : ℝ :=
  let N := (dMat A z).map Polynomial.C + Matrix.single i i (Polynomial.X : Polynomial ℝ)
  let p := N.det
  let q := (B.map Polynomial.C * N.adjugate).trace
  let f : Polynomial (Polynomial ℝ) := Polynomial.X * Polynomial.C p - Polynomial.C q
  let u : Polynomial ℝ := f.eval (Polynomial.C t)
  let v : Polynomial ℝ := f.derivative.eval (Polynomial.C t)
  v.eval 0 * u.derivative.eval 0 - u.eval 0 * v.derivative.eval 0

theorem rayleighF_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (t : ℝ) (z : Fin n → ℝ) :
    rayleighF A B i t z = rayDelta A B i z := by
  unfold rayleighF rayDelta
  exact rayleighF_poly_eq _ _ t

end SAC

#print axioms SAC.rayleighF_eq
