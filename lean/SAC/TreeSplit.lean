module

public import SAC.ChartData
public import SAC.Pencil

public section

namespace SAC

open Matrix MvPolynomial

private lemma eval_eval₂_update {n : ℕ} (x : Fin n → ℝ) (j : Fin n) (p : MvPolynomial (Fin n) ℝ)
    (t : ℝ) :
    (MvPolynomial.eval₂ Polynomial.C
      (Function.update (fun k => Polynomial.C (x k)) j Polynomial.X) p).eval t =
      MvPolynomial.eval (Function.update x j t) p := by
  set u : Fin n → Polynomial ℝ :=
    Function.update (fun k => Polynomial.C (x k)) j Polynomial.X
  have hu : ∀ k : Fin n, (u k).eval t = Function.update x j t k := by
    intro k
    by_cases hkj : k = j
    · subst hkj
      simp [u]
    · simp [u, hkj]
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p k hp =>
    simp [map_mul, hp, hu]

theorem tree_split_of_identity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (x : Fin n → ℝ)
    (hx : eval x (coordT n * treeW A i) ≠ 0)
    (hpencil : ∃ H D : Matrix (Fin n) (Fin n) ℝ, H.IsHermitian ∧ D.PosSemidef ∧
      ∀ t : ℝ, t^2 * eval (Function.update x j t) (treeW A i) =
        eval (Function.update x j t) (coordT n) * (Function.update x j t i) *
          (H + t • D).det) :
    ∃ q r : Polynomial ℝ, q ≠ 0 ∧ r ≠ 0 ∧ q.Splits ∧ r.Splits ∧
      ∀ t : ℝ, q.eval t = eval (Function.update x j t) (coordT n) ∧
        r.eval t = eval (Function.update x j t) (treeW A i) := by
  let u : Fin n → Polynomial ℝ :=
    Function.update (fun k => Polynomial.C (x k)) j Polynomial.X
  have hu_eval : ∀ (t : ℝ) (k : Fin n), (u k).eval t = Function.update x j t k := by
    intro t k
    by_cases hkj : k = j
    · subst hkj
      simp [u]
    · simp [u, hkj]
  have hu_splits : ∀ k : Fin n, (u k).Splits := by
    intro k
    by_cases hkj : k = j
    · subst hkj
      simp [u]
    · simp [u, hkj]
  let q : Polynomial ℝ := ∏ k : Fin n, u k
  let r : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C u (treeW A i)
  have hq_eval : ∀ t : ℝ, q.eval t = eval (Function.update x j t) (coordT n) := by
    intro t
    simp [q, eval_coordT, Polynomial.eval_prod, hu_eval]
  have hr_eval : ∀ t : ℝ, r.eval t = eval (Function.update x j t) (treeW A i) :=
    fun t => eval_eval₂_update x j (treeW A i) t
  have hqxj : q.eval (x j) ≠ 0 := by
    rw [hq_eval, Function.update_eq_self]
    intro h0
    apply hx
    simp [map_mul, h0]
  have hrxj : r.eval (x j) ≠ 0 := by
    rw [hr_eval, Function.update_eq_self]
    intro h0
    apply hx
    simp [map_mul, h0]
  have hq_ne : q ≠ 0 := by
    intro h0
    apply hqxj
    simp [h0]
  have hr_ne : r ≠ 0 := by
    intro h0
    apply hrxj
    simp [h0]
  have hq_splits : q.Splits := Polynomial.Splits.prod fun k _ => hu_splits k
  rcases hpencil with ⟨H, D, hH, hD, hid⟩
  let M : Matrix (Fin n) (Fin n) (Polynomial ℝ) :=
    Matrix.of fun k l => Polynomial.C (H k l) + Polynomial.X * Polynomial.C (D k l)
  let d : Polynomial ℝ := M.det
  have hd_eval : ∀ t : ℝ, d.eval t = (H + t • D).det := by
    intro t
    change (Polynomial.evalRingHom t) M.det = (H + t • D).det
    rw [RingHom.map_det]
    congr 1
    ext k l
    simp [M]
    exact mul_comm _ _
  have hpoly : Polynomial.X ^ 2 * r = q * u i * d := by
    apply Polynomial.funext
    intro t
    simp [hq_eval, hr_eval, hu_eval, hd_eval, hid t]
  have hlhs_ne : Polynomial.X ^ 2 * r ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero) hr_ne
  have hrhs_ne : q * u i * d ≠ 0 := hpoly ▸ hlhs_ne
  have hd_ne : d ≠ 0 := right_ne_zero_of_mul hrhs_ne
  have hd_splits : d.Splits := SAC.pencil_splits_real H D hH hD d hd_ne hd_eval
  have hrhs_splits : (q * u i * d).Splits :=
    (hq_splits.mul (hu_splits i)).mul hd_splits
  have hr_splits : r.Splits :=
    hrhs_splits.of_dvd hrhs_ne ⟨Polynomial.X ^ 2, by rw [← hpoly, mul_comm]⟩
  exact ⟨q, r, hq_ne, hr_ne, hq_splits, hr_splits, fun t => ⟨hq_eval t, hr_eval t⟩⟩

#print axioms tree_split_of_identity

end SAC
