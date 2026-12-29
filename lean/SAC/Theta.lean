module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

public section

namespace SAC

/-- The 2×2 real quadratic form `A y² + 2 B y z + C z²`. -/
def Q2 (A B C y z : ℝ) : ℝ :=
  A * y ^ 2 + 2 * B * y * z + C * z ^ 2

/-- The 3×3 real quadratic form with unit diagonal and off-diagonals
`a = c₁₂`, `b = c₁₃`, `c = c₂₃`. -/
def Q (a b c x y z : ℝ) : ℝ :=
  x ^ 2 + y ^ 2 + z ^ 2 + 2 * a * x * y + 2 * b * x * z + 2 * c * y * z

/-- Completing the square in `x` splits `Q` into a square plus a 2×2 Schur-complement form. -/
lemma Q_eq_sq_add_Q2 (a b c x y z : ℝ) :
    Q a b c x y z =
      (x + a * y + b * z) ^ 2 + Q2 (1 - a ^ 2) (c - a * b) (1 - b ^ 2) y z := by
  unfold Q Q2
  ring

/-- Division-free completing-the-square identity for `Q2`. -/
lemma mul_Q2_eq (A B C y z : ℝ) :
    A * Q2 A B C y z = (A * y + B * z) ^ 2 + (A * C - B ^ 2) * z ^ 2 := by
  unfold Q2
  ring

/-- Characterization of positive semidefiniteness for the 2×2 real quadratic form `Q2`,
including all degenerate cases (`A = 0` or `C = 0`). -/
theorem Q2_nonneg_iff (A B C : ℝ) :
    (∀ y z : ℝ, 0 ≤ Q2 A B C y z) ↔ 0 ≤ A ∧ 0 ≤ C ∧ B ^ 2 ≤ A * C := by
  constructor
  · intro h
    have hA : 0 ≤ A := by
      have h10 : 0 ≤ Q2 A B C 1 0 := h 1 0
      have h10_eq : Q2 A B C 1 0 = A := by
        unfold Q2
        ring
      rw [h10_eq] at h10
      exact h10
    have hC : 0 ≤ C := by
      have h01 : 0 ≤ Q2 A B C 0 1 := h 0 1
      have h01_eq : Q2 A B C 0 1 = C := by
        unfold Q2
        ring
      rw [h01_eq] at h01
      exact h01
    have hdisc : B ^ 2 ≤ A * C := by
      by_cases hA0 : A = 0
      · subst hA0
        have htest : 0 ≤ Q2 0 B C (-(C + 1)) (2 * B) := h (-(C + 1)) (2 * B)
        have htest_eq : Q2 0 B C (-(C + 1)) (2 * B) = -4 * B ^ 2 := by
          unfold Q2
          ring
        rw [htest_eq] at htest
        have hzero : (0 : ℝ) * C = 0 := by ring
        linarith
      · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
        have htest : 0 ≤ Q2 A B C (-B) A := h (-B) A
        have htest_eq : Q2 A B C (-B) A = A * (A * C - B ^ 2) := by
          unfold Q2
          ring
        rw [htest_eq] at htest
        apply le_of_not_gt
        intro hlt
        have hneg : A * C - B ^ 2 < 0 := by linarith
        have hmul_neg : A * (A * C - B ^ 2) < 0 := mul_neg_of_pos_of_neg hApos hneg
        linarith
    exact ⟨hA, hC, hdisc⟩
  · rintro ⟨hA, hC, hdisc⟩ y z
    by_cases hA0 : A = 0
    · subst hA0
      have hB2_le : B ^ 2 ≤ 0 := by
        have hzero : (0 : ℝ) * C = 0 := by ring
        linarith
      have hB2_nonneg : 0 ≤ B ^ 2 := sq_nonneg B
      have hB2_zero : B ^ 2 = 0 := by linarith
      have hB0 : B = 0 := by
        have hmul : B * B = 0 := by
          have hsq : B ^ 2 = B * B := by ring
          rw [← hsq]
          exact hB2_zero
        rcases mul_eq_zero.mp hmul with h | h <;> exact h
      subst hB0
      have hQ2_eq : Q2 0 0 C y z = C * z ^ 2 := by
        unfold Q2
        ring
      rw [hQ2_eq]
      exact mul_nonneg hC (sq_nonneg z)
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hmul : 0 ≤ A * Q2 A B C y z := by
        rw [mul_Q2_eq]
        have h1 : 0 ≤ (A * y + B * z) ^ 2 := sq_nonneg (A * y + B * z)
        have h2 : 0 ≤ (A * C - B ^ 2) * z ^ 2 := mul_nonneg (by linarith) (sq_nonneg z)
        linarith
      apply le_of_not_gt
      intro hlt
      have hmul_neg : A * Q2 A B C y z < 0 := mul_neg_of_pos_of_neg hApos hlt
      linarith

/-- Characterization of positive semidefiniteness for the 3×3 unit-diagonal quadratic form `Q`,
including all degenerate cases. -/
theorem Q_nonneg_iff (a b c : ℝ) :
    (∀ x y z : ℝ, 0 ≤ Q a b c x y z) ↔
      1 - a ^ 2 ≥ 0 ∧ 1 - b ^ 2 ≥ 0 ∧ (c - a * b) ^ 2 ≤ (1 - a ^ 2) * (1 - b ^ 2) := by
  constructor
  · intro h
    have hQ2 : ∀ y z : ℝ, 0 ≤ Q2 (1 - a ^ 2) (c - a * b) (1 - b ^ 2) y z := by
      intro y z
      have hx := h (-(a * y + b * z)) y z
      rw [Q_eq_sq_add_Q2] at hx
      have hzero : (-(a * y + b * z) + a * y + b * z) ^ 2 = 0 := by ring
      rw [hzero] at hx
      linarith
    exact (Q2_nonneg_iff (1 - a ^ 2) (c - a * b) (1 - b ^ 2)).mp hQ2
  · intro h x y z
    have hQ2 : ∀ y z : ℝ, 0 ≤ Q2 (1 - a ^ 2) (c - a * b) (1 - b ^ 2) y z :=
      (Q2_nonneg_iff (1 - a ^ 2) (c - a * b) (1 - b ^ 2)).mpr h
    rw [Q_eq_sq_add_Q2]
    exact add_nonneg (sq_nonneg (x + a * y + b * z)) (hQ2 y z)

/-- Exact feasible interval for the three-path example with `a = b = -3/4` and `c = 1 - h/2`. -/
theorem Q_three_path_nonneg_iff (h : ℝ) :
    (∀ x y z : ℝ, 0 ≤ Q (-3 / 4) (-3 / 4) (1 - h / 2) x y z) ↔ 0 ≤ h ∧ h ≤ 7 / 4 := by
  rw [Q_nonneg_iff]
  have hfactor :
      ((1 - h / 2) - (-3 / 4) * (-3 / 4)) ^ 2 -
          (1 - (-3 / 4 : ℝ) ^ 2) * (1 - (-3 / 4 : ℝ) ^ 2) =
        (1 / 4 : ℝ) * (h * (h - 7 / 4)) := by
    ring
  constructor
  · rintro ⟨_, _, hdisc⟩
    have hprod : h * (h - 7 / 4) ≤ 0 := by linarith
    constructor
    · apply le_of_not_gt
      intro hlt
      have hsub : h - 7 / 4 < 0 := by linarith
      have hpos : 0 < h * (h - 7 / 4) := mul_pos_of_neg_of_neg hlt hsub
      linarith
    · apply le_of_not_gt
      intro hlt
      have hpos_h : 0 < h := by linarith
      have hpos_sub : 0 < h - 7 / 4 := by linarith
      have hpos : 0 < h * (h - 7 / 4) := mul_pos hpos_h hpos_sub
      linarith
  · rintro ⟨h0, h74⟩
    refine ⟨by norm_num, by norm_num, ?_⟩
    have hsub : h - 7 / 4 ≤ 0 := by linarith
    have hprod : h * (h - 7 / 4) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 hsub
    linarith

/-- Explicit value at the all-ones vector when all three off-diagonal correlations are `-3/4`. -/
theorem Q_all_neg_three_fourths_ones_eq :
    Q (-3 / 4) (-3 / 4) (-3 / 4) 1 1 1 = -3 / 2 := by
  unfold Q
  norm_num

/-- Strict negativity at the all-ones vector when all three off-diagonal correlations are `-3/4`. -/
theorem Q_all_neg_three_fourths_ones_neg :
    Q (-3 / 4) (-3 / 4) (-3 / 4) 1 1 1 < 0 := by
  rw [Q_all_neg_three_fourths_ones_eq]
  norm_num

/-- Consequently, `Q (-3/4) (-3/4) (-3/4)` is not positive semidefinite. -/
theorem not_Q_all_neg_three_fourths_nonneg :
    ¬ (∀ x y z : ℝ, 0 ≤ Q (-3 / 4) (-3 / 4) (-3 / 4) x y z) := by
  intro h
  linarith [h 1 1 1, Q_all_neg_three_fourths_ones_neg]

/-- The real polynomial `s⁵ - 6 s³ + (21/2) s` has `0` as its unique real root. -/
theorem quintic_real_root_iff (s : ℝ) :
    s ^ 5 - 6 * s ^ 3 + (21 / 2 : ℝ) * s = 0 ↔ s = 0 := by
  constructor
  · intro hs
    have hfac : s * ((s ^ 2 - 3) ^ 2 + 3 / 2) = 0 := by
      have heq : s ^ 5 - 6 * s ^ 3 + (21 / 2 : ℝ) * s = s * ((s ^ 2 - 3) ^ 2 + 3 / 2) := by ring
      rw [← heq]
      exact hs
    rcases mul_eq_zero.mp hfac with rfl | hpos
    · rfl
    · exfalso
      have hsq : 0 ≤ (s ^ 2 - 3) ^ 2 := sq_nonneg (s ^ 2 - 3)
      linarith
  · rintro rfl
    norm_num

#print axioms Q2_nonneg_iff
#print axioms Q_nonneg_iff
#print axioms Q_three_path_nonneg_iff
#print axioms Q_all_neg_three_fourths_ones_eq
#print axioms Q_all_neg_three_fourths_ones_neg
#print axioms not_Q_all_neg_three_fourths_nonneg
#print axioms quintic_real_root_iff

end SAC
