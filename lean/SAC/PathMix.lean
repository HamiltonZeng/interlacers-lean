module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

public section

namespace SAC

/-- Four real masses on the sign types `(+++), (++-), (+-+), (+--)` have total mass `1`
and all three pair correlations equal to `0` if and only if each mass equals `1 / 4`. -/
theorem sign_type_masses_iff_quarter (p q r s : ℝ) :
    (p + q + r + s = 1 ∧
      p + q - r - s = 0 ∧
      p - q + r - s = 0 ∧
      p - q - r + s = 0) ↔
    (p = 1 / 4 ∧ q = 1 / 4 ∧ r = 1 / 4 ∧ s = 1 / 4) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    norm_num

/-- Standard Euclidean inner product on `ℝ × ℝ`. -/
def dot2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- The three planar phase points `(1, 0)`, `(-1/2, y)`, `(-1/2, -y)`. -/
def phasePoint0 : ℝ × ℝ := (1, 0)
noncomputable def phasePoint1 (y : ℝ) : ℝ × ℝ := (-1 / 2, y)
noncomputable def phasePoint2 (y : ℝ) : ℝ × ℝ := (-1 / 2, -y)

/-- For `y ^ 2 = 3 / 4`, the three planar phase points have unit norms, all off-diagonal
inner products equal to `-1 / 2`, and the `(2/3, 1/3)`-weighted average of each off-diagonal
inner product with `1` (from the all-ones row) vanishes (while each diagonal average is `1`). -/
theorem planar_phase_rows_certificate (y : ℝ) (hy : y ^ 2 = 3 / 4) :
    dot2 phasePoint0 phasePoint0 = 1 ∧
    dot2 (phasePoint1 y) (phasePoint1 y) = 1 ∧
    dot2 (phasePoint2 y) (phasePoint2 y) = 1 ∧
    dot2 phasePoint0 (phasePoint1 y) = -1 / 2 ∧
    dot2 phasePoint0 (phasePoint2 y) = -1 / 2 ∧
    dot2 (phasePoint1 y) phasePoint0 = -1 / 2 ∧
    dot2 (phasePoint1 y) (phasePoint2 y) = -1 / 2 ∧
    dot2 (phasePoint2 y) phasePoint0 = -1 / 2 ∧
    dot2 (phasePoint2 y) (phasePoint1 y) = -1 / 2 ∧
    (2 / 3 : ℝ) * dot2 phasePoint0 phasePoint0 + (1 / 3 : ℝ) * 1 = 1 ∧
    (2 / 3 : ℝ) * dot2 (phasePoint1 y) (phasePoint1 y) + (1 / 3 : ℝ) * 1 = 1 ∧
    (2 / 3 : ℝ) * dot2 (phasePoint2 y) (phasePoint2 y) + (1 / 3 : ℝ) * 1 = 1 ∧
    (2 / 3 : ℝ) * dot2 phasePoint0 (phasePoint1 y) + (1 / 3 : ℝ) * 1 = 0 ∧
    (2 / 3 : ℝ) * dot2 phasePoint0 (phasePoint2 y) + (1 / 3 : ℝ) * 1 = 0 ∧
    (2 / 3 : ℝ) * dot2 (phasePoint1 y) phasePoint0 + (1 / 3 : ℝ) * 1 = 0 ∧
    (2 / 3 : ℝ) * dot2 (phasePoint1 y) (phasePoint2 y) + (1 / 3 : ℝ) * 1 = 0 ∧
    (2 / 3 : ℝ) * dot2 (phasePoint2 y) phasePoint0 + (1 / 3 : ℝ) * 1 = 0 ∧
    (2 / 3 : ℝ) * dot2 (phasePoint2 y) (phasePoint1 y) + (1 / 3 : ℝ) * 1 = 0 := by
  simp only [dot2, phasePoint0, phasePoint1, phasePoint2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    nlinarith [hy]

/-- Determinant of a symmetric `3 × 3` matrix with diagonal entries `g11, g22, g33`
and off-diagonal entries `g12, g13, g23`. -/
def symDet3 (g11 g22 g33 g12 g13 g23 : ℝ) : ℝ :=
  g11 * (g22 * g33 - g23 * g23) -
  g12 * (g12 * g33 - g23 * g13) +
  g13 * (g12 * g23 - g22 * g13)

/-- The `3 × 3` Gram determinant of any three vectors in `ℝ²` vanishes identically. -/
theorem gram_det3_eq_zero (a1 b1 a2 b2 a3 b3 : ℝ) :
    symDet3
      (a1 * a1 + b1 * b1)
      (a2 * a2 + b2 * b2)
      (a3 * a3 + b3 * b3)
      (a1 * a2 + b1 * b2)
      (a1 * a3 + b1 * b3)
      (a2 * a3 + b2 * b3) = 0 := by
  unfold symDet3
  ring

/-- No single triple of unit vectors in `ℝ²` can have three pairwise zero inner products. -/
theorem no_three_orthonormal_in_R2 (u1 u2 u3 : ℝ × ℝ)
    (hu1 : dot2 u1 u1 = 1) (hu2 : dot2 u2 u2 = 1) (hu3 : dot2 u3 u3 = 1)
    (h12 : dot2 u1 u2 = 0) (h13 : dot2 u1 u3 = 0) (h23 : dot2 u2 u3 = 0) :
    False := by
  have hdet := gram_det3_eq_zero u1.1 u1.2 u2.1 u2.2 u3.1 u3.2
  simp only [dot2] at hu1 hu2 hu3 h12 h13 h23
  rw [hu1, hu2, hu3, h12, h13, h23] at hdet
  norm_num [symDet3] at hdet

end SAC

#print axioms SAC.sign_type_masses_iff_quarter
#print axioms SAC.planar_phase_rows_certificate
#print axioms SAC.gram_det3_eq_zero
#print axioms SAC.no_three_orthonormal_in_R2
