import Revision.Shore
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.BilinearForm

namespace Revision.Network
open Matrix
variable {V : Type}

theorem symmetric {R M} (net : Built V R M) : ∀ i j, M i j = M j i := by
  induction net with
  | pair => intro i j; simp [initial, eq_comm]
  | duplicate _ _ _ _ ih => exact ih
  | @split V R M _ _ a b _ _ _ ih =>
    rintro (_|i) (_|j) <;> try rfl
    simp only [subdivide, ih i j]
    split_ifs <;> ring

variable [Fintype V]
local notation "Sq" => Matrix V V ℝ

private theorem shifted (H : Sq) (hp : H.PosSemidef) (hz : H *ᵥ (1 : V → ℝ) = 0) :
    Laws (fun x => x ⬝ᵥ H *ᵥ x) := by
  classical
  have sym : H.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hp.isHermitian
  suffices l : Laws (fun x => Matrix.toBilin' H x x) by
    simpa only [Matrix.toBilin'_apply'] using l
  apply of_bilinear
  intro x c
  have e : (fun i => x i + c) = x + c • (1 : V → ℝ) := by funext i; simp
  rw [e, Matrix.toBilin'_apply', Matrix.toBilin'_apply', mulVec_add, mulVec_smul,
    hz, smul_zero, add_zero, add_dotProduct, smul_dotProduct,
    sym.dotProduct_mulVec_comm (x := (1 : V → ℝ)) (y := x), hz]
  simp

-- The factor 2 scales the unit Gram matrix to the integral normalization.
theorem matrix_criterion {R M} (net : Built V R M) :
    (∃ H : Sq, H.PosSemidef ∧ H *ᵥ (1 : V → ℝ) = 0 ∧
      ∀ x ∈ Bonds R, x ⬝ᵥ H *ᵥ x = 2) ↔ (Matrix.of M).PosSemidef := by
  obtain ⟨l,u⟩ := canonical (as_system net)
  constructor
  · rintro ⟨H,hp,hz,hu⟩
    have eq := unique (as_system net) _ (shifted H hp hz) hu
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      exact symmetric net j i
    · intro x
      have hn := hp.dotProduct_mulVec_nonneg x
      simp only [star_trivial] at hn ⊢
      change 0 ≤ form M x
      rwa [← eq]
  · intro hp
    refine ⟨Matrix.of M, hp, ?_, u⟩
    apply hp.dotProduct_mulVec_zero_iff.mp
    simp only [star_trivial]
    change form M (fun _ => 1) = 0
    have e := l.shift 0 1
    simpa [l.zero] using e

#print axioms matrix_criterion
end Revision.Network
