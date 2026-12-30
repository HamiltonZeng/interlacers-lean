import Revision.Components
import Mathlib.Analysis.Matrix.Spectrum

namespace Revision.Network
open Matrix
variable {V : Type}

-- Undirected paths are allowed to use only edges inside the two shores.
def ShoreCut (R : V → V → Prop) (x : V → ℝ) : Prop :=
  (∀ i, x i = 0 ∨ x i = 1) ∧ (∃ i j, x i ≠ x j) ∧
  ∀ i j, x i = x j → Relation.EqvGen (fun a b => R a b ∧ x a = x b) i j

theorem mem_bonds (R : V → V → Prop) (x : V → ℝ) : x ∈ Bonds R ↔ ShoreCut R x := by
  classical
  constructor
  · rintro ⟨bit,ne,c⟩
    refine ⟨bit,ne,?_⟩
    intro i j h
    let r := fun a b => R a b ∧ x a = x b
    let y := fun a => if Relation.EqvGen r i a then (1:ℝ) else 0
    have hy : Respects R x y := by
      intro a b e f
      have ab : Relation.EqvGen r a b := .rel _ _ ⟨e,f⟩
      have iff : Relation.EqvGen r i a ↔ Relation.EqvGen r i b :=
        ⟨fun p => .trans _ _ _ p ab,fun p => .trans _ _ _ p (.symm _ _ ab)⟩
      simp only [y,iff]
    have eq := c y hy i j h
    have refl : Relation.EqvGen r i i := .refl _
    by_contra hn
    change ¬ Relation.EqvGen r i j at hn
    simp [y,refl,hn] at eq
  · rintro ⟨bit,ne,c⟩
    refine ⟨bit,ne,?_⟩
    intro y hy i j h
    have e := c i j h
    clear h
    induction e with
    | rel a b p => exact hy a b p.1 p.2
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ p q => exact p.trans q

variable [Fintype V]
private theorem gram_factor (H : Matrix V V ℝ) (h : H.PosSemidef) :
    ∃ L : Matrix V V ℝ, H = Lᵀ * L := by
  classical
  let ev := h.isHermitian.eigenvalues
  let U : Matrix V V ℝ := h.isHermitian.eigenvectorUnitary
  refine ⟨diagonal (fun k => Real.sqrt (ev k)) * Uᵀ,?_⟩
  have hs : H = U * diagonal ev * Uᵀ := by
    have spec := h.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at spec
    simpa [U,ev,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using spec
  ext i j
  conv => lhs; rw [hs]
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hn : 0 ≤ ev k := h.eigenvalues_nonneg k
  simp only [diagonal_apply]
  simp
  linear_combination -(U i k * U j k) * Real.mul_self_sqrt hn

theorem vectors_iff_deletion {R M} (net : Built V R M) :
    (∃ L : Matrix V V ℝ, L *ᵥ (1 : V → ℝ) = 0 ∧
      ∀ x, ShoreCut R x → (L *ᵥ x) ⬝ᵥ (L *ᵥ x) = 1) ↔ (deletionMatrix R).PosSemidef := by
  rw [← gram_iff_deletion net]
  have norm (L : Matrix V V ℝ) (x : V → ℝ) :
      x ⬝ᵥ (Lᵀ * L) *ᵥ x = (L *ᵥ x) ⬝ᵥ (L *ᵥ x) := by
    rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  constructor
  · rintro ⟨L,hz,eq⟩
    have ps : (Lᵀ * L).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self L
    refine ⟨(2:ℝ) • (Lᵀ * L),ps.smul (by norm_num : (0:ℝ) ≤ 2),?_,?_⟩
    · rw [smul_mulVec,← mulVec_mulVec,hz,mulVec_zero,smul_zero]
    · intro x hx
      rw [smul_mulVec,dotProduct_smul,smul_eq_mul,norm,eq x ((mem_bonds R x).mp hx),mul_one]
  · rintro ⟨H,hp,hz,eq⟩
    obtain ⟨L,hl⟩ := gram_factor ((2:ℝ)⁻¹ • H) (hp.smul (by norm_num : (0:ℝ) ≤ 2⁻¹))
    refine ⟨L,?_,?_⟩
    · have z : (L *ᵥ (1 : V → ℝ)) ⬝ᵥ (L *ᵥ (1 : V → ℝ)) = 0 := by
        rw [← norm,← hl,smul_mulVec,hz,smul_zero,dotProduct_zero]
      exact dotProduct_self_eq_zero.mp z
    · intro x hx
      rw [← norm,← hl,smul_mulVec,dotProduct_smul,smul_eq_mul,eq x ((mem_bonds R x).mpr hx)]
      norm_num

#print axioms mem_bonds
#print axioms vectors_iff_deletion
end Revision.Network
