import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Ring

/- Linear algebra step of Theorem 6.1.
F models finite formal combinations of evaluations. The two maps send
each generator to its compressed and competing polynomial vector.
C and A model the polarized coefficient forms, with the sum included
as an extra index. No assumption on a competing dimension is needed. -/
namespace Revision
open LinearMap Module

variable {F W D I J : Type}
variable [AddCommGroup F] [Module ℝ F]
variable [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
variable [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]

theorem gram_embedding
    (g : J → F) (hg : Submodule.span ℝ (Set.range g) = ⊤)
    (Y : F →ₗ[ℝ] W) (a : F →ₗ[ℝ] D) (hY : Function.Surjective Y)
    (C : I → W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (A : I → D →ₗ[ℝ] D →ₗ[ℝ] ℝ)
    (o : I) (hC : ∀ x, C o x x = 0 → x = 0)
    (hA : ∀ x, A o x x = 0 → x = 0)
    (polar : ∀ i j k, C i (Y (g j)) (Y (g k)) = A i (a (g j)) (a (g k))) :
    finrank ℝ W ≤ finrank ℝ D ∧
    ∃ T : W →ₗ[ℝ] D, Function.Injective T ∧
      (∀ z, T (Y z) = a z) ∧
      (∀ i x y, C i x y = A i (T x) (T y)) ∧
      (finrank ℝ W = finrank ℝ D → Function.Surjective T) := by
  have allpairs : ∀ i x y, C i (Y x) (Y y) = A i (a x) (a y) := by
    intro i x y
    have rows : ∀ j, (C i (Y (g j))).comp Y = (A i (a (g j))).comp a := by
      intro j
      apply LinearMap.ext_on_range hg
      intro k
      exact polar i j k
    have cols : ((C i).flip (Y y)).comp Y = ((A i).flip (a y)).comp a := by
      apply LinearMap.ext_on_range hg
      intro j
      exact LinearMap.congr_fun (rows j) y
    exact LinearMap.congr_fun cols x
  have incl : ker Y ≤ ker a := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply hA
    rw [← allpairs, LinearMap.mem_ker.mp hx]
    simp
  let T := Y.liftOfSurjective hY ⟨a, incl⟩
  have ht : ∀ z, T (Y z) = a z := by
    intro z
    exact LinearMap.equivOfSurjective_apply hY incl
  have forms : ∀ i x y, C i x y = A i (T x) (T y) := by
    intro i x y
    obtain ⟨v, rfl⟩ := hY x
    obtain ⟨w, rfl⟩ := hY y
    rw [ht, ht, allpairs]
  have inj : Function.Injective T := by
    intro x y h
    apply sub_eq_zero.mp
    apply hC
    rw [forms, map_sub, h, sub_self]
    simp
  exact ⟨LinearMap.finrank_le_finrank_of_injective inj, T, inj, ht, forms,
    fun h => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp inj⟩

#print axioms gram_embedding

-- Evaluate the lower bound when W is the image of the symmetry map.
-- k is the codimension of the range of V, so r = s + k.
omit [FiniteDimensional ℝ W] in
theorem dimension_count {S : Type} [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
    (L : S →ₗ[ℝ] W) (onto : Function.Surjective L)
    (s k : ℕ)
    (hs : 2 * finrank ℝ S = (s+k)*(s+k+1))
    (hk : 2 * finrank ℝ (ker L) = k*(k+1)) :
    finrank ℝ W = (s+k)*s - s*(s-1)/2 := by
  have h := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top] at h
  cases s with
  | zero => simp at hs ⊢; omega
  | succ n =>
    have e : (n+1+k)*(n+1+k+1) + (n+1)*n =
        k*(k+1) + 2*((n+1+k)*(n+1)) := by ring
    rw [Nat.add_sub_cancel]
    omega

#print axioms dimension_count
end Revision
