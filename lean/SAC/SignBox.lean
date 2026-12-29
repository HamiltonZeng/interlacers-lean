module

public import SAC.MultiSOS
public import Mathlib.Topology.Algebra.MvPolynomial

public section

namespace SAC

theorem sign_box {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n)
    (P : MvPolynomial (Fin n) ℝ) (hP : P ≠ 0) :
    ∃ U : Fin n → Set ℝ, (∀ k, (U k).Infinite) ∧
      ∀ x : Fin n → ℝ, (∀ k, x k ∈ U k) →
        (∀ k, x k ≠ 0) ∧ (∀ k, k ≠ j → 0 ≤ A k j / x k) ∧ MvPolynomial.eval x P ≠ 0 := by
  let V : Fin n → Set ℝ := fun k => if A k j < 0 then Set.Iio 0 else Set.Ioi 0
  have hV_inf : ∀ k, (V k).Infinite := by
    intro k
    dsimp [V]
    split_ifs
    · exact Set.Iio_infinite 0
    · exact Set.Ioi_infinite 0
  have hV_open : ∀ k, IsOpen (V k) := by
    intro k
    dsimp [V]
    split_ifs
    · exact isOpen_Iio
    · exact isOpen_Ioi
  have hy : ∃ y : Fin n → ℝ, (∀ k, y k ∈ V k) ∧ MvPolynomial.eval y P ≠ 0 := by
    by_contra h
    push Not at h
    apply hP
    apply MvPolynomial.funext_set V hV_inf
    intro x hx
    simpa using h x (fun k => hx k (Set.mem_univ k))
  rcases hy with ⟨y, hyV, hyP⟩
  let W : Set (Fin n → ℝ) :=
    Set.univ.pi V ∩ {x : Fin n → ℝ | MvPolynomial.eval x P ≠ 0}
  have hW_open : IsOpen W := by
    refine (isOpen_set_pi Set.finite_univ fun k _ => hV_open k).inter ?_
    exact isOpen_ne.preimage (MvPolynomial.continuous_eval P)
  have hyW : y ∈ W := ⟨fun k _ => hyV k, hyP⟩
  rcases Metric.isOpen_iff.mp hW_open y hyW with ⟨r, hr_pos, hr_sub⟩
  refine ⟨fun k => Set.Ioo (y k - r) (y k + r), ?_, ?_⟩
  · intro k
    exact Set.Ioo_infinite (by linarith)
  · intro x hx
    have hx_ball : x ∈ Metric.ball y r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
      intro k
      rw [Real.dist_eq, abs_lt]
      have hxk := hx k
      constructor <;> linarith [hxk.1, hxk.2]
    have hxW : x ∈ W := hr_sub hx_ball
    have hxV : ∀ k, x k ∈ V k := fun k => hxW.1 k (Set.mem_univ k)
    refine ⟨?_, ?_, hxW.2⟩
    · intro k
      have hxk := hxV k
      dsimp [V] at hxk
      split_ifs at hxk
      · exact ne_of_lt hxk
      · exact ne_of_gt hxk
    · intro k _
      have hxk := hxV k
      dsimp [V] at hxk
      split_ifs at hxk with hA
      · exact div_nonneg_of_nonpos (le_of_lt hA) (le_of_lt hxk)
      · exact div_nonneg (not_lt.mp hA) (le_of_lt hxk)

end SAC

#print axioms SAC.sign_box
