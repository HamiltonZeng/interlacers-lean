module

public import SAC.CofSupport
public import SAC.ChartDense
public import SAC.TreeIdentity
public import SAC.TreeSplit
public import SAC.SignBox
public import SAC.ChartRank
public import SAC.MultiPoles

public section

namespace SAC

open Matrix MvPolynomial

theorem connected_slices {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (i : Fin n) (hTW : coordT n * treeW A i ≠ 0) :
    ∀ j : Fin n, ∃ U : Fin n → Set ℝ, (∀ k, (U k).Infinite) ∧
      ∀ x : Fin n → ℝ, (∀ k, x k ∈ U k) →
        ∃ q r : Polynomial ℝ, q ≠ 0 ∧ r ≠ 0 ∧ q.Splits ∧ r.Splits ∧
          ∀ t : ℝ, q.eval t = eval (Function.update x j t) (coordT n) ∧
            r.eval t = eval (Function.update x j t) (treeW A i) := by
  intro j
  obtain ⟨U, hU_inf, hU⟩ := sign_box A j (coordT n * treeW A i) hTW
  refine ⟨U, hU_inf, fun x hx => ?_⟩
  obtain ⟨hx0, hsgn, hTWx⟩ := hU x hx
  exact tree_split_of_identity A i j x hTWx (tree_slice_identity A hA i j x hx0 hsgn)

theorem connected_cof_rigidity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (hc : ∀ a b : Fin n, Relation.ReflTransGen (fun u v => A v u ≠ 0) a b) (i : Fin n)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosSemidef) {m : ℕ}
    (g : Fin m → MvPolynomial (Fin n) ℝ)
    (hsos : ∀ z, (∑ j, (eval z (g j)) ^ 2) =
      (fun k => eval z (cofV A i k)) ⬝ᵥ B *ᵥ (fun k => eval z (cofV A i k))) :
    ∃ R : Matrix (Fin m) (Fin n) ℝ, B = Rᵀ * R ∧ B.rank ≤ m ∧
      ∀ z j, eval z (g j) = (R *ᵥ (fun k => eval z (cofV A i k))) j := by
  obtain ⟨hTW, hdense⟩ := kernelB_dense A i (cofV_ne_zero A hc i) (kernel_chart A i)
  exact chart_sos_rigidity (cofV A i) B hB (coordT n) (treeW A i) (kernelB A i)
    hTW (kernelB_coord A i) (kernel_chart A i) (connected_slices A hA i hTW) hdense g hsos

theorem connected_pole_removal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (hc : ∀ a b : Fin n, Relation.ReflTransGen (fun u v => A v u ≠ 0) a b) (i : Fin n)
    (P : MvPolynomial (Fin n) ℝ) (e : Fin n → ℕ) (d : ℕ)
    (g : (Fin n → ℝ) → ℝ) (hg : Continuous g) {s : Set (Fin n → ℝ)} (hs : Dense s)
    (hb : ∀ x ∈ s, |eval x P| ≤ g x * |eval x ((∏ k : Fin n, X k ^ e k) * treeW A i ^ d)|) :
    ((∏ k : Fin n, X k ^ e k) * treeW A i ^ d) ∣ P := by
  obtain ⟨hTW, _⟩ := kernelB_dense A i (cofV_ne_zero A hc i) (kernel_chart A i)
  have hW : treeW A i ≠ 0 := right_ne_zero_of_mul hTW
  refine multivariate_pole_removal_monomial_mul P (treeW A i ^ d) e (pow_ne_zero d hW) ?_ g hg hs hb
  intro j
  obtain ⟨U, hU_inf, hU⟩ := connected_slices A hA i hTW j
  refine ⟨U, hU_inf, fun x hx => ?_⟩
  obtain ⟨_, r, _, hr, _, hr_splits, heval⟩ := hU x hx
  refine ⟨r ^ d, pow_ne_zero d hr, hr_splits.pow d, fun t => ?_⟩
  simp only [Polynomial.eval_pow, map_pow, (heval t).2]

#print axioms connected_slices
#print axioms connected_cof_rigidity
#print axioms connected_pole_removal

end SAC
