module

public import SAC.Box
public import SAC.SliceExtend
public import SAC.UnivarSOS
public import SAC.Rank
public import Mathlib.Topology.Algebra.MvPolynomial

public section

namespace SAC

open MvPolynomial Polynomial Matrix

private noncomputable def univarSlicePoly {n : ℕ} (x : Fin n → ℝ) (i : Fin n)
    (P : MvPolynomial (Fin n) ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C
    (Function.update (fun k => Polynomial.C (x k)) i Polynomial.X) P

private lemma eval_univarSlicePoly {n : ℕ} (x : Fin n → ℝ) (i : Fin n)
    (P : MvPolynomial (Fin n) ℝ) (t : ℝ) :
    (univarSlicePoly x i P).eval t = MvPolynomial.eval (Function.update x i t) P := by
  unfold univarSlicePoly
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.eval₂_C, MvPolynomial.eval_C]
  | add p q hp hq =>
    simp [MvPolynomial.eval₂_add, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p k hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.eval_X,
      Polynomial.eval_mul, hp]
    by_cases hk : k = i
    · subst hk
      simp
    · simp [hk]

private noncomputable def quadSlicePoly {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin n) : Polynomial ℝ :=
  let x0 := Function.update x i 0
  let e := Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ)
  let c : ℝ := x0 ⬝ᵥ B *ᵥ x0
  let b : ℝ := x0 ⬝ᵥ B *ᵥ e + e ⬝ᵥ B *ᵥ x0
  let a : ℝ := e ⬝ᵥ B *ᵥ e
  Polynomial.C c + Polynomial.C b * Polynomial.X + Polynomial.C a * Polynomial.X ^ 2

private lemma quadSlicePoly_natDegree_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    (quadSlicePoly B x i).natDegree ≤ 2 := by
  unfold quadSlicePoly
  dsimp only
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · rw [Polynomial.natDegree_C]
      omega
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      rw [Polynomial.natDegree_X]
      omega
  · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_X_pow]

private lemma eval_quadSlicePoly {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    (quadSlicePoly B x i).eval t =
      Function.update x i t ⬝ᵥ B *ᵥ Function.update x i t := by
  have hupd : Function.update x i t =
      Function.update x i 0 + t • Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ) := by
    ext k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [hk]
  rw [hupd]
  unfold quadSlicePoly
  dsimp only
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

private noncomputable def quadMvPoly {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, MvPolynomial.C (B i j) * MvPolynomial.X i * MvPolynomial.X j

private lemma eval_quadMvPoly {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (quadMvPoly B) = x ⬝ᵥ B *ᵥ x := by
  unfold quadMvPoly
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma eval_affine_of_natDegree_le_one (l : Polynomial ℝ) (hl : l.natDegree ≤ 1) (t : ℝ) :
    l.eval t = l.coeff 1 * t + l.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hl)]
  simp [Finset.sum_range_succ]
  ring

private lemma exists_nonzero_box {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (hQ : Q ≠ 0) :
    ∃ V : Fin n → Set ℝ, (∀ k, (V k).Infinite) ∧
      ∀ x : Fin n → ℝ, (∀ k, x k ∈ V k) → MvPolynomial.eval x Q ≠ 0 := by
  have hx0 : ∃ x0 : Fin n → ℝ, MvPolynomial.eval x0 Q ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ (mvPolynomial_eq_zero_of_eval_eq_zero_on_box
      (fun _ => Set.univ) (fun _ => Set.infinite_univ) Q fun x _ => h x)
  rcases hx0 with ⟨x0, hx0⟩
  have hcont : Continuous (fun x : Fin n → ℝ => MvPolynomial.eval x Q) :=
    MvPolynomial.continuous_eval Q
  have hopen : IsOpen {x : Fin n → ℝ | MvPolynomial.eval x Q ≠ 0} :=
    isOpen_ne.preimage hcont
  rcases Metric.isOpen_iff.mp hopen x0 hx0 with ⟨ε, hε, hball⟩
  refine ⟨fun k => Set.Ioo (x0 k - ε) (x0 k + ε), ?_, ?_⟩
  · intro k
    exact Set.Ioo_infinite (by linarith)
  · intro x hx
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro k
    have hk := hx k
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hk.1], by linarith [hk.2]⟩

theorem multi_sos_cancel {n m : ℕ}
    (P : Fin m → MvPolynomial (Fin n) ℝ)
    (Q : MvPolynomial (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q ≠ 0)
    (hsplit : ∀ i : Fin n, ∃ U : Fin n → Set ℝ, (∀ k, (U k).Infinite) ∧
      ∀ x : Fin n → ℝ, (∀ k, x k ∈ U k) →
        ∃ q : Polynomial ℝ, q ≠ 0 ∧ q.Splits ∧
          ∀ t : ℝ, q.eval t = MvPolynomial.eval (Function.update x i t) Q)
    (hsos : ∀ x : Fin n → ℝ,
      (∑ j, (MvPolynomial.eval x (P j))^2) =
        (MvPolynomial.eval x Q)^2 * (x ⬝ᵥ B *ᵥ x)) :
    ∃ L : Fin m → MvPolynomial (Fin n) ℝ,
      (∀ j, P j = Q * L j) ∧
      (∀ x : Fin n → ℝ, (∑ j, (MvPolynomial.eval x (L j))^2) = x ⬝ᵥ B *ᵥ x) := by
  obtain ⟨V, hV_inf, hQ_ne⟩ := exists_nonzero_box Q hQ
  have hL_exists : ∀ j : Fin m, ∃ Lj : MvPolynomial (Fin n) ℝ, P j = Q * Lj := by
    intro j
    let f : (Fin n → ℝ) → ℝ := fun x => MvPolynomial.eval x (P j) / MvPolynomial.eval x Q
    have hPQ : ∀ x : Fin n → ℝ, (∀ k, x k ∈ V k) →
        MvPolynomial.eval x (P j) = MvPolynomial.eval x Q * f x := by
      intro x hx
      dsimp only [f]
      exact (mul_div_cancel₀ (MvPolynomial.eval x (P j)) (hQ_ne x hx)).symm
    have haff : ∀ i x, (∀ k, x k ∈ V k) →
        ∃ a b : ℝ, ∀ t ∈ V i, f (Function.update x i t) = a * t + b := by
      intro i x hx
      rcases hsplit i with ⟨U, hU_inf, hU⟩
      have hgeneric : ∀ y : Fin n → ℝ, (∀ k, y k ∈ U k) →
          ∃ a b : ℝ, ∀ t : ℝ,
            MvPolynomial.eval (Function.update y i t) (P j) =
              MvPolynomial.eval (Function.update y i t) Q * (a * t + b) := by
        intro y hy
        rcases hU y hy with ⟨q, hq_ne, hq_splits, hq_eval⟩
        let p : Fin m → Polynomial ℝ := fun s => univarSlicePoly y i (P s)
        let r : Polynomial ℝ := quadSlicePoly B y i
        have hpoly_eq : (∑ s : Fin m, (p s) ^ 2) = q ^ 2 * r := by
          apply Polynomial.funext
          intro t
          change Polynomial.evalRingHom t (∑ s : Fin m, (p s) ^ 2) =
            Polynomial.evalRingHom t (q ^ 2 * r)
          simp only [map_sum, map_pow, map_mul, Polynomial.coe_evalRingHom]
          have h1 : ∀ s : Fin m,
              (p s).eval t = MvPolynomial.eval (Function.update y i t) (P s) :=
            fun s => eval_univarSlicePoly y i (P s) t
          have hr : r.eval t = Function.update y i t ⬝ᵥ B *ᵥ Function.update y i t :=
            eval_quadSlicePoly B y i t
          simp_rw [h1, hq_eval, hr]
          exact hsos (Function.update y i t)
        obtain ⟨l, hl_eq, hl_deg⟩ :=
          univar_sos_cancel p q r hq_ne hq_splits hpoly_eq (quadSlicePoly_natDegree_le B y i)
        refine ⟨(l j).coeff 1, (l j).coeff 0, fun t => ?_⟩
        have hpj : (p j).eval t = q.eval t * (l j).eval t := by
          rw [hl_eq j, Polynomial.eval_mul]
        rw [eval_univarSlicePoly, hq_eval, eval_affine_of_natDegree_le_one (l j) (hl_deg j) t] at hpj
        exact hpj
      have hQ_slice : ∀ t ∈ V i, MvPolynomial.eval (Function.update x i t) Q ≠ 0 := by
        intro t ht
        apply hQ_ne
        intro k
        by_cases hk : k = i
        · subst hk
          simpa using ht
        · rw [Function.update_of_ne hk]
          exact hx k
      exact extend_affine_slices (P j) Q i U hU_inf hgeneric x (V i) (hV_inf i) hQ_slice
    exact mvPolynomial_denominator_removal (P j) Q f V hV_inf hPQ haff
  choose L hPL using hL_exists
  refine ⟨L, hPL, ?_⟩
  let lhsPoly : MvPolynomial (Fin n) ℝ := ∑ j : Fin m, (L j) ^ 2
  let rhsPoly : MvPolynomial (Fin n) ℝ := quadMvPoly B
  have hpoly : lhsPoly = rhsPoly := by
    apply MvPolynomial.funext_set V hV_inf
    intro x hx
    have hx' : ∀ k, x k ∈ V k := fun k => hx k (Set.mem_univ k)
    have hQx : MvPolynomial.eval x Q ≠ 0 := hQ_ne x hx'
    have hQ2 : (MvPolynomial.eval x Q) ^ 2 ≠ 0 := pow_ne_zero 2 hQx
    have h1 := hsos x
    simp_rw [hPL, map_mul] at h1
    have h2 : (∑ j : Fin m, (MvPolynomial.eval x Q * MvPolynomial.eval x (L j)) ^ 2) =
        (MvPolynomial.eval x Q) ^ 2 * ∑ j : Fin m, (MvPolynomial.eval x (L j)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h2] at h1
    have h3 : (∑ j : Fin m, (MvPolynomial.eval x (L j)) ^ 2) = x ⬝ᵥ B *ᵥ x :=
      mul_left_cancel₀ hQ2 h1
    simpa [lhsPoly, rhsPoly, eval_quadMvPoly] using h3
  intro x
  have h := congr_arg (MvPolynomial.eval x) hpoly
  simpa [lhsPoly, rhsPoly, eval_quadMvPoly] using h

end SAC

#print axioms SAC.multi_sos_cancel
