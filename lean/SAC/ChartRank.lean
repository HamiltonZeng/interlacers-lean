module

public import SAC.PSD
public import SAC.Radial
public import SAC.MultiSOS

public section

open Matrix MvPolynomial

namespace SAC

private lemma clear_comp {n : ℕ} (T : MvPolynomial (Fin n) ℝ) (b : (Fin n → ℝ) → Fin n → ℝ)
    (hcoord : ∀ k, ∃ H : MvPolynomial (Fin n) ℝ, ∀ x, eval x T ≠ 0 → eval x H = eval x T * b x k)
    (p : MvPolynomial (Fin n) ℝ) :
    ∃ (d : ℕ) (P : MvPolynomial (Fin n) ℝ),
      ∀ x, eval x T ≠ 0 → eval x P = (eval x T) ^ d * eval (b x) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, C a, fun x _ => ?_⟩
    simp
  | add p q hp hq =>
    rcases hp with ⟨d₁, P₁, hP₁⟩
    rcases hq with ⟨d₂, P₂, hP₂⟩
    refine ⟨d₁ + d₂, T ^ d₂ * P₁ + T ^ d₁ * P₂, fun x hT => ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hP₁ x hT, hP₂ x hT, map_add]
    rw [pow_add]
    ring
  | mul_X p k hp =>
    rcases hp with ⟨d₁, P₁, hP₁⟩
    rcases hcoord k with ⟨H, hH⟩
    refine ⟨d₁ + 1, P₁ * H, fun x hT => ?_⟩
    rw [map_mul, hP₁ x hT, hH x hT, map_mul, eval_X, pow_succ]
    ring

private lemma clear_comp_fin {n m : ℕ} (T : MvPolynomial (Fin n) ℝ) (b : (Fin n → ℝ) → Fin n → ℝ)
    (hcoord : ∀ k, ∃ H : MvPolynomial (Fin n) ℝ, ∀ x, eval x T ≠ 0 → eval x H = eval x T * b x k)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    ∃ (d : ℕ) (P : Fin m → MvPolynomial (Fin n) ℝ),
      ∀ j x, eval x T ≠ 0 → eval x (P j) = (eval x T) ^ d * eval (b x) (g j) := by
  choose dj Pj hPj using fun j => clear_comp T b hcoord (g j)
  let d : ℕ := Finset.univ.sup dj
  refine ⟨d, fun j => T ^ (d - dj j) * Pj j, fun j x hT => ?_⟩
  have hle : dj j ≤ d := Finset.le_sup (f := dj) (Finset.mem_univ j)
  rw [map_mul, map_pow, hPj j x hT, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

private lemma quad_scale {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (y : Fin n → ℝ) :
    c ^ 2 * (y ⬝ᵥ B *ᵥ y) = (fun k => c * y k) ⬝ᵥ B *ᵥ (fun k => c * y k) := by
  change c ^ 2 * (y ⬝ᵥ B *ᵥ y) = (c • y) ⬝ᵥ B *ᵥ (c • y)
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem chart_sos_rigidity {n : ℕ}
    (v : Fin n → MvPolynomial (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosSemidef)
    (T W : MvPolynomial (Fin n) ℝ) (b : (Fin n → ℝ) → Fin n → ℝ)
    (hTW : T * W ≠ 0)
    (hcoord : ∀ k, ∃ H : MvPolynomial (Fin n) ℝ, ∀ x, eval x T ≠ 0 → eval x H = eval x T * b x k)
    (hchart : ∀ x, eval x T ≠ 0 → ∀ k, eval x T * eval (b x) (v k) = eval x W * x k)
    (hsplit : ∀ i : Fin n, ∃ U : Fin n → Set ℝ, (∀ k, (U k).Infinite) ∧
      ∀ x : Fin n → ℝ, (∀ k, x k ∈ U k) →
        ∃ q r : Polynomial ℝ, q ≠ 0 ∧ r ≠ 0 ∧ q.Splits ∧ r.Splits ∧
          ∀ t : ℝ, q.eval t = eval (Function.update x i t) T ∧
            r.eval t = eval (Function.update x i t) W)
    (hdense : ∀ p : MvPolynomial (Fin n) ℝ,
      (∀ x, eval x T ≠ 0 → eval x W ≠ 0 → eval (b x) p = 0) → p = 0)
    {m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ)
    (hsos : ∀ z, (∑ j, (eval z (g j)) ^ 2) =
      (fun k => eval z (v k)) ⬝ᵥ B *ᵥ (fun k => eval z (v k))) :
    ∃ A : Matrix (Fin m) (Fin n) ℝ, B = Aᵀ * A ∧ B.rank ≤ m ∧
      ∀ z j, eval z (g j) = (A *ᵥ (fun k => eval z (v k))) j := by
  have hT_ne : T ≠ 0 := left_ne_zero_of_mul hTW
  have hW_ne : W ≠ 0 := right_ne_zero_of_mul hTW
  obtain ⟨d, P₀, hP₀⟩ := clear_comp_fin T b hcoord g
  let P : Fin m → MvPolynomial (Fin n) ℝ := fun j => T ^ 2 * P₀ j
  let Q : MvPolynomial (Fin n) ℝ := T ^ (d + 1) * W
  have hQ_ne : Q ≠ 0 := mul_ne_zero (pow_ne_zero (d + 1) hT_ne) hW_ne
  have hQ_split : ∀ i : Fin n, ∃ U : Fin n → Set ℝ, (∀ k, (U k).Infinite) ∧
      ∀ x : Fin n → ℝ, (∀ k, x k ∈ U k) →
        ∃ q : Polynomial ℝ, q ≠ 0 ∧ q.Splits ∧
          ∀ t : ℝ, q.eval t = eval (Function.update x i t) Q := by
    intro i
    obtain ⟨U, hU_inf, hU⟩ := hsplit i
    refine ⟨U, hU_inf, fun x hx => ?_⟩
    obtain ⟨q, r, hq, hr, hq_sp, hr_sp, heval⟩ := hU x hx
    refine ⟨q ^ (d + 1) * r, mul_ne_zero (pow_ne_zero (d + 1) hq) hr,
      (hq_sp.pow (d + 1)).mul hr_sp, fun t => ?_⟩
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_pow, map_mul, map_pow, (heval t).1,
      (heval t).2]
  have hPQ_sos : ∀ x : Fin n → ℝ,
      (∑ j, (eval x (P j)) ^ 2) = (eval x Q) ^ 2 * (x ⬝ᵥ B *ᵥ x) := by
    intro x
    by_cases hTx : eval x T = 0
    · have hQx : eval x Q = 0 := by
        simp [Q, hTx]
      have hPx : ∀ j, eval x (P j) = 0 := fun j => by
        simp [P, hTx]
      simp [hQx, hPx]
    · have hPx : ∀ j, eval x (P j) = (eval x T) ^ (d + 2) * eval (b x) (g j) := fun j => by
        simp only [P, map_mul, map_pow, hP₀ j x hTx]
        rw [← mul_assoc, ← pow_add]
        congr 2
        omega
      have hQv : ∀ k, eval x Q * x k = (eval x T) ^ (d + 2) * eval (b x) (v k) := fun k => by
        have hk := hchart x hTx k
        simp only [Q, map_mul, map_pow]
        calc
          (eval x T) ^ (d + 1) * eval x W * x k
              = (eval x T) ^ (d + 1) * (eval x W * x k) := by ring
          _ = (eval x T) ^ (d + 1) * (eval x T * eval (b x) (v k)) := by rw [hk]
          _ = (eval x T) ^ (d + 2) * eval (b x) (v k) := by rw [pow_succ]; ring
      have hLHS : (∑ j, (eval x (P j)) ^ 2) =
          ((eval x T) ^ (d + 2)) ^ 2 * (∑ j, (eval (b x) (g j)) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hPx j, mul_pow]
      rw [hLHS, hsos (b x), quad_scale B (eval x Q) x,
        quad_scale B ((eval x T) ^ (d + 2)) (fun k => eval (b x) (v k))]
      have hfun : (fun k => eval x Q * x k) = (fun k => (eval x T) ^ (d + 2) * eval (b x) (v k)) :=
        funext hQv
      rw [hfun]
  obtain ⟨R, hPR, hRsos⟩ := SAC.multi_sos_cancel P Q B hQ_ne hQ_split hPQ_sos
  have hB_symm : B.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hB.isHermitian
  obtain ⟨A, hBA, hrank, hRA⟩ := SAC.polynomial_sos_rigidity R B hB_symm hRsos
  refine ⟨A, hBA, hrank, fun z j => ?_⟩
  have hpoly : g j - ∑ k, C (A j k) * v k = 0 := by
    apply hdense
    intro x hTx _
    have hP_eq : eval x (P j) = eval x Q * eval x (R j) := by
      rw [hPR j, map_mul]
    have hP_lhs : eval x (P j) = (eval x T) ^ (d + 2) * eval (b x) (g j) := by
      simp only [P, map_mul, map_pow, hP₀ j x hTx]
      rw [← mul_assoc, ← pow_add]
      congr 2
      omega
    have hP_rhs : eval x Q * eval x (R j) =
        (eval x T) ^ (d + 2) * ∑ k, A j k * eval (b x) (v k) := by
      rw [hRA x j]
      simp only [Matrix.mulVec, dotProduct, Q, map_mul, map_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := hchart x hTx k
      calc
        (eval x T) ^ (d + 1) * eval x W * (A j k * x k)
            = (eval x T) ^ (d + 1) * A j k * (eval x W * x k) := by ring
        _ = (eval x T) ^ (d + 1) * A j k * (eval x T * eval (b x) (v k)) := by rw [hk]
        _ = (eval x T) ^ (d + 2) * (A j k * eval (b x) (v k)) := by rw [pow_succ]; ring
    have heq : (eval x T) ^ (d + 2) * eval (b x) (g j) =
        (eval x T) ^ (d + 2) * ∑ k, A j k * eval (b x) (v k) := by
      rw [← hP_lhs, hP_eq, hP_rhs]
    have hcancel : eval (b x) (g j) = ∑ k, A j k * eval (b x) (v k) :=
      mul_left_cancel₀ (pow_ne_zero (d + 2) hTx) heq
    rw [map_sub, map_sum]
    simp only [map_mul, eval_C]
    linarith
  have hgj : g j = ∑ k, C (A j k) * v k := sub_eq_zero.mp hpoly
  rw [hgj, map_sum]
  simp [Matrix.mulVec, dotProduct]

theorem chart_sos_upper_bound {n : ℕ}
    (v : Fin n → MvPolynomial (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosSemidef) :
    ∃ g : Fin B.rank → MvPolynomial (Fin n) ℝ,
      ∀ z, (∑ j, (eval z (g j)) ^ 2) =
        (fun k => eval z (v k)) ⬝ᵥ B *ᵥ (fun k => eval z (v k)) := by
  obtain ⟨A, hBA⟩ := SAC.psd_gram_rank B hB
  refine ⟨fun j => ∑ k, C (A j k) * v k, fun z => ?_⟩
  have heval : ∀ j, eval z (∑ k, C (A j k) * v k) = (A *ᵥ (fun k => eval z (v k))) j := by
    intro j
    simp [Matrix.mulVec, dotProduct]
  simp_rw [heval]
  have h := (SAC.gram_quadraticForm A (fun k => eval z (v k))).symm
  conv_rhs => rw [hBA]
  exact h

#print axioms chart_sos_rigidity
#print axioms chart_sos_upper_bound

end SAC
