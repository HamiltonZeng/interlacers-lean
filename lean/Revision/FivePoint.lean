import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- A positive pencil with separately affine scalar data has a polynomial
   vector solution. Only positive real evaluations are used. -/
namespace Revision

variable {E : Type} [AddCommGroup E] [Module ℝ E]
abbrev Form (E : Type) [AddCommGroup E] [Module ℝ E] := E →ₗ[ℝ] E →ₗ[ℝ] ℝ

def Definite (M : Form E) : Prop :=
  (∀ v w, M v w = M w v) ∧ (∀ v, 0 ≤ M v v) ∧ (∀ v, M v v = 0 → v = 0)

private theorem five (a b c d : ℝ)
    (f : ℝ → ℝ) (hf : ∀ t, f t = a + b*t + c*t^2 + d*t^3)
    (nn : ∀ t, 0 < t → 0 ≤ f t) (h2 : f 2 = 0) (h4 : f 4 = 0) :
    f 3 = 0 := by
  have diff : f 1 - 4*f 2 + 6*f 3 - 4*f 4 + f 5 = 0 := by
    simp only [hf]
    ring
  linarith [nn 1 (by norm_num), nn 3 (by norm_num), nn 5 (by norm_num)]

theorem affine_solution (M A : Form E) (b : E →ₗ[ℝ] ℝ)
    (p q h k : ℝ) (x : ℝ → E)
    (pd : ∀ t : ℝ, 0 < t → Definite (M + t • A))
    (sol : ∀ t : ℝ, 0 < t → ∀ w, (M + t • A) (x t) w = (p + t*q)*b w)
    (val : ∀ t : ℝ, 0 < t → b (x t) = h + t*k) :
    ∃ u v : E, ∀ t : ℝ, 0 < t → x t = u + t • v := by
  let u := (2:ℝ) • x 2 - x 4
  let v := (1/2:ℝ) • (x 4 - x 2)
  let y := fun t : ℝ => u + t • v
  have y2 : y 2 = x 2 := by
    dsimp [y, u, v]
    rw [smul_smul, show (2:ℝ)*(1/2) = 1 by norm_num, one_smul, two_smul]
    abel
  have y4 : y 4 = x 4 := by
    dsimp [y, u, v]
    rw [smul_smul, show (4:ℝ)*(1/2) = 2 by norm_num, two_smul, two_smul]
    abel
  let f := fun t : ℝ => (M + t • A) (y t) (y t) -
    2*(p+t*q)*b (y t) + (p+t*q)*(h+t*k)
  have error : ∀ t : ℝ, 0 < t →
      f t = (M + t • A) (y t - x t) (y t - x t) := by
    intro t ht
    unfold f
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, (pd t ht).1 (y t) (x t),
      sol t ht, sol t ht, val t ht]
    ring
  have h3 : f 3 = 0 := by
    apply five (M u u - 2*p*b u + p*h)
      (M u v + M v u + A u u - 2*q*b u - 2*p*b v + p*k + q*h)
      (M v v + A u v + A v u - 2*q*b v + q*k) (A v v)
    · intro t
      simp only [f, y, LinearMap.add_apply, LinearMap.smul_apply, map_add,
        map_smul, smul_eq_mul]
      ring
    · intro t ht
      rw [error t ht]
      exact (pd t ht).2.1 _
    · rw [error 2 (by norm_num), y2, sub_self, map_zero]
    · rw [error 4 (by norm_num), y4, sub_self, map_zero]
  rw [error 3 (by norm_num)] at h3
  have y3 := sub_eq_zero.mp ((pd 3 (by norm_num)).2.2 _ h3)
  refine ⟨u, v, ?_⟩
  intro t ht
  apply sub_eq_zero.mp
  apply (pd t ht).2.2
  suffices hz : ∀ w, (M + t • A) (x t - y t) w = 0 from hz _
  intro w
  rw [map_sub, LinearMap.sub_apply, sol t ht]
  have a2 := sol 2 (by norm_num) w
  have a3 := sol 3 (by norm_num) w
  have a4 := sol 4 (by norm_num) w
  rw [← y2] at a2
  rw [← y3] at a3
  rw [← y4] at a4
  simp only [y, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    smul_eq_mul] at a2 a3 a4 ⊢
  linear_combination -((t-3)*(t-4)/2)*a2 + ((t-2)*(t-4))*a3 - ((t-2)*(t-3)/2)*a4

#print axioms affine_solution
open MvPolynomial
variable {I : Type} [Fintype I] [DecidableEq I]

def Positive (z : I → ℝ) : Prop := ∀ i, 0 < z i

def Separate {D : Type} [AddCommGroup D] [Module ℝ D] (f : (I → ℝ) → D) : Prop :=
  ∀ z, Positive z → ∀ i, ∃ u v : D, ∀ t : ℝ, 0 < t →
    f (Function.update z i t) = u + t • v

omit [Fintype I] in
private theorem pos_update {z : I → ℝ} (hz : Positive z) (i : I) {t : ℝ} (ht : 0 < t) :
    Positive (Function.update z i t) := by
  intro j
  by_cases h : j = i
  · simpa [h] using ht
  · simpa [h] using hz j

theorem polynomial_on_box (f : (I → ℝ) → ℝ) (sep : Separate f) :
    ∃ P : MvPolynomial I ℝ, ∀ z, Positive z → eval z P = f z := by
  classical
  suffices aux : ∀ S : Finset I, ∀ y : I → ℝ, Positive y →
      ∃ P : MvPolynomial I ℝ, ∀ z, Positive z →
        eval z P = f (fun j => if j ∈ S then z j else y j) by
    obtain ⟨P, hP⟩ := aux Finset.univ (fun _ => 1) (fun _ => zero_lt_one)
    exact ⟨P, fun z hz => by simpa using hP z hz⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro y _
    exact ⟨C (f y), fun z _ => by simp⟩
  | @insert i S hi ih =>
    intro y hy
    obtain ⟨P,hP⟩ := ih (Function.update y i 1) (pos_update hy i zero_lt_one)
    obtain ⟨Q,hQ⟩ := ih (Function.update y i 2) (pos_update hy i (by norm_num))
    refine ⟨P + (X i - 1)*(Q-P), ?_⟩
    intro z hz
    let w := fun j => if j ∈ S then z j else y j
    have hw : Positive w := by
      intro j
      dsimp [w]
      split
      · exact hz j
      · exact hy j
    have upd (t : ℝ) : (fun j => if j ∈ S then z j else Function.update y i t j) =
        Function.update w i t := by
      funext j
      by_cases h : j = i
      · simp [h, hi]
      · simp [w, h]
    have last : (fun j => if j ∈ insert i S then z j else y j) = Function.update w i (z i) := by
      funext j
      by_cases h : j = i <;> simp [w, h]
    obtain ⟨u,v,h⟩ := sep w hw i
    rw [map_add, map_mul, map_sub, eval_X, map_one, map_sub, hP z hz, hQ z hz,
      upd, upd, last, h 1 zero_lt_one, h 2 (by norm_num), h _ (hz i)]
    simp only [smul_eq_mul]
    ring

theorem polynomial_solution (N : (I → ℝ) → Form E) (p h : (I → ℝ) → ℝ)
    (b : E →ₗ[ℝ] ℝ) (x : (I → ℝ) → E)
    (hn : Separate N) (hp : Separate p) (hh : Separate h)
    (pd : ∀ z, Positive z → Definite (N z))
    (sol : ∀ z, Positive z → ∀ w, N z (x z) w = p z * b w)
    (val : ∀ z, Positive z → b (x z) = h z) :
    Separate x ∧ ∀ l : E →ₗ[ℝ] ℝ, ∃ P : MvPolynomial I ℝ,
      ∀ z, Positive z → eval z P = l (x z) := by
  have sep : Separate x := by
    intro z hz i
    obtain ⟨M,A,hm⟩ := hn z hz i
    obtain ⟨p₀,q,hp'⟩ := hp z hz i
    obtain ⟨h₀,k,hh'⟩ := hh z hz i
    apply affine_solution M A b p₀ q h₀ k (fun t => x (Function.update z i t))
    · intro t ht
      rw [← hm t ht]
      exact pd _ (pos_update hz i ht)
    · intro t ht w
      rw [← hm t ht, sol _ (pos_update hz i ht), hp' t ht, smul_eq_mul]
    · intro t ht
      rw [val _ (pos_update hz i ht), hh' t ht, smul_eq_mul]
  refine ⟨sep, fun l => polynomial_on_box (fun z => l (x z)) ?_⟩
  intro z hz i
  obtain ⟨u,v,hv⟩ := sep z hz i
  exact ⟨l u, l v, fun t ht => by simp only [hv t ht, map_add, map_smul]⟩

#print axioms polynomial_solution
-- The Rayleigh identity follows by finite differences on the same line.
theorem mixed_energy (M A : Form E) (b : E →ₗ[ℝ] ℝ)
    (p q h k : ℝ) (x : ℝ → E)
    (pd : ∀ t : ℝ, 0 < t → Definite (M + t • A))
    (sol : ∀ t : ℝ, 0 < t → ∀ w, (M + t • A) (x t) w = (p + t*q)*b w)
    (val : ∀ t : ℝ, 0 < t → b (x t) = h + t*k) :
    ∀ t : ℝ, 0 < t → A (x t) (x t) = q*h - p*k := by
  obtain ⟨u,v,hx⟩ := affine_solution M A b p q h k x pd sol val
  intro t ht
  have cross (s : ℝ) (hs : 0 < s) (hne : s ≠ t) :
      A (x s) (x t) = q*h - p*k := by
    have e := sol s hs (x t)
    have f := sol t ht (x s)
    rw [(pd t ht).1, val s hs] at f
    rw [val t ht] at e
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at e f
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination e - f
  have a := cross (t+1) (by linarith) (by linarith)
  have c := cross (t+2) (by linarith) (by linarith)
  rw [hx (t+1) (by linarith)] at a
  rw [hx (t+2) (by linarith)] at c
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul] at a c
  have e : A (u + t • v) (x t) = q*h - p*k := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination 2*a - c
  rwa [← hx t ht] at e

#print axioms mixed_energy
end Revision
