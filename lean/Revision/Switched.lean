import Revision.Reciprocal
import Revision.Systems

namespace Revision
open Matrix SAC
noncomputable section
variable {n : ℕ}
local notation "Vec" => Fin n → ℝ
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

-- The common sign of the transformed p and h is immaterial.
def turn (S : Finset (Fin n)) (f : Vec → ℝ) (z : Vec) :=
  weight S z * f (signCoords S (invCoords S z))

def rot (S : Finset (Fin n)) (i : Fin n) (p q : ℝ) : ℝ × ℝ :=
  if i ∈ S then (-q,p) else (p,q)

theorem turn_line (S : Finset (Fin n)) (i : Fin n) (z : Vec) (f : Vec → ℝ)
    (p q : ℝ) (e : ∀ t, f (Function.update (signCoords S (invCoords S z)) i t) = p+t*q)
    (t : ℝ) (ht : 0 < t) :
    turn S f (Function.update z i t) =
      weight (S.erase i) z * (rot S i p q).1 + t * (weight (S.erase i) z * (rot S i p q).2) := by
  have step : signCoords S (invCoords S (Function.update z i t)) =
      Function.update (signCoords S (invCoords S z)) i (if i ∈ S then -t⁻¹ else t) := by
    funext j
    by_cases h : j = i
    · subst j
      by_cases b : i ∈ S <;> simp [signCoords,invCoords,b]
    · simp [signCoords,invCoords,h]
  rw [turn,weight_update,step,e]
  by_cases h : i ∈ S
  · simp [rot,h]
    field_simp
    ring
  · simp [rot,h]
    ring

theorem turn_separate (S : Finset (Fin n)) {f : Vec → ℝ} (lines : AllLines f) :
    Separate (turn S f) := by
  intro z _ i
  obtain ⟨p,q,e⟩ := lines (signCoords S (invCoords S z)) i
  exact ⟨_,_,turn_line S i z f p q e⟩

def baseP (A : Mat) (z : Vec) := (dMat A z).det
def baseH (A B : Mat) (z : Vec) := (B * (dMat A z).adjugate).trace

abbrev Realizes (A B : Mat) (S : Finset (Fin n)) :=
  Solution (turn S (baseP A)) (turn S (baseH A B))

variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {A B : Matrix (Fin n) (Fin n) ℝ} {S : Finset (Fin n)}

theorem Realizes.sep (R : Realizes A B S E) : Separate R.x := by
  have hn : Separate R.N :=
    fun z h i => ⟨R.N (Function.update z i 0), R.D i, fun t _ => R.slope z h i t⟩
  exact (polynomial_solution R.N _ _ R.b R.x hn
    (turn_separate S (diagonal_lines A B).1) (turn_separate S (diagonal_lines A B).2)
    R.pd R.sol R.val).1

theorem updated_pos {z : Vec} (hz : Positive z) (i : Fin n) {t : ℝ} (ht : 0 < t) :
    Positive (Function.update z i t) := by
  intro j
  by_cases h : j = i
  · simpa [h] using ht
  · simpa [h] using hz j

-- One finite difference gives the mixed energy along an ordinary or
-- reciprocal coordinate. The two coefficient transformations have determinant 1.
theorem Realizes.energy (R : Realizes A B S E) (ha : A.IsSymm) (z : Vec)
    (hz : Positive z) (i : Fin n) :
    ∀ t, 0 < t → R.D i (R.x (Function.update z i t)) (R.x (Function.update z i t)) =
    (weight (S.erase i) z)^2 *
      (col A i (signCoords S (invCoords S z)) ⬝ᵥ B *ᵥ col A i (signCoords S (invCoords S z))) := by
  let y := signCoords S (invCoords S z)
  obtain ⟨p,q,f⟩ := (diagonal_lines A B).1 y i
  obtain ⟨h,k,g⟩ := (diagonal_lines A B).2 y i
  have fp := turn_line S i z (baseP A) p q f
  have gh := turn_line S i z (baseH A B) h k g
  let c := weight (S.erase i) z
  have em := mixed_energy (R.N (Function.update z i 0)) (R.D i) R.b
    (c*(rot S i p q).1) (c*(rot S i p q).2) (c*(rot S i h k).1) (c*(rot S i h k).2)
    (fun t => R.x (Function.update z i t))
    (fun t ht => by rw [← R.slope z hz i]; exact R.pd _ (updated_pos hz i ht))
    (fun t ht w => by rw [← R.slope z hz i,R.sol _ (updated_pos hz i ht),fp t ht])
    (fun t ht => by rw [R.val _ (updated_pos hz i ht),gh t ht])
  have sym : (dMat A y).IsSymm := (isSymm_diagonal y).sub ha
  have ray := rayleigh_identity (dMat A y) B sym i
  have shift : dMat A y + Matrix.single i i 1 = dMat A (Function.update y i (y i + 1)) := by
    ext j k
    by_cases e : j = i <;> by_cases b : k = i <;>
      simp [dMat, diagonal_apply, Matrix.single_apply, e, b] <;> grind
  have f0 := f (y i)
  have g0 := g (y i)
  simp only [Function.update_eq_self] at f0 g0
  dsimp only at ray f g f0 g0
  rw [shift,f,g,f0,g0] at ray
  have ce : col A i y = fun j => (dMat A y).adjugate j i := funext (fun j => eval_cofV A i j y)
  intro t ht
  change _ = c^2 * (col A i y ⬝ᵥ B *ᵥ col A i y)
  rw [em t ht,ce,← ray]
  by_cases b : i ∈ S <;> simp [rot,b] <;> ring

#print axioms Realizes.energy

private theorem const_rows {m : ℕ} (u v : Fin m → ℝ) (c : ℝ)
    (h : ∀ t : ℝ, 0 < t → (∑ j, (u j+t*v j)^2) = c) (j : Fin m) :
    v j = 0 := by
  have hv : (∑ j, 2*(v j)^2) = 0 := by
    have e : (∑ j, 2*(v j)^2) =
        (∑ j, (u j+1*v j)^2) + (∑ j, (u j+3*v j)^2) - 2*(∑ j, (u j+2*v j)^2) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e,h 1 (by norm_num),h 3 (by norm_num),h 2 (by norm_num)]
    ring
  have vj := (Finset.sum_eq_zero_iff_of_nonneg
    (f := fun j => 2 * (v j)^2) (fun _ _ => by positivity)).mp hv j (Finset.mem_univ j)
  nlinarith

theorem Realizes.polar (R : Realizes A B S E) (ha : A.IsSymm)
    (hc : ∀ j k : Fin n, Relation.ReflTransGen (fun u v => A v u ≠ 0) j k)
    (hb : B.PosSemidef) (i : Fin n) (z w : Vec) (hz : Positive z) (hw : Positive w) :
    R.D i (R.x z) (R.x w) = weight (S.erase i) z * weight (S.erase i) w *
      (col A i (signCoords S (invCoords S z)) ⬝ᵥ B *ᵥ col A i (signCoords S (invCoords S w))) := by
  obtain ⟨m,L,fac⟩ := R.fac i
  let f := fun j y => L j (R.x y)
  have sep (j) : Separate (f j) := by
    intro y hy k
    obtain ⟨u,v,e⟩ := Realizes.sep R _ hy k
    exact ⟨L j u,L j v,fun t ht => by simp only [f,e t ht,map_add,map_smul]⟩
  have hi (j y) (hy : Positive y) (t : ℝ) (ht : 0 < t) : f j (Function.update y i t) = f j y := by
    obtain ⟨u,v,e⟩ := Realizes.sep R _ hy i
    have en := Realizes.energy R ha y hy i
    have h := const_rows (fun l => L l u) (fun l => L l v) _ (fun s hs => by
      have a := en s hs
      rw [fac,e s hs] at a
      simpa only [pow_two,map_add,map_smul,smul_eq_mul] using a) j
    have y0 := e (y i) (hy i)
    rw [Function.update_eq_self] at y0
    simp only [f,e t ht,y0,map_add,map_smul,smul_eq_mul,h,mul_zero,add_zero]
  obtain ⟨M,hM,_,rep⟩ := reciprocal_rigidity A B ha hc hb S i f sep hi (by
    intro y hy
    have h := Realizes.energy R ha y hy i (y i) (hy i)
    rw [Function.update_eq_self,fac] at h
    simpa only [f,pow_two] using h)
  rw [fac]
  conv => rhs; rw [hM,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  unfold dotProduct
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change f j z * f j w = _
  rw [rep _ hz,rep _ hw]
  ring

#print axioms Realizes.polar
end
end Revision
