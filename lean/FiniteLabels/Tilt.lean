import FiniteLabels.Observations

noncomputable section
open Finset
open scoped Classical
namespace FiniteLabels.Successive
variable {T : Type} [Fintype T] [DecidableEq T]

def mask (H : Finset T) (i : T) : Option T := if i ∈ H then some i else none

namespace Source
variable (Q : Source T) (H : Finset T)

lemma law_w (v : Three T) :
    (Q.law H).w v = Q.q.w (v 0)*(Q.firstDraw H (v 0)).w (v 1)*
      (Q.nextDraw H (v 0) (v 1)).w (v 2) := by
  let f (u : Three T) := if u = v then (1:ℝ) else 0
  have eq (x y z : T) : f ![x,y,z] =
      if x = v 0 then if y = v 1 then if z = v 2 then 1 else 0 else 0 else 0 := by
    have e : ![x,y,z] = v ↔ x = v 0 ∧ y = v 1 ∧ z = v 2 := by
      constructor
      · intro h;rw [← h];simp
      · rintro ⟨rfl,rfl,rfl⟩;exact eta v
    unfold f
    simp only [e,ite_and]
  have push (p : Prop) [Decidable p] (g : T → ℝ) :
      (∑ i, if p then g i else 0) = if p then ∑ i, g i else 0 := by
    by_cases h : p <;> simp [h]
  have h := Q.law_mean H f
  simpa only [Lottery.mean,eq,f,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,
    if_true,push,mul_assoc] using h

def factor (S : Finset T) (v : Option T) :=
  if v ∈ S.image some then 0 else (left Q.q S)⁻¹

def tilt (v : Three (Option T)) :=
  Q.factor (v 0).toFinset (v 1) * Q.factor ((v 0).toFinset ∪ (v 1).toFinset) (v 2)

lemma tilt_nn (v) : 0 ≤ Q.tilt v := by
  have h (S z) : 0 ≤ Q.factor S z := by
    unfold factor
    split
    · exact le_rfl
    · exact inv_nonneg.mpr (sum_nonneg fun i _ => Q.q.nn i)
  exact mul_nonneg (h _ _) (h _ _)

omit [Fintype T] in
lemma mask_set (i : T) : (mask H i).toFinset = {i} ∩ H := by
  ext j
  by_cases h : i ∈ H <;> simp [mask,h]

lemma factor_eq (S : Finset T) (hs : S.card ≤ 2) (i : T) :
    (Q.draw (S ∩ H) ((card_le_card inter_subset_left).trans hs)).w i =
      Q.factor (S ∩ H) (mask H i) * Q.q.w i := by
  by_cases h : i ∈ H <;> simp [draw,factor,mask,h,div_eq_mul_inv,mul_comm]

lemma tilted (v : Three T) :
    (Q.law H).w v = Q.tilt (mask H ∘ v) * ∏ i, Q.q.w (v i) := by
  have he : ({v 0} ∩ H) ∪ ({v 1} ∩ H) = {v 0,v 1} ∩ H := by
    ext;simp;tauto
  rw [law_w,firstDraw,nextDraw,factor_eq Q H {v 0} (by simp),factor_eq Q H _ (small _ _)]
  simp only [tilt,Function.comp_apply,mask_set,he,Fin.prod_univ_three]
  ring

end Source

/-- Summing a product against a weight that depends only on the mask. -/
lemma collapse {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] [DecidableEq Y]
    (D : (I → Y) → ℝ) (b : X → Y) (q : X → ℝ) :
    ∑ v : I → X, D (b ∘ v) * ∏ i, q (v i) =
      ∑ y : I → Y, D y * ∏ i, ∑ x, if b x = y i then q x else 0 := by
  have e (v : I → X) (y : I → Y) :
      (∏ i, if b (v i) = y i then q (v i) else 0) = if b ∘ v = y then ∏ i, q (v i) else 0 := by
    split
    · next h => rw [← h]; simp
    · next h =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  simp_rw [fun y : I → Y => Fintype.prod_sum (κ := fun _ : I => X)
    (fun i x => if b x = y i then q x else 0)]
  simp only [mul_sum,e,mul_ite,mul_zero]
  conv_rhs => rw [sum_comm]
  simp
