import FiniteLabels.Kernels
import Mathlib.Algebra.BigOperators.Field

noncomputable section
open Finset
open scoped Classical
namespace FiniteLabels.Successive

abbrev Three (T : Type) := Fin 3 → T
variable {T : Type} [Fintype T] [DecidableEq T]

/-- Remaining probability before a draw. -/
def left (q : Lottery T) (S : Finset T) := ∑ i ∈ univ \ S, q.w i

lemma left_eq (q : Lottery T) (S : Finset T) : left q S = 1 - ∑ i ∈ S, q.w i := by
  rw [eq_sub_iff_add_eq,left,sum_sdiff (subset_univ _),q.mass]

structure Source (T : Type) [Fintype T] [DecidableEq T] where
  q : Lottery T
  enough : ∀ S : Finset T, S.card ≤ 2 → 0 < left q S

/-- Three positive coordinates suffice, irrespective of any zero rows. -/
lemma enough_of_support (q : Lottery T)
    (h : 3 ≤ (univ.filter fun i => 0 < q.w i).card) :
    ∀ S : Finset T, S.card ≤ 2 → 0 < left q S := by
  intro S hs
  obtain ⟨i,hi,hi'⟩ := not_subset.mp
    (show ¬ (univ.filter fun i => 0 < q.w i) ⊆ S from fun hh =>
      (by have h' := card_le_card hh;omega))
  exact (mem_filter.mp hi).2.trans_le (single_le_sum (f := q.w) (fun _ _ => q.nn _)
    (mem_sdiff.mpr ⟨mem_univ i,hi'⟩))

omit [Fintype T] in
lemma small (x y : T) : (#{x,y} : ℕ) ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

namespace Source
variable (Q : Source T) (H S : Finset T) (hs : S.card ≤ 2)

def draw (S : Finset T) (hs : S.card ≤ 2) : Lottery T where
  w i := if i ∈ S then 0 else Q.q.w i / left Q.q S
  nn i := by split;exact le_rfl;exact div_nonneg (Q.q.nn _) (Q.enough S hs).le
  mass := by
    have h : univ \ S = univ.filter fun i => i ∉ S := by ext;simp
    have e := div_self (Q.enough S hs).ne'
    conv_lhs at e => lhs;unfold left;rw [h]
    rw [sum_div,sum_filter] at e
    simpa only [ite_not] using e

lemma draw_mean (f : T → ℝ) :
    (Q.draw S hs).mean f = (∑ i ∈ univ \ S, Q.q.w i*f i) / left Q.q S := by
  have h : univ \ S = univ.filter fun i => i ∉ S := by ext;simp
  simp only [Lottery.mean,draw,h,sum_div,sum_filter,ite_not,ite_mul,zero_mul,div_mul_eq_mul_div,ite_div,zero_div]

lemma budget (S H : Finset T) :
    left Q.q S + (∑ i ∈ S \ H, Q.q.w i) = left Q.q (S ∩ H) := by
  have he : S \ H = S \ (S ∩ H) := by ext;simp
  rw [left_eq,left_eq,he]
  linarith [sum_sdiff (f := Q.q.w) (inter_subset_left (s₁ := S) (s₂ := H))]

def consume (H S : Finset T) := left Q.q S / left Q.q (S ∩ H)
def repeatMass (H S : Finset T) (i : T) :=
  if i ∈ S \ H then Q.q.w i / left Q.q (S ∩ H) else 0

include hs in
lemma rem : 0 < left Q.q (S ∩ H) :=
  Q.enough _ ((card_le_card inter_subset_left).trans hs)

include hs in
lemma cpos : 0 < Q.consume H S := div_pos (Q.enough S hs) (Q.rem H S hs)

include hs in
lemma rnn (i) : 0 ≤ Q.repeatMass H S i := by
  unfold repeatMass
  split
  · exact div_nonneg (Q.q.nn _) (Q.rem H S hs).le
  · exact le_rfl

include hs in
lemma normalized : Q.consume H S + ∑ i, Q.repeatMass H S i = 1 := by
  unfold consume repeatMass
  rw [sum_ite_mem,univ_inter,← sum_div,← add_div,Q.budget,div_self (Q.rem H S hs).ne']

/-- The distribution of the choice is computed without consulting the next
unseen identity. A consume action copies that identity into the list. -/
def step (a : T) : Lottery T where
  w i := (if a = i then Q.consume H S else 0) + Q.repeatMass H S i
  nn i := add_nonneg (by split;exact (Q.cpos H S hs).le;exact le_rfl) (Q.rnn H S hs i)
  mass := by rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ _)]; exact Q.normalized H S hs

lemma step_mean (a : T) (f : T → ℝ) :
    (Q.step H S hs a).mean f = Q.consume H S*f a + ∑ i, Q.repeatMass H S i*f i := by
  simp [Lottery.mean,step,add_mul,sum_add_distrib,ite_mul]

lemma next (f : T → ℝ) :
    (Q.draw (S ∩ H) ((card_le_card inter_subset_left).trans hs)).mean f =
    Q.consume H S * (Q.draw S hs).mean f + ∑ i, Q.repeatMass H S i*f i := by
  unfold Lottery.mean
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,← add_mul]
  congr 1
  have hn := Q.enough S hs
  have hd := Q.rem H S hs
  by_cases hi : i ∈ S
  · by_cases hh : i ∈ H <;> simp [draw,consume,repeatMass,hi,hh]
  · simp only [draw,consume,repeatMass,mem_inter,mem_sdiff,hi,false_and,if_false,add_zero]
    field_simp

lemma step_avg (f : T → ℝ) :
    (Q.draw S hs).mean (fun a => (Q.step H S hs a).mean f) =
      (Q.draw (S ∩ H) ((card_le_card inter_subset_left).trans hs)).mean f := by
  simp only [step_mean,Lottery.mean_add,Lottery.mean_const,Lottery.scale,Q.next H S hs]

lemma fresh (i) (hi : 0 < (Q.draw S hs).w i) : i ∉ S := by
  intro h
  simp [draw,h] at hi
