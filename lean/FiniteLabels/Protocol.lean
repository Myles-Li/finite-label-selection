import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

/-! One common encoder, independent private marks and a label-only action.
The joint table W of one proposal and its label is allowed to have zero rows
and zero columns. All sums below are over actual ordered lists. -/
noncomputable section
open Finset
namespace FiniteLabels

variable {T G I : Type} [Fintype T] [Fintype G] [Fintype I] [DecidableEq I]

structure Joint (T G : Type) [Fintype T] [Fintype G] where
  w : T → G → ℝ
  nn : ∀ x g, 0 ≤ w x g
  mass : ∑ x, ∑ g, w x g = 1

structure Action (T G I : Type) [Fintype T] [Fintype I] where
  pick : (I → G) → I → ℝ
  fresh : (I → G) → T → ℝ
  nn : ∀ z j, 0 ≤ pick z j
  fnn : ∀ z i, 0 ≤ fresh z i
  total : ∀ z, (∑ j, pick z j) + (∑ i, fresh z i) = 1

def Joint.q (W : Joint T G) (x : T) := ∑ g, W.w x g
def Joint.Q (W : Joint T G) (g : G) := ∑ x, W.w x g

variable (W : Joint T G) (D : Action T G I)

lemma Joint.qnn (x) : 0 ≤ W.q x := sum_nonneg fun g _ => W.nn x g
lemma Joint.Qnn (g) : 0 ≤ W.Q g := sum_nonneg fun x _ => W.nn x g
lemma Joint.Qsum : ∑ g, W.Q g = 1 := by
  unfold Q
  rw [sum_comm]
  exact W.mass
lemma Joint.entry (x g) : W.w x g ≤ W.q x :=
  single_le_sum (f := W.w x) (fun i _ => W.nn _ i) (mem_univ g)

/-- Joint probability of a complete list of proposals and observed labels. -/
def lists (z : I → G) (xs : I → T) := ∏ j, W.w (xs j) (z j)
def seen (z : I → G) := ∏ j, W.Q (z j)
def rest (z : I → G) (j : I) := ∏ a ∈ univ.erase j, W.Q (z a)
def refuse := ∑ z, seen W z * ∑ x, D.fresh z x
def fallback (x : T) := ∑ z, seen W z * D.fresh z x

open scoped Classical in
def direct (x : T) := ∑ z, ∑ j, D.pick z j *
    ∑ xs, if xs j = x then lists W z xs else 0

open scoped Classical in
def coincidence := ∑ z, ∑ x, D.fresh z x *
    ∑ xs, if ∃ j, xs j = x then lists W z xs else 0

open scoped Classical in
def rate (g : G) := ∑ z, ∑ j,
  if z j = g then D.pick z j * rest W z j else 0

lemma seen_sum : ∑ z : I → G, seen W z = 1 := by
  unfold seen
  rw [← Fintype.prod_sum (κ := fun _ : I => G) (fun _ g => W.Q g)]
  simp [W.Qsum]

lemma lists_sum (z : I → G) : ∑ xs, lists W z xs = seen W z := by
  exact (Fintype.prod_sum (κ := fun _ : I => T) (fun j x => W.w x (z j))).symm

lemma rest_mul (z : I → G) (j : I) : W.Q (z j) * rest W z j = seen W z :=
  mul_prod_erase _ (fun i => W.Q (z i)) (mem_univ j)

lemma rest_nn (z : I → G) (j : I) : 0 ≤ rest W z j :=
  prod_nonneg fun _ _ => W.Qnn _

omit [DecidableEq I] in
lemma seen_nn (z : I → G) : 0 ≤ seen W z := prod_nonneg fun _ _ => W.Qnn _

open scoped Classical in
lemma one_coordinate (z : I → G) (j : I) (x : T) :
    (∑ xs, if xs j = x then lists W z xs else 0) = W.w x (z j) * rest W z j := by
  let f : I → T → ℝ := fun a y => if a = j ∧ y ≠ x then 0 else W.w y (z a)
  have h (a) (ha : a ≠ j) (y) : f a y = W.w y (z a) := by simp [f, ha]
  calc
    _ = ∑ xs : I → T, ∏ a, f a (xs a) := by
      refine sum_congr rfl fun xs _ => ?_
      split
      · next hx =>
        refine prod_congr rfl fun a _ => ?_
        by_cases ha : a = j
        · simp [ha, f, hx]
        · exact (h a ha _).symm
      · next hx => exact (prod_eq_zero (mem_univ j) (by simp [f,hx])).symm
    _ = _ := by
      rw [← Fintype.prod_sum f, ← mul_prod_erase _ (fun a => ∑ y, f a y) (mem_univ j)]
      congr 1
      · rw [sum_eq_single_of_mem x (mem_univ x)]
        · simp [f]
        · intro y _ hy; simp [f,hy]
      · exact prod_congr rfl fun a ha => sum_congr rfl fun y _ => h a (mem_erase.mp ha).1 y

lemma rate_nn (g) : 0 ≤ rate W D g := by
  classical
  refine sum_nonneg fun z _ => sum_nonneg fun j _ => ?_
  split
  · exact mul_nonneg (D.nn z j) (rest_nn W z j)
  · exact le_rfl

theorem factorization (x : T) :
    direct W D x = ∑ g, W.w x g * rate W D g := by
  classical
  unfold direct rate
  simp_rw [one_coordinate, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  ring

omit [DecidableEq I] in
lemma lists_nn (z : I → G) (xs) : 0 ≤ lists W z xs :=
  prod_nonneg fun _ _ => W.nn _ _

lemma picked_nn (x) : 0 ≤ direct W D x := by
  rw [factorization]
  exact sum_nonneg fun _ _ => mul_nonneg (W.nn _ _) (rate_nn W D _)

omit [Fintype G] [DecidableEq I] in
lemma fresh_limit (z) : (∑ i, D.fresh z i) ≤ 1 := by
  have : 0 ≤ ∑ j, D.pick z j := sum_nonneg fun j _ => D.nn z j
  linarith [D.total z]

lemma sum_rest (j : I) : ∑ z, rest W z j = Fintype.card G := by
  let f : I → G → ℝ := fun i g => if i = j then 1 else W.Q g
  have h (z : I → G) : rest W z j = ∏ a, f a (z a) := by
    rw [← mul_prod_erase _ (fun a => f a (z a)) (mem_univ j)]
    have h1 : f j (z j) = 1 := by simp [f]
    rw [h1, one_mul]
    refine prod_congr rfl fun a ha => ?_
    simp [f,(mem_erase.mp ha).1]
  simp_rw [h]
  rw [← Fintype.prod_sum f, ← mul_prod_erase _ (fun i => ∑ g, f i g) (mem_univ j)]
  have ht : (∏ i ∈ univ.erase j, ∑ g, f i g) = 1 := by
    refine prod_eq_one fun i hi => ?_
    simp [f,(mem_erase.mp hi).1,W.Qsum]
  rw [ht]
  simp [f]

open scoped Classical in
lemma union_guess (z : I → G) (x : T) :
    (∑ xs, if ∃ j, xs j = x then lists W z xs else 0) ≤
      ∑ j, W.w x (z j) * rest W z j := by
  simp_rw [← one_coordinate]
  rw [sum_comm]
  refine sum_le_sum fun xs _ => ?_
  have h (j : I) (_ : j ∈ univ) :
      0 ≤ if xs j = x then lists W z xs else 0 := by
    split
    · exact lists_nn W z xs
    · exact le_rfl
  split
  · next he =>
    obtain ⟨j,hj⟩ := he
    simpa only [hj, if_true] using single_le_sum h (mem_univ j)
  · exact sum_nonneg h

/-- Section 5.2. The fallback law may depend on the whole list. -/
theorem guessing {δ : ℝ} (hδ : 0 ≤ δ) (hq : ∀ x, W.q x ≤ δ) :
    coincidence W D ≤ Fintype.card I * (Fintype.card G : ℝ) * δ := by
  classical
  let B (z : I → G) := ∑ j, δ * rest W z j
  have bnn (z) : 0 ≤ B z := sum_nonneg fun j _ => mul_nonneg hδ (rest_nn W z j)
  calc
    _ ≤ ∑ z, B z := by
      refine sum_le_sum fun z _ => ?_
      calc
        _ ≤ ∑ x, D.fresh z x * B z := by
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ((union_guess W z x).trans ?_) (D.fnn z x)
          exact sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right ((W.entry _ _).trans (hq x)) (rest_nn W z j)
        _ ≤ B z := by
          rw [← sum_mul]
          exact mul_le_of_le_one_left (bnn z) (fresh_limit D z)
    _ = _ := by
      unfold B
      rw [sum_comm]
      simp_rw [← mul_sum, sum_rest]
      simp only [sum_const, card_univ, nsmul_eq_mul]
      ring

/-- Weighted observation formula, valid even for absent labels. -/
lemma rated (v : G → ℝ) :
    ∑ g, v g * rate W D g =
    ∑ z, ∑ j, D.pick z j * (v (z j) * rest W z j) := by
  classical
  unfold rate
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  ring

lemma direct_sum : ∑ x, direct W D x = ∑ g, W.Q g * rate W D g := by
  simp_rw [factorization]
  rw [sum_comm]
  simp only [← sum_mul,Joint.Q]

lemma balance : (∑ x, direct W D x) + refuse W D = 1 := by
  rw [direct_sum, rated]
  simp_rw [rest_mul]
  unfold refuse
  rw [← sum_add_distrib, ← seen_sum (I := I) W]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_mul]
  nlinarith [congrArg (fun a => a * seen W z) (D.total z)]

theorem output_mass : ∑ x, (direct W D x + fallback W D x) = 1 := by
  rw [sum_add_distrib]
  unfold fallback
  conv_lhs => rhs; rw [sum_comm]
  simp_rw [← mul_sum]
  exact balance W D

lemma refuse_nn : 0 ≤ refuse W D :=
  sum_nonneg fun z _ => mul_nonneg (seen_nn W z) (sum_nonneg fun x _ => D.fnn z x)

lemma fallback_nn (x) : 0 ≤ fallback W D x :=
  sum_nonneg fun z _ => mul_nonneg (seen_nn W z) (D.fnn z x)

lemma rate_zero {x g} (hx : direct W D x = 0) (hg : 0 < W.w x g) : rate W D g = 0 := by
  rw [factorization] at hx
  have le := single_le_sum (f := fun i => W.w x i * rate W D i)
      (fun i _ => mul_nonneg (W.nn x i) (rate_nn W D i)) (mem_univ g)
  exact le_antisymm (nonpos_of_mul_nonpos_right (le.trans_eq hx) hg) (rate_nn W D g)
