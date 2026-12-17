import FiniteLabels.Protocol

noncomputable section
open Finset
namespace FiniteLabels
variable {T G I : Type} [Fintype T] [Fintype G] [Fintype I] [DecidableEq I]
variable (W : Joint T G) (D : Action T G I)

open scoped Classical in
lemma all_inside (s : Finset G) :
    (∑ z : I → G, if ∀ j, z j ∈ s then seen W z else 0) =
      (∑ g ∈ s, W.Q g) ^ Fintype.card I := by
  let f (_ : I) (g : G) := if g ∈ s then W.Q g else 0
  have hs (i : I) : ∑ g, f i g = ∑ g ∈ s, W.Q g := by
    simp [f]
  calc
    _ = ∑ z : I → G, ∏ j, f j (z j) := by
      refine sum_congr rfl fun z _ => ?_
      split
      · next ha => exact prod_congr rfl fun j _ => (if_pos (ha j)).symm
      · next ha =>
        obtain ⟨j,hj⟩ := not_forall.mp ha
        exact (prod_eq_zero (mem_univ j) (if_neg hj)).symm
    _ = _ := by rw [← Fintype.prod_sum f]; simp [hs]

open scoped Classical in
lemma picked_inside (s : Finset G) :
    ∑ g ∈ s, W.Q g * rate W D g =
    ∑ z, seen W z * ∑ j, if z j ∈ s then D.pick z j else 0 := by
  let v := fun g => if g ∈ s then W.Q g else 0
  have h : ∑ g, v g * rate W D g = ∑ g ∈ s, W.Q g * rate W D g := by
    simp only [v, ite_mul, zero_mul, ← sum_filter]
    simp
  rw [← h, rated]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : z j ∈ s
  · simp only [v, if_pos hj, rest_mul]
    exact mul_comm _ _
  · simp [v,hj]

/-- The knot inequality holds for every subset of the labels, in any order. -/
theorem knot (s : Finset G) :
    (∑ g ∈ s, W.Q g) ^ Fintype.card I ≤
      (∑ g ∈ s, W.Q g * rate W D g) + refuse W D := by
  classical
  rw [← all_inside, picked_inside, refuse, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [← mul_add]
  split
  · next h => simp [h, D.total z]
  · refine mul_nonneg (seen_nn W z) (add_nonneg (sum_nonneg ?_) (sum_nonneg fun x _ => D.fnn z x))
    intro j _
    split
    · exact D.nn z j
    · exact le_rfl

/-- The rate of a label of positive mass is at most the number of positions. -/
theorem rate_bound (g : G) : rate W D g ≤ Fintype.card I := by
  classical
  let f (j : I) (a : I) (b : G) := if a = j then (if b = g then (1:ℝ) else 0) else W.Q b
  have ht (j : I) : ∑ z : I → G, ∏ a, f j a (z a) = 1 := by
    rw [← Fintype.prod_sum (f j)]
    refine prod_eq_one fun a _ => ?_
    by_cases h : a = j
    · simp [f,h]
    · simp [f,h,W.Qsum]
  unfold rate
  rw [sum_comm]
  calc
    _ ≤ ∑ j : I, ∑ z : I → G, ∏ a, f j a (z a) := by
      refine sum_le_sum fun j _ => sum_le_sum fun z _ => ?_
      have hp : ∏ a ∈ univ.erase j, f j a (z a) = rest W z j := by
        refine prod_congr rfl fun a ha => ?_
        simp [f,(mem_erase.mp ha).1]
      rw [← mul_prod_erase _ (fun a => f j a (z a)) (mem_univ j),hp]
      by_cases h : z j = g
      · have l := single_le_sum (s := univ) (f := D.pick z) (fun b _ => D.nn z b) (mem_univ j)
        have m := sum_nonneg (s := univ) (f := D.fresh z) (fun i _ => D.fnn z i)
        simp only [f, if_pos h, if_true, one_mul]
        exact mul_le_of_le_one_left (rest_nn W z j) (by linarith [D.total z])
      · simp [h,f]
    _ = _ := by simp [ht]

/-- Filling the labels in order of increasing rates minimizes direct mass.
The threshold c need not be a rate, and ties may be split arbitrarily. -/
lemma cheapest {v Q r : G → ℝ} {c : ℝ} {s : Finset G}
    (hv : ∀ g, 0 ≤ v g) (hQ : ∀ g, v g ≤ Q g)
    (hl : ∀ g ∈ s, r g ≤ c) (hr : ∀ g ∉ s, c ≤ r g) :
    (∑ g ∈ s, Q g * r g) + c * ((∑ g, v g) - ∑ g ∈ s, Q g) ≤
      ∑ g, v g * r g := by
  classical
  have H : ∑ g ∈ s, (Q g * r g - c * Q g) ≤ ∑ g, (v g * r g - c * v g) := by
    have eq : univ.filter (fun g => g ∈ s) = s := by ext; simp
    conv_lhs => rw [← eq, sum_filter]
    refine sum_le_sum fun g _ => ?_
    split
    · next h => nlinarith [mul_nonneg (sub_nonneg.mpr (hQ g)) (sub_nonneg.mpr (hl g h))]
    · next h => nlinarith [mul_nonneg (hv g) (sub_nonneg.mpr (hr g h))]
  simp only [sum_sub_distrib, ← mul_sum] at H
  linarith

def subQ (S : Finset T) (g : G) := ∑ x ∈ S, W.w x g
lemma subQ_nn (S : Finset T) (g : G) : 0 ≤ subQ W S g := sum_nonneg fun x _ => W.nn x g
lemma subQ_le (S : Finset T) (g : G) : subQ W S g ≤ W.Q g :=
  sum_le_sum_of_subset_of_nonneg (subset_univ S) fun x _ _ => W.nn x g

lemma support_line {s : Finset G} {c : ℝ}
    (hl : ∀ g ∈ s, rate W D g ≤ c) (hr : ∀ g ∉ s, c ≤ rate W D g)
    (S : Finset T) :
    (∑ g ∈ s, W.Q g)^Fintype.card I +
      c * ((∑ x ∈ S, W.q x) - ∑ g ∈ s, W.Q g) ≤
      (∑ x ∈ S, direct W D x) + refuse W D := by
  have h := cheapest (subQ_nn W S) (subQ_le W S) hl hr
  have eq : ∑ x ∈ S, direct W D x = ∑ g, subQ W S g * rate W D g := by
    simp_rw [factorization]
    rw [sum_comm]
    simp only [subQ, sum_mul]
  have eq2 : ∑ g, subQ W S g = ∑ x ∈ S, W.q x := sum_comm
  rw [eq2] at h
  rw [eq]
  linarith [knot W D s]
