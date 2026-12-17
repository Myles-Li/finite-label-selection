import FiniteLabels.Envelope
import Mathlib.Analysis.Convex.Mul
import Mathlib.Topology.Order.IntermediateValue

open Finset
noncomputable section
namespace FiniteLabels.Grid
variable {m k : ℕ} [NeZero m] (P : Grid m)

def floorCost (k : ℕ) := (P.hi 0)^k

lemma floor_bounds (k : ℕ) : 0 ≤ P.floorCost k ∧ P.floorCost k ≤ 1 := by
  have ⟨a,b,c⟩ := P.bounds 0
  exact ⟨pow_nonneg (a.trans b) _,pow_le_one₀ (a.trans b) c⟩

lemma flat_interp (hk : k ≠ 0) {x t : ℝ} {j : Fin m} (ht : 0 ≤ t) (hu : t ≤ 1)
    (he : x = (1-t)*P.lo j + t*P.hi j) :
    P.floorCost k + envelope P k (P.floorCost k) x = P.chord k j t := by
  have h := (P.floor_bounds k).1
  rw [interpolate P hk h ht hu he,chord]
  split
  · next hj =>
    subst j
    simp [P.first,residualCurve,floorCost,zero_pow hk,show 0 ≤ P.hi 0^k from h]
  · next hj =>
    have ha : P.hi 0 ≤ P.lo j := P.before (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hj))
    have hn := (P.bounds 0).1.trans (P.bounds 0).2.1
    have l : P.floorCost k ≤ P.lo j^k := pow_le_pow_left₀ hn ha k
    have r : P.floorCost k ≤ P.hi j^k := pow_le_pow_left₀ hn (ha.trans (P.bounds j).2.1) k
    rw [residualCurve,residualCurve,max_eq_left (sub_nonneg.mpr l),max_eq_left (sub_nonneg.mpr r)]
    ring

lemma profile_eq (hk : k ≠ 0) {x} (hx : 0 ≤ x) (hu : x ≤ 1) :
    P.profile k x = P.floorCost k + envelope P k (P.floorCost k) x := by
  obtain ⟨j,t,ht,ht',he,hv⟩ := P.witness k hx hu
  exact hv.trans (P.flat_interp hk ht ht' he).symm

lemma at_cell (hk : k ≠ 0) {x t : ℝ} {j : Fin m} (ht : 0 ≤ t) (hu : t ≤ 1)
    (he : x = (1-t)*P.lo j + t*P.hi j) :
    P.profile k x = P.chord k j t := by
  have ⟨a,b,c⟩ := P.bounds j
  have hx : 0 ≤ x := by nlinarith
  have hx1 : x ≤ 1 := by nlinarith
  exact (P.profile_eq hk hx hx1).trans (P.flat_interp hk ht hu he)

lemma at_left (hk : k ≠ 0) : P.profile k 0 = P.floorCost k :=
  (P.at_cell hk (j := 0) (t := 0) le_rfl zero_le_one (by simp [P.first])).trans (by simp [chord,floorCost])

lemma at_right (hk : k ≠ 0) : P.profile k 1 = 1 := by
  have ⟨a,b⟩ := P.floor_bounds k
  rw [P.profile_eq hk zero_le_one le_rfl,envelope_one P hk a b]; ring

lemma monotone_profile (hk : k ≠ 0) : MonotoneOn (P.profile k) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rw [P.profile_eq hk hx.1 hx.2,P.profile_eq hk hy.1 hy.2]
  apply add_le_add_right
  unfold envelope integral
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (P.part_mono j hxy) ?_
  have h := dif_bound P k (P.floorCost k) j
  exact div_nonneg (mul_nonneg ((thin P k _).nn j) (h.1.trans h.2)) (P.nn _)

lemma above (_hk : k ≠ 0) {x} (hx : 0 ≤ x) (hu : x ≤ 1) : x^k ≤ P.profile k x := by
  obtain ⟨j,t,ht,ht',he,hv⟩ := P.witness k hx hu
  rw [hv,chord]
  have ⟨a,b,_⟩ := P.bounds j
  split
  · exact pow_le_pow_left₀ hx (by nlinarith) _
  · rw [he]
    exact (convexOn_pow (𝕜 := ℝ) k).2 (Set.mem_Ici.mpr a) (Set.mem_Ici.mpr (a.trans b))
      (sub_nonneg.mpr ht') ht (sub_add_cancel _ _)

lemma profile_continuous (hk : k ≠ 0) : ContinuousOn (P.profile k) (Set.Icc 0 1) := by
  have hc : Continuous (fun x => P.floorCost k + envelope P k (P.floorCost k) x) := by
    unfold envelope integral
    refine continuous_const.add (continuous_finsetSum univ fun j _ => ?_)
    exact ((continuous_const.min continuous_id).sub (continuous_const.min continuous_id)).mul
      continuous_const
  exact hc.continuousOn.congr fun _ h => P.profile_eq hk h.1 h.2

/-- Collapse ranks below z into the first label without changing m. -/
def cut (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) : Grid m where
  len j := max (P.hi j) z - max (P.lo j) z + (if j = 0 then z else 0)
  nn j := add_nonneg (sub_nonneg.mpr (max_le_max (P.bounds j).2.1 le_rfl))
    (by split <;> simp [hz])
  total := by
    rw [sum_add_distrib,P.telescope_all (fun y => max y z)]
    simp [max_eq_left hz1,max_eq_right hz]

lemma cut_hi {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (j) :
    (P.cut z hz hz1).hi j = max (P.hi j) z := by
  rw [hi]
  simp only [cut,sum_add_distrib]
  rw [P.telescopes (fun y => max y z)]
  simp [max_eq_right hz]

lemma cut_lo {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) {j} (hj : j ≠ 0) :
    (P.cut z hz hz1).lo j = max (P.lo j) z := by
  have h := P.cut_hi hz hz1 j
  rw [join] at h
  simp only [cut,if_neg hj] at h ⊢
  linarith

lemma first_value (hk : k ≠ 0) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ P.hi 0) :
    P.profile k x = (P.hi 0)^k := by
  obtain ⟨t,ht,ht',he⟩ := P.weight (j := 0) (x := x) ⟨by rw [P.first]; exact hx,hu⟩
  rw [P.at_cell hk ht ht' he,chord,if_pos rfl]

lemma decline_first (hk : k ≠ 0) {d x : ℝ} (hd : (P.hi 0)^k ≤ d)
    (hx : 0 ≤ x) (hu : x ≤ P.hi 0) : envelope P k d x = 0 := by
  have hn := (P.floor_bounds k).1.trans hd
  obtain ⟨t,ht,ht',he⟩ := P.weight (j := 0) (x := x) ⟨by rw [P.first]; exact hx,hu⟩
  rw [interpolate P hk hn ht ht' he]
  simp [residualCurve,P.first,zero_pow hk,hn,sub_nonpos.mpr hd]

lemma affine (hk : k ≠ 0) {j : Fin m} (hj : j ≠ 0) {x u t : ℝ}
    (ha : P.lo j ≤ u) (hb : u ≤ P.hi j) (ht : 0 ≤ t) (hu : t ≤ 1)
    (he : x = (1-t)*u + t*P.hi j) :
    P.profile k x = (1-t)*P.profile k u + t*(P.hi j)^k := by
  obtain ⟨s,hs,hs',hf⟩ := P.weight (j := j) (x := u) ⟨ha,hb⟩
  have h : x = (1-((1-t)*s+t))*P.lo j+((1-t)*s+t)*P.hi j := by rw [he,hf]; ring
  have ht0 : 0 ≤ (1-t)*s+t := add_nonneg (mul_nonneg (sub_nonneg.mpr hu) hs) ht
  have ht1 : (1-t)*s+t ≤ 1 := by nlinarith
  rw [P.at_cell hk ht0 ht1 h,P.at_cell hk hs hs' hf,chord,chord,if_neg hj,if_neg hj]
  ring

lemma right_value (hk : k ≠ 0) (j : Fin m) : P.profile k (P.hi j) = P.hi j ^ k := by
  rw [P.at_cell hk (j := j) (x := P.hi j) (t := 1) zero_le_one le_rfl (by ring)]
  simp [chord]

lemma left_value (hk : k ≠ 0) {j : Fin m} (hj : j ≠ 0) :
    P.profile k (P.lo j) = P.lo j ^ k := by
  rw [P.at_cell hk (j := j) (x := P.lo j) (t := 0) le_rfl zero_le_one (by ring)]
  simp [chord,hj]

lemma cut_small (hk : k ≠ 0) {z x} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hx : 0 ≤ x) (h : x ≤ z) :
    envelope (P.cut z hz hz1) k (P.profile k z) x = 0 := by
  apply decline_first _ hk _ hx
  · rw [P.cut_hi]
    exact h.trans (le_max_right _ _)
  · rw [P.cut_hi]
    rcases le_total z (P.hi 0) with hl|hl
    · rw [max_eq_left hl,P.first_value hk hz hl]
    · rw [max_eq_right hl]
      exact P.above hk hz hz1

/-- A cutoff inside a cell is implemented by a moved boundary and a
thinned highest-label rule. No new symbol is needed. -/
lemma cut_large (hk : k ≠ 0) {z x} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hx : x ≤ 1) (h : z ≤ x) :
    envelope (P.cut z hz hz1) k (P.profile k z) x = P.profile k x - P.profile k z := by
  have h0 := hz.trans h
  obtain ⟨j,hl,hr⟩ := P.cover h0 hx
  by_cases hj : j = 0
  · subst j
    have hu := h.trans hr
    rw [P.first_value hk h0 hr,P.first_value hk hz hu,sub_self]
    refine decline_first _ hk ?_ h0 ?_ <;> rw [P.cut_hi,max_eq_left hu]
    exact hr
  let u := max (P.lo j) z
  have le : u ≤ x := max_le hl h
  have hj' : z ≤ P.hi j := h.trans hr
  have hlo := P.cut_lo hz hz1 hj
  have hhi := (P.cut_hi hz hz1 j).trans (max_eq_left hj')
  obtain ⟨t,ht,ht',he⟩ := (P.cut z hz hz1).weight (j := j) (x := x)
    ⟨hlo.trans_le le,hr.trans_eq hhi.symm⟩
  have hd := (pow_nonneg hz k).trans (P.above hk hz hz1)
  rw [interpolate _ hk hd ht ht' he,hlo,hhi]
  rw [hlo,hhi] at he
  have hlv : residualCurve k (P.profile k z) u = P.profile k u - P.profile k z := by
    rcases le_total z (P.lo j) with h1|h1
    · have h2 := P.monotone_profile hk (show z ∈ Set.Icc (0:ℝ) 1 from ⟨hz,hz1⟩)
        ⟨hz.trans h1,hl.trans hx⟩ h1
      rw [P.left_value hk hj] at h2
      rw [show u = P.lo j from max_eq_left h1, P.left_value hk hj,residualCurve,
        max_eq_left (sub_nonneg.mpr h2)]
    · rw [show u = z from max_eq_right h1,sub_self,residualCurve,
        max_eq_right (sub_nonpos.mpr (P.above hk hz hz1))]
  have h2 := P.monotone_profile hk (show z ∈ Set.Icc (0:ℝ) 1 from ⟨hz,hz1⟩)
    ⟨hz.trans hj',(P.bounds j).2.2⟩ hj'
  rw [P.right_value hk] at h2
  change (1-t)*residualCurve k (P.profile k z) u + _ = _
  rw [hlv,residualCurve,max_eq_left (sub_nonneg.mpr h2),
    P.affine hk hj (le_max_left _ _) (le.trans hr) ht ht' he]
  unfold u
  ring
