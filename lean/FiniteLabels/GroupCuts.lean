import FiniteLabels.Rounding

noncomputable section
open Finset
namespace FiniteLabels.Successive

variable {U : Curve} {n : ℕ} [NeZero n] (c : Chain U n)
  {T : Type} [Fintype T] {d : ℝ}

def price (n : ℕ) : ℝ := 3/(4*(n:ℝ)^2)

lemma width {x y : ℝ} (hx : 0 ≤ x) (h : price n < x*y) :
    1/(n:ℝ) < x/3 + y := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hy : 0 ≤ y := le_of_not_gt fun h' =>
    (mul_nonpos_of_nonneg_of_nonpos hx h'.le).not_gt
      (lt_trans (by unfold price;positivity) h)
  have eq : price n = (3/4)*(1/(n:ℝ))^2 := by unfold price;ring
  rw [eq] at h
  by_contra! bad
  have hh := pow_le_pow_left₀ (by positivity) bad 2
  nlinarith [sq_nonneg (x/3-y)]

lemma Chain.certificate {z b : ℝ} (hz : z ∈ UnitI)
    (hh : ∀ j, U.K (c.p j).x + (c.p j).t*(z-(c.p j).x) - b ≤ d) :
    U.K z - b ≤ d + price n := by
  obtain ⟨s,hs,h⟩ := U.plane _ hz
  obtain ⟨i,ha,hb⟩ := c.locate hs
  by_contra! bad
  have aux (j) : price n < (s-(c.p j).t)*(z-(c.p j).x) := by
    linarith only [h _ (c.p j).dom,hh j,bad]
  have l := width (sub_nonneg.mpr ha) (aux i.castSucc)
  have r := width (n := n) (sub_nonneg.mpr hb)
    (y := (c.p i.succ).x-z) (by linarith only [aux i.succ])
  have e := c.step i
  have he : 2/(n:ℝ) = 1/(n:ℝ)+1/(n:ℝ) := by ring
  linarith

lemma hinge_bound (w p : T → ℝ)
    (hcut : ∀ S : Finset T, U.K (∑ i ∈ S, w i) - (∑ i ∈ S, p i) ≤ d)
    (hr : ∀ S : Finset T, (∑ i ∈ S, w i) ∈ UnitI) (a : Knot U) :
    U.K a.x - a.t*a.x + (∑ i, hinge a.t (w i) (p i)) ≤ d := by
  classical
  let S := univ.filter fun i => 0 ≤ a.t*w i-p i
  have he : ∑ i, hinge a.t (w i) (p i) = a.t*(∑ i ∈ S, w i) - ∑ i ∈ S, p i := by
    rw [mul_sum,← sum_sub_distrib,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    unfold hinge
    split
    · exact max_eq_left (by assumption)
    · exact max_eq_right (le_of_not_ge (by assumption))
  rw [he]
  linarith [a.line _ (hr S),hcut S]

/-- For all heavy subsets simultaneously if K is their upper envelope.
The table entries are joint label and token masses. -/
theorem compress (w p : T → ℝ) (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i)
    (hw1 : ∑ i, w i ≤ 1)
    (hcut : ∀ S : Finset T, U.K (∑ i ∈ S, w i) - (∑ i ∈ S, p i) ≤ d) :
    ∃ f : T → Fin (n+1) → ℝ, (∀ i j, 0 ≤ f i j) ∧ (∀ i, ∑ j, f i j = w i) ∧
      (∀ i, (∑ j, f i j*(c.p j).t) ≤ p i) ∧
      ∀ S : Finset (Fin (n+1)), U.K (∑ j ∈ S, ∑ i, f i j) -
        (∑ j ∈ S, (∑ i, f i j)*(c.p j).t) ≤ d + price n := by
  classical
  choose f hf hm hc he using fun i => split_row c (hw i) (hp i)
  refine ⟨f,hf,hm,hc,fun S => ?_⟩
  have hn (j) : 0 ≤ ∑ i, f i j := sum_nonneg fun i _ => hf i j
  have hs : (∑ j, ∑ i, f i j) ≤ 1 := by rw [sum_comm];simpa only [hm] using hw1
  have hr (A : Finset T) : (∑ i ∈ A, w i) ∈ UnitI :=
    ⟨sum_nonneg fun i _ => hw i,
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hw i)).trans hw1⟩
  apply c.certificate ⟨sum_nonneg fun j _ => hn j,
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun j _ _ => hn j)).trans hs⟩
  intro j
  have h := hinge_bound w p hcut hr (c.p j)
  simp_rw [← fun i => he i j] at h
  rw [sum_comm] at h
  simp_rw [← sum_mul] at h
  have aux : (∑ k ∈ S, (∑ i, f i k)*((c.p j).t-(c.p k).t)) ≤
      ∑ k, (∑ i, f i k)*max ((c.p j).t-(c.p k).t) 0 := by
    exact (sum_le_sum (s := S) fun k _ =>
      mul_le_mul_of_nonneg_left (le_max_left _ 0) (hn k)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ =>
        mul_nonneg (hn k) (le_max_right _ _))
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at aux
  linarith only [h,aux]
