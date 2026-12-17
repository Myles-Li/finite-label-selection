import FiniteLabels.Tilt
import FiniteLabels.GroupCuts

noncomputable section
open Finset
open scoped Classical
namespace FiniteLabels.Successive
open Transport

variable {T : Type} [Fintype T] [DecidableEq T] {Y : Type} [Fintype Y] [DecidableEq Y]

def weighted (D : Three Y → ℝ) (w : Y → ℝ) (a : Three Y) :=
  D a * ∏ i, w (a i)

def countLight (a : Three (Option T)) := (univ.filter fun i => a i = none).card

def poly (D : Three (Option T) → ℝ) (w : Option T → ℝ) (z : ℝ) :=
  ∑ a, weighted D w a * z ^ countLight a

omit [DecidableEq T] in
lemma poly_eq (D : Three (Option T) → ℝ) (w : Option T → ℝ) (z : ℝ) :
    poly D w z =
      ∑ a : Three (Option T), D a *
        ∏ i, (w (a i) * (if a i = none then z else 1)) := by
  unfold poly weighted countLight
  simp only [prod_mul_distrib,← prod_filter,prod_const,mul_assoc]

lemma confined_eq {X : Type} [Fintype X] [DecidableEq X]
    (μ : Lottery (Three X)) (D : Three (Option T) → ℝ) (b : X → Option T) (q : X → ℝ)
    (he : ∀ v, μ.w v = D (b ∘ v) * ∏ i, q (v i))
    (S : Finset X) (w : Option T → ℝ) (z : ℝ)
    (hw : ∀ y, ∑ i ∈ S, (if b i = y then q i else 0) = w y*(if y = none then z else 1)) :
    confined μ members S = poly D w z := by
  let q' (i) := if i ∈ S then q i else 0
  have h (y) : ∑ i, (if b i = y then q' i else 0) = w y*(if y = none then z else 1) := by
    rw [← hw,← inter_univ S,inter_comm,← sum_ite_mem]
    refine sum_congr rfl fun i _ => ?_
    unfold q'
    split_ifs <;> rfl
  rw [poly_eq]
  simp_rw [← h]
  refine Eq.trans ?_ (collapse D b q')
  refine sum_congr rfl fun v _ => ?_
  split
  · next hs =>
    have hi (i) := hs ((mem_members v (v i)).mpr ⟨i,rfl⟩)
    simp [he,q',hi]
  · next hs =>
    obtain ⟨x,hx,hx'⟩ := not_subset.mp hs
    obtain ⟨i,rfl⟩ := (mem_members v x).mp hx
    rw [prod_eq_zero (mem_univ i) (show q' (v i) = 0 from if_neg hx'),mul_zero]

lemma power_plane {j : ℕ} (hj : j ≤ 3) {x : ℝ} (hx : x ∈ UnitI) :
    ∃ t ∈ Set.Icc (0:ℝ) 3, Supports (fun z => z^j) x t := by
  have h := hx.1
  have h' := hx.2
  interval_cases j
  · exact ⟨0,⟨le_rfl,by norm_num⟩,fun y _ => by simp⟩
  · exact ⟨1,⟨zero_le_one,by norm_num⟩,fun y _ => by simp⟩
  · exact ⟨2*x,⟨by linarith,by linarith⟩,fun y _ => by nlinarith [sq_nonneg (y-x)]⟩
  · refine ⟨3*x^2,⟨by positivity,by nlinarith⟩,fun y hy => ?_⟩
    linarith only [mul_nonneg (sq_nonneg (y-x)) (by linarith [hy.1] : 0 ≤ y+2*x)]

omit [DecidableEq T] in
lemma poly_plane (D : Three (Option T) → ℝ) (w : Option T → ℝ)
    (hn : ∀ a, 0 ≤ weighted D w a) (ht : (∑ a, weighted D w a) ≤ 1) (x) (hx : x ∈ UnitI) :
    ∃ t ∈ Set.Icc (0:ℝ) 3, Supports (poly D w) x t := by
  have h (a : Three (Option T)) : countLight a ≤ 3 := by
    unfold countLight
    exact (card_filter_le _ _).trans (by simp)
  choose r hr hs using fun a => power_plane (h a) hx
  refine ⟨∑ a, weighted D w a*r a,⟨sum_nonneg fun a _ => mul_nonneg (hn a) (hr a).1,?_⟩,?_⟩
  · refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hr a).2 (hn a)).trans ?_
    rw [← sum_mul];linarith
  · intro y hy
    unfold poly
    rw [sum_mul,← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    rw [mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left (hs a _ hy) (hn a)
