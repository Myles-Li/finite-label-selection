import FiniteLabels.Cuts
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fin.Tuple.Sort

noncomputable section
open Finset
namespace FiniteLabels

/-- Ordered cell lengths. Empty cells are kept. -/
structure Grid (m : ℕ) where
  len : Fin m → ℝ
  nn : ∀ j, 0 ≤ len j
  total : ∑ j, len j = 1

namespace Grid
variable {m : ℕ} [NeZero m] (P : Grid m)

def lo (j : Fin m) := ∑ i ∈ Iio j, P.len i
def hi (j : Fin m) := ∑ i ∈ Iic j, P.len i

omit [NeZero m] in
lemma join (j : Fin m) : P.hi j = P.lo j + P.len j := by
  unfold hi lo
  rw [← Iio_insert, sum_insert (by simp), add_comm]

omit [NeZero m] in
lemma before {i j : Fin m} (h : i < j) : P.hi i ≤ P.lo j := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => P.nn a)
  exact fun a ha => mem_Iio.mpr (lt_of_le_of_lt (mem_Iic.mp ha) h)

omit [NeZero m] in
lemma bounds (j : Fin m) : 0 ≤ P.lo j ∧ P.lo j ≤ P.hi j ∧ P.hi j ≤ 1 := by
  refine ⟨sum_nonneg fun i _ => P.nn i, ?_, ?_⟩
  · rw [P.join]
    exact le_add_of_nonneg_right (P.nn j)
  · rw [← P.total]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => P.nn i

lemma first : P.lo 0 = 0 := by
  change ∑ i ∈ Iio (⊥ : Fin m), P.len i = 0
  simp

lemma cover {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∃ j, P.lo j ≤ x ∧ x ≤ P.hi j := by
  let s := univ.filter fun j => x ≤ P.hi j
  have hn : s.Nonempty := ⟨⊤,mem_filter.mpr ⟨mem_univ _,by simpa [hi,P.total] using h1⟩⟩
  let j := s.min' hn
  refine ⟨j,?_,(mem_filter.mp (s.min'_mem hn)).2⟩
  by_cases h : (Iio j).Nonempty
  · let i := (Iio j).max' h
    have hij : i < j := mem_Iio.mp ((Iio j).max'_mem h)
    have hlt : P.hi i < x := lt_of_not_ge fun g =>
      (not_le_of_gt hij) (s.min'_le i (mem_filter.mpr ⟨mem_univ _,g⟩))
    have he : Iio j = Iic i := by
      ext a
      exact ⟨fun ha => mem_Iic.mpr (le_max' _ _ ha),
        fun ha => mem_Iio.mpr ((mem_Iic.mp ha).trans_lt hij)⟩
    unfold lo
    rw [he]
    exact hlt.le
  · simp [lo,not_nonempty_iff_eq_empty.mp h,h0]

/- Interpolation weight in a cell, with the left endpoint used on a collapsed cell. -/
omit [NeZero m] in
lemma weight {x : ℝ} {j : Fin m} (h : P.lo j ≤ x ∧ x ≤ P.hi j) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1-t) * P.lo j + t * P.hi j := by
  rcases (P.bounds j).2.1.eq_or_lt with he|hl
  · exact ⟨0,le_rfl,zero_le_one,by simpa using le_antisymm (h.2.trans_eq he.symm) h.1⟩
  refine ⟨(x-P.lo j)/(P.hi j-P.lo j), div_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr hl.le),
    (div_le_one (sub_pos.mpr hl)).mpr (sub_le_sub_right h.2 _),?_⟩
  have hne := (sub_pos.mpr hl).ne'
  field_simp
  ring

def chord (k : ℕ) (j : Fin m) (t : ℝ) :=
  if j = 0 then (P.hi j)^k else (1-t)*(P.lo j)^k+t*(P.hi j)^k

def profile (k : ℕ) (x : ℝ) : ℝ :=
  if h : 0 ≤ x ∧ x ≤ 1 then
    let c := P.cover h.1 h.2
    P.chord k c.choose (P.weight c.choose_spec).choose
  else 0

lemma witness (k : ℕ) {x} (hx : 0 ≤ x) (hu : x ≤ 1) :
    ∃ j t, 0 ≤ t ∧ t ≤ 1 ∧ x = (1-t)*P.lo j + t*P.hi j ∧
      P.profile k x = P.chord k j t := by
  let c := P.cover hx hu
  let h := P.weight c.choose_spec
  exact ⟨c.choose,h.choose,h.choose_spec.1,h.choose_spec.2.1,h.choose_spec.2.2,
    by rw [profile,dif_pos ⟨hx,hu⟩]⟩
end Grid

variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq I]
variable {m : ℕ} [NeZero m] (W : Joint T (Fin m)) (D : Action T (Fin m) I)

def ranked : Equiv.Perm (Fin m) := Tuple.sort (rate W D)
def induced : Grid m where
  len i := W.Q (ranked W D i)
  nn _ := W.Qnn _
  total := (Equiv.sum_comp (ranked W D) W.Q).trans W.Qsum

omit [NeZero m] in
lemma end_lines (j : Fin m) (S : Finset T) :
    let P := induced W D
    let c := rate W D (ranked W D j)
    let q := ∑ x ∈ S, W.q x
    let b := (∑ x ∈ S, direct W D x) + refuse W D
    (P.lo j)^Fintype.card I + c*(q-P.lo j) ≤ b ∧
    (P.hi j)^Fintype.card I + c*(q-P.hi j) ≤ b := by
  let e := ranked W D
  have hm : Monotone (rate W D ∘ e) := Tuple.monotone_sort _
  have aux (s : Finset (Fin m)) (hl : ∀ i ∈ s, i ≤ j) (hr : ∀ i ∉ s, j ≤ i) :=
    support_line W D (s := s.image e) (c := rate W D (e j))
      (fun g hg => by
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
        exact hm (hl i hi))
      (fun g hg => by
        obtain ⟨i,rfl⟩ := e.surjective g
        exact hm (hr i (fun hi => hg (mem_image_of_mem _ hi)))) S
  have low := aux (Iio j) (fun _ h => (mem_Iio.mp h).le) (fun _ h => le_of_not_gt (mt mem_Iio.mpr h))
  have high := aux (Iic j) (fun _ h => mem_Iic.mp h) (fun _ h => (lt_of_not_ge (mt mem_Iic.mpr h)).le)
  rw [sum_image e.injective.injOn] at low high
  exact ⟨low,high⟩

lemma zero_first {x : T} (hp : 0 < W.q x) (hx : direct W D x = 0) :
    rate W D (ranked W D 0) = 0 := by
  obtain ⟨g,_,hg⟩ := (sum_pos_iff_of_nonneg (s := univ) (f := W.w x)
    (fun g _ => W.nn x g)).mp hp
  have he := rate_zero W D hx hg
  obtain ⟨i,rfl⟩ := (ranked W D).surjective g
  have hm : Monotone (rate W D ∘ ranked W D) := Tuple.monotone_sort _
  exact le_antisymm ((hm (Fin.zero_le i)).trans_eq he) (rate_nn W D _)

/-- Necessity in Theorem 2, strengthened to every real test mass below q(S).
The same induced partition works for all subsets at once. -/
theorem necessary {i : T} (hp : 0 < W.q i) (hi : direct W D i = 0)
    (S : Finset T) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (hS : x ≤ ∑ y ∈ S, W.q y) :
    (induced W D).profile (Fintype.card I) x ≤
      (∑ y ∈ S, direct W D y) + refuse W D := by
  let P := induced W D
  obtain ⟨j,t,ht,ht',he,hv⟩ := P.witness (Fintype.card I) hx hu
  obtain ⟨hL,hR⟩ := end_lines W D j S
  rw [hv,Grid.chord]
  split
  · next hz =>
    subst j
    rw [zero_first W D hp hi,zero_mul,add_zero] at hR
    exact hR
  · have hc := mul_nonneg (rate_nn W D (ranked W D j)) (sub_nonneg.mpr hS)
    rw [he] at hc
    unfold P at *
    nlinarith only [mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left hR ht, hc]
