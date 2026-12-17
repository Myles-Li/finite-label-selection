import FiniteLabels.Intervals

noncomputable section
open Finset
namespace FiniteLabels

variable {m : ℕ} {I T : Type} [Fintype T] [Fintype I] [DecidableEq I] [Nonempty I]

def winner (z : I → Fin m) : I :=
  (exists_max_image univ z univ_nonempty).choose
omit [DecidableEq I] in
lemma winner_ge (z : I → Fin m) (j : I) : z j ≤ z (winner z) :=
  (exists_max_image univ z univ_nonempty).choose_spec.2 j (mem_univ j)

structure Thinning (m : ℕ) where
  keep : Fin m → ℝ
  nn : ∀ j, 0 ≤ keep j
  le : ∀ j, keep j ≤ 1

def highest (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (H : Thinning m) (r : Lottery T) : Action T (Fin m) I where
  pick z j := if winner z = j then H.keep (z (winner z)) else 0
  fresh z x := (1-H.keep (z (winner z))) * r.w x
  nn z j := by split; exact H.nn _; exact le_rfl
  fnn z x := mul_nonneg (sub_nonneg.mpr (H.le _)) (r.nn x)
  total z := by simp [← mul_sum,r.mass]

variable (W : Joint T (Fin m)) (P : Grid m) (H : Thinning m) (r : Lottery T)

open scoped Classical in
lemma winner_cdf (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    {s : Finset (Fin m)} (hs : ∀ i j, i ≤ j → j ∈ s → i ∈ s) :
    (∑ z : I → Fin m, if z (winner z) ∈ s then seen W z else 0) =
       (∑ g ∈ s, W.Q g)^Fintype.card I := by
  rw [← all_inside]
  refine sum_congr rfl fun z _ => ?_
  have h : z (winner z) ∈ s ↔ ∀ j, z j ∈ s :=
    ⟨fun h j => hs _ _ (winner_ge z j) h,fun h => h _⟩
  by_cases ha : ∀ j, z j ∈ s
  · rw [if_pos (h.mpr ha), if_pos ha]
  · rw [if_neg (mt h.mp ha),if_neg ha]

def increment (k : ℕ) (P : Grid m) (j) := (P.hi j)^k - (P.lo j)^k

lemma win_mass (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (hm : W.Q = P.len) (g : Fin m) :
    (∑ z : I → Fin m, if z (winner z) = g then seen W z else 0) =
      increment (Fintype.card I) P g := by
  have h := winner_cdf W I (s := Iic g) (fun _ _ hij hj => mem_Iic.mpr (hij.trans (mem_Iic.mp hj)))
  have l := winner_cdf W I (s := Iio g) (fun _ _ hij hj => mem_Iio.mpr (hij.trans_lt (mem_Iio.mp hj)))
  rw [hm] at h l
  rw [increment,Grid.hi,Grid.lo,← h,← l,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  simp only [mem_Iic,mem_Iio]
  rcases lt_trichotomy (z (winner z)) g with a|a|a
  · simp [a.ne,a.le,a]
  · simp [a]
  · simp [a.ne',a.not_ge,a.not_gt]

lemma highest_rate (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (hm : W.Q = P.len) (g : Fin m) :
    P.len g * rate W (highest I H r) g =
      H.keep g * increment (Fintype.card I) P g := by
  have h := picked_inside W (highest I H r) {g}
  rw [sum_singleton,hm] at h
  rw [h,← win_mass W P I hm,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single_of_mem (winner z) (mem_univ _)]
  · by_cases hz : z (winner z) = g <;> simp [highest,hz,mul_comm]
  · intro i _ hi; simp [highest,Ne.symm hi]

def slopes (k : ℕ) (P : Grid m) (H : Thinning m) (g) :=
  H.keep g * increment k P g / P.len g

lemma length_slope (k : ℕ) (g : Fin m) :
    P.len g * slopes k P H g = H.keep g * increment k P g := by
  by_cases h : P.len g = 0
  · simp [h,increment,P.join]
  exact mul_div_cancel₀ _ h

theorem direct_formula (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (hm : W.Q = P.len) (i) :
    direct W (highest I H r) i = ∑ g, W.w i g * slopes (Fintype.card I) P H g := by
  rw [factorization]
  refine sum_congr rfl fun g _ => ?_
  by_cases h : P.len g = 0
  · have hsum : ∑ x, W.w x g = 0 := (congrFun hm g).trans h
    have hz := (sum_eq_zero_iff_of_nonneg (fun x _ => W.nn x g)).mp hsum i (mem_univ i)
    simp [hz]
  · have he := (highest_rate W P H r I hm g).trans (length_slope P H _ g).symm
    rw [mul_left_cancel₀ h he]

lemma fresh_formula (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (x) :
    fallback W (highest I H r) x = refuse W (highest I H r) * r.w x := by
  unfold fallback refuse
  simp only [highest, ← mul_sum, r.mass, mul_one,sum_mul,mul_assoc]
