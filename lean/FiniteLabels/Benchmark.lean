import FiniteLabels.Mixture
import Mathlib.Algebra.Order.Archimedean.Real.Basic
noncomputable section
open Finset
namespace FiniteLabels
variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq I]
/-- A full-information selector observes every token. -/
structure Full (T I : Type) [Fintype T] where
  y : (I → T) → T → ℝ
  nn : ∀ xs i, 0 ≤ y xs i
  law : ∀ xs, ∑ i, y xs i = 1

def prob (q : T → ℝ) (xs : I → T) := ∏ j, q (xs j)
lemma prob_sum (q : T → ℝ) (hq : ∑ i, q i = 1) : ∑ xs : I → T, prob q xs = 1 := by
  unfold prob
  rw [← Fintype.prod_sum (κ := fun _ : I => T) (fun _ i => q i)]
  simp [hq]

open scoped Classical in
lemma all_prob (q : T → ℝ) (S : Finset T) :
    (∑ xs : I → T, if ∀ j, xs j ∈ S then prob q xs else 0) = (∑ i ∈ S, q i)^Fintype.card I := by
  let f (_ : I) (i : T) := if i ∈ S then q i else 0
  have h (j : I) : ∑ i, f j i = ∑ i ∈ S, q i := by simp [f]
  calc
    _ = ∑ xs : I → T, ∏ j, f j (xs j) := by
      refine sum_congr rfl fun xs _ => ?_
      split
      · next ha => exact prod_congr rfl fun j _ => (if_pos (ha j)).symm
      · next ha =>
        obtain ⟨j,hj⟩ := not_forall.mp ha
        exact (prod_eq_zero (mem_univ j) (if_neg hj)).symm
    _ = _ := by rw [← Fintype.prod_sum f]; simp [h]

namespace Full
variable (F : Full T I) (q : T → ℝ)

def out (i : T) := ∑ xs, prob q xs * F.y xs i
def hit [DecidableEq T] := ∑ xs, prob q xs * ∑ i, if ∃ j, xs j = i then F.y xs i else 0

lemma outSum (S : Finset T) : ∑ i ∈ S, F.out q i =
    ∑ xs, prob q xs * ∑ i ∈ S, F.y xs i := by
  unfold out
  rw [sum_comm]
  simp_rw [mul_sum]

lemma total (hq : ∑ i, q i = 1) : ∑ i, F.out q i = 1 := by
  rw [F.outSum]
  simp [F.law,prob_sum q hq]

/-- All lists inside S must either miss or consume target mass in S. -/
lemma cut [DecidableEq T] (hn : ∀ i, 0 ≤ q i) (hq : ∑ i, q i = 1) (S : Finset T) :
    F.hit q + (∑ i ∈ S, q i)^Fintype.card I ≤ 1 + ∑ i ∈ S, F.out q i := by
  classical
  rw [← all_prob (I := I), F.outSum, ← prob_sum (I := I) q hq, hit,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun xs _ => ?_
  have h : 0 ≤ prob q xs := prod_nonneg fun i _ => hn _
  split
  · next hall =>
    rw [add_comm, ← sum_filter]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg
        (fun i hi => by
          obtain ⟨j,rfl⟩ := (mem_filter.mp hi).2
          exact hall j)
        (fun i _ _ => F.nn _ _)) h) _
  · rw [add_zero, ← sum_filter]
    have hsum : ∑ i ∈ univ.filter (fun i => ∃ j, xs j = i), F.y xs i ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => F.nn _ _)).trans_eq (F.law _)
    exact (mul_le_of_le_one_right h hsum).trans
      (le_add_of_nonneg_right (mul_nonneg h (sum_nonneg fun i _ => F.nn _ _)))

end Full

namespace Hard
variable {n : ℕ} [NeZero n] [Nonempty I]

def uniform (n : ℕ) (_ : Fin n) : ℝ := 1 / (n : ℝ)

omit [NeZero n] in
lemma uniform_nn (i : Fin n) : 0 ≤ uniform n i := by unfold uniform; positivity

lemma uniform_mass : ∑ i, uniform n i = 1 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  simp [uniform,hn]

omit [DecidableEq I] in
def maximum (xs : I → Fin n) : Fin n := (univ.image xs).max' (univ_nonempty.image xs)

def chosen (xs : I → Fin n) : Fin n := if maximum xs = 0 then ⊤ else maximum xs

omit [DecidableEq I] in
lemma le_chosen (xs : I → Fin n) (j : I) : xs j ≤ chosen xs := by
  unfold chosen
  split
  · exact le_top
  · exact le_max' _ _ (mem_image_of_mem _ (mem_univ j))

def best (n : ℕ) (I : Type) [NeZero n] [Nonempty I] [Fintype I] : Full (Fin n) I where
  y xs i := if chosen xs = i then 1 else 0
  nn xs i := by split <;> simp
  law xs := by simp

def target (n : ℕ) (I : Type) [NeZero n] [Nonempty I] [Fintype I] [DecidableEq I] :=
  (best n I).out (uniform n)

omit [DecidableEq I] in
lemma not_zero (hn : 2 ≤ n) : (⊤ : Fin n) ≠ 0 := by
  intro h
  let a : Fin n := ⟨1,by omega⟩
  have hle : a ≤ 0 := h ▸ (le_top : a ≤ ⊤)
  change 1 ≤ 0 at hle
  omega

lemma zero_target (hn : 2 ≤ n) : target n I 0 = 0 := by
  have h (xs : I → Fin n) : chosen xs ≠ 0 := by
    unfold chosen
    split
    · exact not_zero hn
    · assumption
  simp [target,Full.out,best,h]

lemma initial (S : Finset (Fin n)) (hS : ∀ a b, a ≤ b → b ∈ S → a ∈ S) :
    (∑ i ∈ S, target n I i) ≤ (∑ i ∈ S, uniform n i)^Fintype.card I := by
  classical
  unfold target
  rw [Full.outSum, ← all_prob (I := I)]
  refine sum_le_sum fun xs _ => ?_
  have hn : 0 ≤ prob (uniform n) xs := prod_nonneg fun _ _ => uniform_nn _
  by_cases hc : chosen xs ∈ S
  · have hs (j) := hS _ _ (le_chosen xs j) hc
    simp [best,hc,hs]
  · simp [best,hc]
    split <;> simp [hn]

lemma hit_exact (hn : 2 ≤ n) :
    (best n I).hit (uniform n) = 1 - (1 / (n:ℝ))^Fintype.card I := by
  classical
  have upper := Full.cut (best n I) _ uniform_nn uniform_mass {0}
  have u : (best n I).out (uniform n) 0 = 0 := zero_target hn
  simp only [sum_singleton,u,add_zero,uniform] at upper
  refine le_antisymm (by linarith) ?_
  rw [sub_le_iff_le_add]
  conv_lhs => rw [← prob_sum (I := I) (uniform n) uniform_mass]
  have hq : (1 / (n:ℝ)) = ∑ i ∈ ({0} : Finset (Fin n)), uniform n i := by simp [uniform]
  rw [hq, ← all_prob (I := I), Full.hit, ← sum_add_distrib]
  refine sum_le_sum fun xs _ => ?_
  by_cases hz : maximum xs = 0
  · have ha (j) : xs j = 0 := by
      have hh : xs j ≤ maximum xs := le_max' _ _ (mem_image_of_mem _ (mem_univ j))
      exact le_bot_iff.mp (hh.trans_eq hz)
    rw [if_pos (by simpa using ha)]
    exact le_add_of_nonneg_left (mul_nonneg (prod_nonneg fun _ _ => uniform_nn _)
      (sum_nonneg (fun i _ => by split; exact (best n I).nn _ _; exact le_rfl)))
  · have hc : chosen xs ∈ univ.image xs := by
      rw [chosen,if_neg hz]
      exact max'_mem _ _
    obtain ⟨j,_,hj⟩ := mem_image.mp hc
    have help : ∑ i, (if ∃ j, xs j = i then (best n I).y xs i else 0) = 1 := by
      rw [← sum_filter]
      simp [best,show ∃ j, xs j = chosen xs from ⟨j,hj⟩]
    rw [help,mul_one]
    apply le_add_of_nonneg_right
    split
    · exact prod_nonneg fun _ _ => uniform_nn _
    · exact le_rfl
