import FiniteLabels.Flat
import FiniteLabels.Lower
open Finset
noncomputable section
namespace FiniteLabels

variable {T I Ω : Type} [Fintype T] [Fintype I] [DecidableEq I] [Fintype Ω]
variable {k m : ℕ} [NeZero m] (L : Lottery Ω) (P : Ω → Grid m) (q p : Lottery T)

def avg (k : ℕ) (x : ℝ) := ∑ o, L.w o * (P o).profile k x
def gap (k : ℕ) (S : Finset T) := avg L P k (∑ i ∈ S, q.w i) - ∑ i ∈ S, p.w i

def budget (k : ℕ) :=
  univ.sup' (univ_nonempty : (univ : Finset (Finset T)).Nonempty) (gap L P q p k)

lemma budget_le {b : ℝ} : budget L P q p k ≤ b ↔ ∀ S, gap L P q p k S ≤ b := by
  simp [budget,Finset.sup'_le_iff]

lemma budget_ge (k : ℕ) (S) : gap L P q p k S ≤ budget L P q p k :=
  (budget_le L P q p).mp le_rfl S

lemma avg_right (hk : k ≠ 0) : avg L P k 1 = 1 := by
  simp [avg,Grid.at_right _ hk,L.mass]

lemma avg_mono (hk : k ≠ 0) : MonotoneOn (avg L P k) (Set.Icc 0 1) := by
  intro x hx y hy h
  exact sum_le_sum fun o _ => mul_le_mul_of_nonneg_left
    ((P o).monotone_profile hk hx hy h) (L.nn _)

lemma subset_range (S : Finset T) : (∑ i ∈ S, q.w i) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sum_nonneg fun i _ => q.nn i,
   (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => q.nn i)).trans_eq q.mass⟩

lemma cutoff (hk : k ≠ 0) : ∃ z ∈ Set.Icc (0:ℝ) 1, avg L P k z = budget L P q p k := by
  have hc : ContinuousOn (avg L P k) (Set.Icc 0 1) :=
    continuousOn_finsetSum _ (fun o _ => continuousOn_const.mul ((P o).profile_continuous hk))
  apply intermediate_value_Icc zero_le_one hc
  refine ⟨by simpa [gap] using budget_ge L P q p k ∅, (budget_le _ _ _ _).mpr ?_⟩
  intro S
  exact (sub_le_self _ (sum_nonneg fun i _ => p.nn i)).trans
    (avg_mono L P hk (subset_range q S) ⟨zero_le_one,le_rfl⟩ (subset_range q S).2)

variable [Nonempty I]

/-- The constructive direction of Theorem 2. The same seed law is used
throughout and every output coordinate has the required marginal. -/
theorem achieve :
    ∃ U : Protocol Ω T I m q.w, U.coin = L ∧ U.out = p.w ∧
      1-U.accept = budget L P q p (Fintype.card I) := by
  let k := Fintype.card I
  have hk : k ≠ 0 := Fintype.card_pos.ne'
  obtain ⟨z,⟨hz,hz'⟩,hb⟩ := cutoff L P q p hk
  apply (attainable L q p _).mpr
  refine ⟨fun o => (P o).cut z hz hz',fun o => (P o).profile k z,?_,hb,?_⟩
  · intro o
    refine ⟨(pow_nonneg hz k).trans ((P o).above hk hz hz'),?_⟩
    exact ((P o).monotone_profile hk ⟨hz,hz'⟩ ⟨zero_le_one,le_rfl⟩ hz').trans_eq
      ((P o).at_right hk)
  intro S
  have ⟨h0,h1⟩ := subset_range q S
  rcases le_total (∑ i ∈ S, q.w i) z with h|h
  · have e (o) := (P o).cut_small hk hz hz' h0 h
    dsimp [k] at e ⊢
    simp only [e,mul_zero,sum_const_zero]
    exact sum_nonneg fun i _ => p.nn i
  · have hcap := budget_ge L P q p k S
    unfold gap at hcap
    rw [← hb] at hcap
    have e (o) := (P o).cut_large hk hz hz' h1 h
    dsimp [k] at e ⊢
    simp only [e,mul_sub,sum_sub_distrib]
    exact sub_le_comm.mp hcap

omit [Nonempty I] in
theorem excluded_converse {i : T} (hq : 0 < q.w i) (hp : p.w i = 0)
    (U : Protocol Ω T I m q.w) (valid : U.out = p.w) :
    budget U.coin U.grids q p (Fintype.card I) ≤ 1-U.accept := by
  rw [budget_le]
  intro S
  have ⟨h0,h1⟩ := subset_range q S
  have h := U.necessary_avg hq (valid ▸ hp) S h0 h1 le_rfl
  rw [valid] at h
  unfold gap avg
  linarith [U.total]

/-- Transfer without any appeal to an optimal flow. F can be any
full-information selector, including one with optimal hit probability. -/
theorem upper_transfer [DecidableEq T] {b : ℝ}
    (bound : ∀ x ∈ Set.Icc (0:ℝ) 1, avg L P (Fintype.card I) x - x^Fintype.card I ≤ b)
    (F : Full T I) (valid : F.out q.w = p.w) :
    ∃ U : Protocol Ω T I m q.w, U.coin = L ∧ U.out = p.w ∧
      F.hit q.w - U.accept ≤ b ∧ F.hit q.w - U.hit ≤ b := by
  obtain ⟨U,hL,hp,hA⟩ := achieve L P q p (I := I)
  have h : budget L P q p (Fintype.card I) ≤ 1 - F.hit q.w + b := by
    rw [budget_le]
    intro S
    have hc := F.cut _ q.nn q.mass S
    rw [valid] at hc
    unfold gap
    linarith [bound _ (subset_range q S)]
  exact ⟨U,hL,hp,by linarith,by linarith [U.accept_le_hit]⟩
