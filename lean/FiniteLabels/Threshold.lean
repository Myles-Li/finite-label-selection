import FiniteLabels.RealScale
import FiniteLabels.FiniteGame
noncomputable section
open Set MeasureTheory
namespace FiniteLabels

namespace Peak
variable {m n : ℕ} {s : ℝ}
def toss (t : ℝ) (ht : 0 < t) (hu : t < 1) : Lottery (Fin 2) where
  w := ![1-t,t]
  nn i := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact sub_nonneg.mpr hu.le
    · exact ht.le
  mass := by simp [Fin.sum_univ_succ]

/-- A two-point strategy beats the optimal fixed value by a positive
uniform margin. Compactness turns the pointwise inequality into a gap. -/
theorem two_choices (hn : 1 ≤ n) (hm : 2 ≤ m)
    (hf : Game (loss (m := m+1) (n+1)) s) :
    ∃ a : FiniteRule 2 (m+1), ∃ r < s, ∀ x ∈ UnitI, finiteRisk (n+1) a x ≤ r := by
  obtain ⟨c,hc,t,f,g,⟨F⟩,⟨G⟩,ht,hu,h⟩ := build hn m hm
  have hb := fixed_barrier hc hf
  obtain ⟨p,hp⟩ := F.normalize
  obtain ⟨q,hq⟩ := G.normalize
  let L := toss t ht hu
  let a : FiniteRule 2 (m+1) := (⟨L.w,L.nn,L.mass⟩,![p,q])
  obtain ⟨x,hx,hmax⟩ := maximum_risk (Nat.succ_ne_zero n) (atomic (weights a.1) a.2)
  refine ⟨a,finiteRisk (n+1) a x,?_,fun y hy => hmax y hy⟩
  have ht' := h (c*x) ⟨mul_nonneg hc.1.le hx.1,mul_le_of_le_one_right hc.1.le hx.2⟩
  rw [← hp x hx,← hq x hx] at ht'
  rw [finiteRisk,risk,atomic_integral]
  simp [a,weights,L,toss,Fin.sum_univ_two]
  exact lt_of_mul_lt_mul_right (by linarith) (pow_nonneg hc.1.le (n+1))

end Peak

variable {m k : ℕ} [NeZero m] {s t : ℝ}
theorem strict_pair (hk : 2 ≤ k) (hm : 3 ≤ m)
    (hf : Game (loss (m := m) k) s) :
    ∃ a : FiniteRule 2 m, ∃ r < s, ∀ x ∈ UnitI, finiteRisk k a x ≤ r := by
  cases k with
  | zero => omega
  | succ n =>
    cases m with
    | zero => omega
    | succ m => exact Peak.two_choices (by omega) (by omega) hf

theorem threshold_game (hk : 2 ≤ k) (hf : Game (loss (m := m) k) s)
    (hp : Game (risk (m := m) k) t) : t < s ↔ 3 ≤ m := by
  constructor
  · intro h
    by_contra! ht
    exact h.ne' (no_gain (by omega) (by omega) hf hp)
  · intro hm
    obtain ⟨a,r,hr,h⟩ := strict_pair hk hm hf
    refine lt_of_le_of_lt (le_of_not_gt fun h' => ?_) hr
    obtain ⟨x,hx,he⟩ := hp.2 (atomic (weights a.1) a.2) r h'
    exact he.not_ge (h x hx)

/-- Theorem 4C for unrestricted public seeds and for two seed values. -/
theorem theorem_four_C (k m : ℕ) [NeZero m] (hk : 2 ≤ k) :
    ∃ s t u, Minimax (Fin k) m s false ∧ Minimax (Fin k) m t true ∧
      Limited (Fin k) m 2 u ∧ (t < s ↔ 3 ≤ m) ∧ (u < s ↔ 3 ≤ m) := by
  have hk0 : k ≠ 0 := by omega
  let : NeZero k := ⟨hk0⟩
  obtain ⟨s,hs⟩ := fixed_exists (m := m) hk0
  obtain ⟨t,ht⟩ := public_exists (m := m) hk0
  obtain ⟨u,hu⟩ := finite_game k 2 m hk0
  refine ⟨s,t,u,fixed_minimax (by simpa using hs),public_minimax (by simpa using ht),
    limited_minimax (by simpa using hu),threshold_game hk hs ht,?_⟩
  constructor
  · intro h
    obtain ⟨a,ha⟩ := hu.1
    apply (threshold_game hk hs ht).mp
    refine lt_of_le_of_lt (le_of_not_gt fun h' => ?_) h
    obtain ⟨x,hx,he⟩ := ht.2 (atomic (weights a.1) a.2) u h'
    exact he.not_ge (ha x hx)
  · intro hm
    obtain ⟨a,r,hr,h⟩ := strict_pair hk hm hs
    refine lt_of_le_of_lt (le_of_not_gt fun h' => ?_) hr
    obtain ⟨x,hx,he⟩ := hu.2 a r h'
    exact he.not_ge (h x hx)
