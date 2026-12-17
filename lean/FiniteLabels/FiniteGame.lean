import FiniteLabels.Support

open Finset MeasureTheory
noncomputable section
namespace FiniteLabels

abbrev FiniteRule (s m : ℕ) := Space s × (Fin s → Space m)
variable {s m k : ℕ} [NeZero s] [NeZero m]

def weights (w : Space s) : Lottery (Fin s) := ⟨w.val,w.property.1,w.property.2⟩
def finiteRisk (k : ℕ) (a : FiniteRule s m) (x : ℝ) := risk k (atomic (weights a.1) a.2) x

lemma finite_game (k s m : ℕ) [NeZero s] [NeZero m] (hk : k ≠ 0) :
    ∃ r, Game (finiteRisk (s := s) (m := m) k) r := by
  apply game_exists
  · intro x hx
    simp only [finiteRisk,risk,atomic_integral]
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).mul
        ((loss_coord hk hx).comp ((continuous_apply i).comp continuous_snd))
  · exact fun _ _ hx => risk_range hk _ _ hx

omit [NeZero s] in
lemma finite_max (hk : k ≠ 0) {r} (h : Game (finiteRisk (m := m) (s := s) k) r)
    (a : FiniteRule s m) : ∃ x ∈ UnitI, r ≤ finiteRisk k a x := by
  obtain ⟨x,hx,hm⟩ := maximum_risk hk (atomic (weights a.1) a.2)
  refine ⟨x,hx,?_⟩
  by_contra! hlt
  obtain ⟨y,hy,hh⟩ := h.2 a _ hlt
  exact hh.not_ge (hm y hy)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

def Limited (I : Type) [Fintype I] [DecidableEq I] (m s : ℕ) (r : ℝ) : Prop :=
  (∀ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (q p : Lottery T) (F : Full T I),
    F.out q.w = p.w → ∃ U : Protocol (Fin s) T I m q.w, U.out = p.w ∧
      F.hit q.w - U.accept ≤ r ∧ F.hit q.w - U.hit ≤ r) ∧
  HitLower (Fin s) I m r

omit [NeZero s] in
theorem limited_minimax {r : ℝ}
    (h : Game (finiteRisk (s := s) (m := m) (Fintype.card I)) r) :
    Limited I m s r := by
  constructor
  · intro T ft de q p F hv
    obtain ⟨a,ha⟩ := h.1
    let P (o) := asGrid (a.2 o)
    have hh (x) (hx : x ∈ UnitI) : avg (weights a.1) P (Fintype.card I) x -
        x^Fintype.card I ≤ r := by
      have he := ha x hx
      rw [finiteRisk,risk,atomic_integral] at he
      simp only [loss,mul_sub,sum_sub_distrib,← sum_mul,(weights a.1).mass,one_mul] at he
      exact he
    obtain ⟨U,_,valid,hd,hhit⟩ := upper_transfer _ _ q p hh F hv
    exact ⟨U,valid,hd,hhit⟩
  · apply lower_transfer
    intro L P
    let a : FiniteRule s m := (⟨L.w,L.nn,L.mass⟩,fun o => asPoint (P o))
    obtain ⟨x,hx,hb⟩ := finite_max Fintype.card_pos.ne' h a
    refine ⟨x,hx.1,hx.2,?_⟩
    rw [finiteRisk,risk,atomic_integral] at hb
    exact hb

namespace Saddle
theorem corollary_four_B (s : ℕ) [NeZero s] :
    ∃ z, Game (finiteRisk (m := 3) (s := s) 2) z ∧ Limited (Fin 2) 3 s z ∧
      excess s ≤ z - V ∧ z - V ≤ r / (16*(s:ℝ)^2) := by
  obtain ⟨z,h⟩ := finite_game 2 s 3 (by decide)
  refine ⟨z,h,limited_minimax (by simpa using h),?_,?_⟩
  · obtain ⟨a,hw⟩ := h.1
    have he := support_lower (weights a.1) a.2 (W := z) hw
    rw [Fintype.card_fin] at he
    linarith
  · let L : Lottery (Fin s) := coinUniform
    let a : FiniteRule s 3 := (⟨L.w,L.nn,L.mass⟩,mids s)
    obtain ⟨x,hx,he⟩ := finite_max (by decide) h a
    linarith [he.trans (mid_risk s hx)]
