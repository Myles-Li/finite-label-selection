import FiniteLabels.Three
import Mathlib.Analysis.Real.Sqrt

noncomputable section
open Set
namespace FiniteLabels.Saddle

def r : ℝ := 3/(2+4*Real.sqrt 3)
def l : ℝ := 1/4+5*r/12
def h : ℝ := 3/4+r/6
def V : ℝ := r^2/3
def b (a : ℝ) := l + (2*a-a^2)/(4*r)
def M : ℝ := 1 + 2*r/(1-h)
def atom : ℝ := 2*r/(1-h) - 4*r/(1-r)

lemma rp : 0 < r := by unfold r; positivity

lemma eqn : 44*r^2 + 12*r - 9 = 0 := by
  have e := Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)
  have hp := Real.sqrt_nonneg 3
  unfold r
  field_simp
  nlinarith

lemma rs : 1/3 < r ∧ r < 7/20 := by
  constructor
  · by_contra! he
    nlinarith [rp, eqn]
  · by_contra! he
    nlinarith [eqn]

lemma r1 : r < 1 := by linarith [rs]
lemma rl : r < l := by unfold l;linarith [rs]
lemma lp : 0 < l := rp.trans rl
lemma lh : l < h := by unfold l h;linarith [rs]
lemma h1 : h < 1 := by unfold h;linarith [rs]
lemma mp : 0 < M := by have := h1;unfold M; have := rp; positivity
lemma ap : 0 < atom := by
  have e1 := sub_pos.mpr h1
  have e2 := sub_pos.mpr r1
  unfold atom
  rw [sub_pos,div_lt_div_iff₀ e2 e1]
  have hh : 2*h > 1+r := by unfold h; linarith [rs]
  nlinarith [mul_pos rp (sub_pos.mpr hh)]

lemma Vh : V = (1-h)^2 := by unfold V h;nlinarith [eqn]
lemma b0 : b 0 = l := by simp [b]
lemma br : b r = h := by
  have := rp
  unfold b l h
  field_simp
  ring

lemma bmono : StrictMonoOn b (Icc 0 r) := by
  intro x hx y hy hxy
  unfold b
  apply add_lt_add_right
  apply (div_lt_div_iff_of_pos_right (by have := rp; positivity : 0 < 4*r)).mpr
  nlinarith [mul_pos (sub_pos.mpr hxy) (show 0 < 2-y-x by linarith [hy.2,r1])]

lemma bc : Continuous b := by unfold b; fun_prop

lemma range_b {a} (ha : a ∈ Icc 0 r) : b a ∈ Icc l h :=
  ⟨b0 ▸ bmono.monotoneOn ⟨le_rfl,rp.le⟩ ha ha.1,
    br ▸ bmono.monotoneOn ha ⟨rp.le,le_rfl⟩ ha.2⟩

lemma surj_b {x} (hx : x ∈ Icc l h) : ∃ a ∈ Icc 0 r, b a = x := by
  exact intermediate_value_Icc rp.le bc.continuousOn (by rw [b0,br];exact hx)

lemma brow {a} (ha : a ∈ Icc 0 r) : a < b a :=
  ha.2.trans_lt (rl.trans_le (range_b ha).1)

def path (a : Icc (0:ℝ) r) : Space 3 :=
  asPoint (knots a (b a) a.property.1 (brow a.property).le ((range_b a.property).2.trans h1.le))

lemma path_value (a : Icc (0:ℝ) r) {x} (hx : x ∈ UnitI) :
    loss 2 (path a) x = pairLoss a (b a) x := at_pair _ _ _ _ _ hx

lemma path_c : Continuous path := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => ?_
  have hi : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hi with rfl|rfl|rfl
  · exact continuous_subtype_val
  · exact (bc.comp continuous_subtype_val).sub continuous_subtype_val
  · exact continuous_const.sub (bc.comp continuous_subtype_val)
