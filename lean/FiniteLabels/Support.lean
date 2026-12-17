import FiniteLabels.Pieces

open Set MeasureTheory
noncomputable section
namespace FiniteLabels.Saddle

lemma dominate_area (g : ℝ → ℝ) (hg : Continuous g) (hp : ∀ x ∈ Icc l h, 0 ≤ g x) :
    8*r^2 * (∫ x in l..h, g x) ≤ cost g := by
  have hint := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := r) (f := b) (f' := fun t => (1-t)/(2*r))
    (fun x _ => deriv_b x) (by fun_prop) hg
  rw [b0,br] at hint
  rw [← hint,← intervalIntegral.integral_const_mul,cost]
  refine le_add_of_nonneg_of_le (add_nonneg ?_ ?_) ?_
  · exact mul_nonneg (by linarith [rp]) (hp l ⟨le_rfl,lh.le⟩)
  · exact mul_nonneg ap.le (hp h ⟨lh.le,le_rfl⟩)
  have hc : Continuous fun t => 8*r^2*((g ∘ b) t*((1-t)/(2*r))) := by have := bc;fun_prop
  refine intervalIntegral.integral_mono_on rp.le (hc.intervalIntegrable _ _)
    (integrable_cost hg.continuousOn) ?_
  intro t ht
  have hd := dn ht
  have hr := rp
  have he : 8*r^2*((g ∘ b) t*((1-t)/(2*r))) = 4*r*(1-t)*g (b t) := by
    simp only [Function.comp_apply]; field_simp;ring
  rw [he]
  refine mul_le_mul_of_nonneg_right ?_ (hp _ (range_b ht))
  unfold dens
  rw [le_div_iff₀ (by positivity)]
  have h := pow_le_one₀ hd.le (by linarith [ht.1] : 1-t ≤ 1) (n := 3)
  linarith [mul_le_mul_of_nonneg_left h hr.le]

variable {Ω : Type} [Fintype Ω] (L : Lottery Ω) (p : Ω → Space 3)
lemma gap_price {W : ℝ} (hw : ∀ x ∈ UnitI, curve L p x ≤ W) :
    8*r^2 * (∫ x in l..h, W - curve L p x) ≤ M*(W-V) := by
  have h := dominate_area (fun x => W - curve L p x) (continuous_const.sub (curve_cont L p)) (fun x hx =>
    sub_nonneg.mpr (hw _ (active hx)))
  have hc := cost_add (f := fun x => W-curve L p x) (g := curve L p)
    (continuous_const.sub (curve_cont L p)).continuousOn (curve_cont L p).continuousOn
  simp only [sub_add_cancel] at hc
  have he : price (curve L p) = price (risk 2 (atomic L p)) :=
    congrArg₂ (· + ·) (curve_eq L p ⟨le_rfl,zero_le_one⟩)
      (cost_eq (fun _ hx => curve_eq L p (active hx)))
  have hl := (lower_price (atomic L p)).trans_eq he.symm
  have hp := price_const W
  unfold price at hl hp
  linarith [hw 0 ⟨le_rfl,zero_le_one⟩]

def excess (s : ℕ) := 8*r^2*(h-l)^3/(12*M*(2*(s:ℝ)+1)^2)

theorem support_lower {W : ℝ} (hw : ∀ x ∈ UnitI, risk 2 (atomic L p) x ≤ W) :
    V + excess (Fintype.card Ω) ≤ W := by
  let n := 2*(Fintype.card Ω:ℝ)+1
  have hn : 0 < n := by unfold n;positivity
  let d := (h-l)/n
  have hd : 0 < d := div_pos (sub_pos.mpr lh) hn
  have tests (x) (hx : x ∈ UnitI) := (curve_eq L p hx).trans_le (hw x hx)
  have hs := split_bound (curve_cont L p) (boundaries p)
    (fun _ _ => curve_affine L p) d hd.le lh.le (fun x hx => tests x (active hx))
  have hj : (((boundaries p).filter (· ∈ Ioo l h)).card:ℝ)+1 ≤ n := by
    have e := (Finset.card_filter_le (boundaries p) (· ∈ Ioo l h)).trans (count_boundaries p)
    unfold n
    exact_mod_cast Nat.add_le_add_right e 1
  have hq : (h-l)^3/(12*n^2) = (3*d^2*(h-l)-2*d^3*n)/12 := by
    unfold d
    field_simp
    ring
  have lower : (h-l)^3/(12*n^2) ≤ ∫ x in l..h, W - curve L p x := by
    rw [hq]
    linarith [mul_le_mul_of_nonneg_left hj (show 0 ≤ d^3 by positivity)]
  have upper := (mul_le_mul_of_nonneg_left lower (show 0 ≤ 8*r^2 by positivity)).trans
    (gap_price L p tests)
  have hm := mp
  have e : M * excess (Fintype.card Ω) = 8*r^2*((h-l)^3/(12*n^2)) := by
    change M * (8*r^2*(h-l)^3/(12*M*n^2)) = _
    field_simp
  rw [← e] at upper
  linarith [le_of_mul_le_mul_left upper hm]
