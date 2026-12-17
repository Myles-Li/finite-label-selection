import FiniteLabels.MidBounds

open Set Filter Topology
noncomputable section
namespace FiniteLabels.Peak

lemma uniformize {S : Set ℝ} (hc : IsCompact S) (P : ℝ → ℝ → Prop)
    (hp : ∀ x ∈ S, ∀ᶠ z in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[S] x), P z.1 z.2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ S, P t x := by
  apply hc.induction_on (p := fun B => ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ B, P t x)
  · simp
  · exact fun _ _ h hh => hh.mono fun t ht x hx => ht x (h hx)
  · intro u v hu hv
    exact (hu.and hv).mono fun t ⟨ht,hs⟩ x hx => hx.elim (ht x) (hs x)
  · intro x hx
    obtain ⟨p,hp',q,hq,he⟩ := eventually_prod_iff.mp (hp x hx)
    exact ⟨{y | q y},hq,hp'.mono (fun t h y hy => he h hy)⟩

def mixed (A : ℝ → ℝ → ℝ) (R : ℝ → ℝ) (t y : ℝ) :=
  (1-t)*A t y + t*R y

/-- The derivative at the old peak suffices. The same epsilon must work
at every coordinate, including points approaching the old maximizer. -/
theorem strict_near {S : Set ℝ} {n : ℕ} {w d ds : ℝ}
    {A : ℝ → ℝ → ℝ} {s R : ℝ → ℝ} (hc : IsCompact S) (hR : Continuous R)
    (form : ∀ t y, A t y = A t w + (y-w)*s t + w^n-y^n)
    (der : HasDerivAt (fun t => A t w) d 0)
    (sl : HasDerivAt s ds 0)
    (hw : A 0 w = 1) (un : ∀ x ∈ S, x ≠ w → A 0 x < 1)
    (neg : d + R w - 1 < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ S, mixed A R t x < 1 := by
  apply uniformize hc
  intro x hx
  let L := (𝓝[>] (0:ℝ)) ×ˢ (𝓝[S] x)
  have hT : Tendsto Prod.fst L (𝓝[>] (0:ℝ)) := tendsto_fst
  have ht : Tendsto Prod.fst L (𝓝 (0:ℝ)) := hT.mono_right nhdsWithin_le_nhds
  have hy : Tendsto Prod.snd L (𝓝 x) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hr : Tendsto (fun z : ℝ × ℝ => R z.2) L (𝓝 (R x)) := (hR.tendsto _).comp hy
  have ha : Tendsto (fun z : ℝ × ℝ => A z.1 z.2) L (𝓝 (A 0 x)) := by
    have hv := (((der.continuousAt.tendsto.comp ht).add
      ((hy.sub_const w).mul (sl.continuousAt.tendsto.comp ht))).add_const (w^n)).sub (hy.pow n)
    rw [form 0 x]
    exact hv.congr (fun z => (form z.1 z.2).symm)
  by_cases he : x = w
  · subst x
    have dd : Tendsto (fun z : ℝ × ℝ => z.1⁻¹ * (A z.1 w - A 0 w)) L (𝓝 d) := by
      simpa only [Function.comp_def,zero_add,smul_eq_mul] using der.tendsto_slope_zero_right.comp hT
    have ss : Tendsto (fun z : ℝ × ℝ => z.1⁻¹ * (s z.1 - s 0)) L (𝓝 ds) := by
      simpa only [Function.comp_def,zero_add,smul_eq_mul] using sl.tendsto_slope_zero_right.comp hT
    have hd := ((dd.add ((hy.sub_const w).mul ss)).add hr).sub ha
    have hevent := hd.eventually_lt_const (show d + (w-w)*ds + R w - A 0 w < 0 by rw [hw];linarith)
    have ht' : ∀ᶠ z in L, 0 < z.1 := hT.eventually self_mem_nhdsWithin
    have hs : ∀ᶠ z in L, z.2 ∈ S := tendsto_snd.eventually self_mem_nhdsWithin
    filter_upwards [hevent,ht',hs] with z hz hp hs'
    have hu : A 0 z.2 ≤ 1 := by
      by_cases h : z.2 = w
      · rw [h,hw]
      · exact (un _ hs' h).le
    have hh : z.1⁻¹ * (mixed A R z.1 z.2 - A 0 z.2) < 0 := by
      rw [mixed,form z.1 z.2,form 0 z.2]
      rw [form z.1 z.2] at hz
      field_simp at hz ⊢
      linarith
    exact lt_of_lt_of_le (sub_neg.mp (neg_of_mul_neg_right hh (inv_nonneg.mpr hp.le))) hu
  · have hm := ((tendsto_const_nhds (x := (1:ℝ)) |>.sub ht).mul ha).add (ht.mul hr)
    exact hm.eventually_lt_const (by simpa using un x hx he)
