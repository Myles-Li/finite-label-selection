import FiniteLabels.Secants

open Set MeasureTheory
noncomputable section
namespace FiniteLabels.Saddle
variable (ν : ProbabilityMeasure (Space 3))

lemma rough (hν : Optimal ν) {u v : ℝ} (hu : u ∈ Icc 0 r)
    (hv : v ∈ Icc 0 r) (huv : u < v) :
    (v-u)-r*(firstLaw ν).real (Ioo u v) ≤ (v-u)^2 := by
  have he := interval_bound ν hν hu hv huv
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*r by linarith [rp])
  have hx : 2*r*(2*(b v-b u)) = 2*(1-u)*(v-u)-(v-u)^2 := by
    unfold b
    have := rp
    field_simp
    ring
  rw [hx] at h
  by_contra! ht
  have h0 : 0 < v-u-r*(firstLaw ν).real (Ioo u v) := (sq_nonneg _).trans_lt ht
  nlinarith [mul_pos (show 0 < 1-2*u by linarith [hu.2,rs]) h0]

/-- Each bisection halves the aggregate quadratic error. Open halves
are disjoint, and the discarded midpoint can only help the lower bound. -/
lemma dyadic (hν : Optimal ν) (n : ℕ) {u v : ℝ} (hu : u ∈ Icc 0 r)
    (hv : v ∈ Icc 0 r) (huv : u < v) :
    (v-u)-r*(firstLaw ν).real (Ioo u v) ≤ (1/2 : ℝ)^n * (v-u)^2 := by
  induction n generalizing u v with
  | zero => simpa using rough ν hν hu hv huv
  | succ n ih =>
    let a := (u+v)/2
    have h1 : u < a := by unfold a;linarith
    have h2 : a < v := by unfold a;linarith
    have ha : a ∈ Icc 0 r := ⟨hu.1.trans h1.le,h2.le.trans hv.2⟩
    have dis : Disjoint (Ioo u a) (Ioo a v) := disjoint_left.mpr
      fun _ h h' => h.2.not_ge h'.1.le
    have hmono : Ioo u a ∪ Ioo a v ⊆ Ioo u v := by
      rintro x (h|h)
      · exact ⟨h.1,h.2.trans h2⟩
      · exact ⟨h1.trans h.1,h.2⟩
    have hadd := measureReal_mono (μ := firstLaw ν) hmono
    rw [measureReal_union dis measurableSet_Ioo] at hadd
    have h3 := ih hu ha h1
    have h4 := ih ha hv h2
    rw [pow_succ]
    unfold a at *
    linarith only [h3,h4,mul_le_mul_of_nonneg_left hadd rp.le]

lemma mass_open (hν : Optimal ν) {u v : ℝ} (hu : u ∈ Icc 0 r)
    (hv : v ∈ Icc 0 r) (huv : u ≤ v) :
    v-u ≤ r*(firstLaw ν).real (Ioo u v) := by
  rcases huv.eq_or_lt with e|h
  · subst v; rw [sub_self];exact mul_nonneg rp.le measureReal_nonneg
  by_contra! hc
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (div_pos (sub_pos.mpr hc) (sq_pos_of_pos (sub_pos.mpr h))) (by norm_num : (1/2:ℝ) < 1)
  exact (lt_div_iff₀ (sq_pos_of_pos (sub_pos.mpr h))).mp hn |>.not_ge (dyadic ν hν n hu hv h)

lemma cdf (hν : Optimal ν) (x : ℝ) :
    r*(firstLaw ν).real (Iic x) = max (min r x) 0 := by
  let a := max (min r x) 0
  have ha : a ∈ Icc 0 r := ⟨le_max_right _ _,max_le (min_le_left _ _) rp.le⟩
  have hl : Ioo (0:ℝ) a ⊆ Iic x := by
    intro y hy
    rcases lt_max_iff.mp hy.2 with h|h
    · exact h.le.trans (min_le_right _ _)
    · exact (lt_asymm h hy.1).elim
  have hd : Disjoint (Iic x) (Ioo a r) := by
    apply disjoint_left.mpr
    intro y hy hz
    have he := (lt_min_iff.mpr ⟨hz.1.trans hz.2,lt_of_lt_of_le hz.1 hy⟩ : a < min r x)
    exact (not_lt_of_ge (le_max_left _ _)) he
  have hh := measureReal_le_one (μ := firstLaw ν) (s := Iic x ∪ Ioo a r)
  rw [measureReal_union hd measurableSet_Ioo] at hh
  change _ = a
  linarith [mass_open ν hν ⟨le_rfl,rp.le⟩ ha ha.1,
    mass_open ν hν ha ⟨rp.le,le_rfl⟩ ha.2,mul_le_mul_of_nonneg_left hh rp.le,
    mul_le_mul_of_nonneg_left (measureReal_mono (μ := firstLaw ν) hl) rp.le]

theorem first_uniform (hν : Optimal ν) : firstLaw ν = (source : Measure ℝ) := by
  apply Measure.ext_of_Iic
  intro x
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  apply mul_left_cancel₀ rp.ne'
  change r * (firstLaw ν).real (Iic x) =
    r * (((ENNReal.ofReal r)⁻¹ • volume.restrict (Icc 0 r)) (Iic x)).toReal
  have he : Iic x ∩ Icc 0 r = Icc 0 (min r x) := by
    ext y
    exact ⟨fun h => ⟨h.2.1,le_min h.2.2 h.1⟩,
      fun h => ⟨h.2.trans (min_le_right _ _),h.1,h.2.trans (min_le_left _ _)⟩⟩
  rw [cdf ν hν,Measure.smul_apply,Measure.restrict_apply measurableSet_Iic,he,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal rp.le,← mul_assoc,
    mul_inv_cancel₀ rp.ne',one_mul]
  simpa only [sub_zero,Measure.real] using (Real.volume_real_Icc (a := 0) (b := min r x)).symm

lemma determine (p q : Space 3) (h₀ : first p = first q) (h₁ : second p = second q) : p = q := by
  have hz : (asGrid p).len 0 = (asGrid q).len 0 := by
    unfold first at h₀
    rwa [Grid.join,Grid.join,Grid.first,Grid.first,zero_add,zero_add] at h₀
  have ho : (asGrid p).len 1 = (asGrid q).len 1 := by
    unfold second at h₁
    rw [Grid.join,Grid.join,(asGrid p).next_lo (i := 0) (by rfl),
      (asGrid q).next_lo (i := 0) (by rfl)] at h₁
    unfold first at h₀
    rw [h₀] at h₁
    exact add_left_cancel h₁
  have ht : (asGrid p).len 2 = (asGrid q).len 2 := by
    have e := (hi2 (asGrid p)).trans (hi2 (asGrid q)).symm
    rw [Grid.join,Grid.join,(asGrid p).next_lo (i := 1) (by rfl),
      (asGrid q).next_lo (i := 1) (by rfl)] at e
    unfold second at h₁
    rw [h₁] at e
    exact add_left_cancel e
  apply Subtype.ext
  funext i
  have hi : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hi with rfl|rfl|rfl
  · exact hz
  · exact ho
  · exact ht

/-- Uniqueness is about the law of the ordered partitions. -/
theorem unique (hν : Optimal ν) : ν = primal := by
  have he : (draw ∘ first) =ᵐ[(ν : Measure (Space 3))] id := by
    filter_upwards [graph ν hν] with p hp
    let a := projIcc 0 r rp.le (first p)
    have ea : (a : ℝ) = first p := by simp [a,projIcc,max_eq_right hp.1.1,min_eq_right hp.1.2]
    apply determine
    · exact (hi0 a (b a) a.property.1 (brow a.property).le ((range_b a.property).2.trans h1.le)).trans ea
    · exact (hi1 a (b a) a.property.1 (brow a.property).le ((range_b a.property).2.trans h1.le)).trans
        ((congrArg b ea).trans hp.2.symm)
  apply ProbabilityMeasure.toMeasure_injective
  change (ν : Measure (Space 3)) = Measure.map draw (source : Measure ℝ)
  rw [← first_uniform ν hν,firstLaw,Measure.map_map draw_c.measurable first_cont.measurable,
    Measure.map_congr he,Measure.map_id]

theorem theorem_four_A :
    Minimax (Fin 2) 3 V true ∧ ∀ μ : ProbabilityMeasure (Space 3), Optimal μ ↔ μ = primal := by
  refine ⟨exact_minimax, fun μ => ⟨unique μ,?_⟩⟩
  rintro rfl
  exact primal_bound
