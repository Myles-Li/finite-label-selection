import FiniteLabels.Lattice

open Set MeasureTheory
noncomputable section
namespace FiniteLabels.Asymptotic
variable {m n N : ℕ} [NeZero m] {d r : ℝ}

omit [NeZero m] in
lemma exact_phases {D : Type} [Fintype D] (z : D → ℝ) (d : ℝ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (L : Lottery Ω) (R : Ω → UnitI),
      ∀ i, ∑ o, L.w o * (d^2*saw ((R o:ℝ)+z i)) = d^2/6 := by
  let φ (t : UnitI) (i : D) := d^2*saw (t+z i)
  have hc : Continuous φ := continuous_pi fun i =>
    continuous_const.mul (saw_cont.comp (continuous_subtype_val.add continuous_const))
  let u := projIcc (0:ℝ) 1 zero_le_one
  have hu : Continuous u := continuous_projIcc
  let μ : Measure ℝ := volume.restrict UnitI
  have : IsProbabilityMeasure μ := ⟨by simp [μ,UnitI,Real.volume_Icc]⟩
  have hint (i) : Integrable (fun x => φ (u x) i) μ :=
    ((continuous_apply i).comp (hc.comp hu)).continuousOn.integrableOn_compact isCompact_Icc
  obtain ⟨Ω,inst,L,R,h⟩ := match_law μ φ (isCompact_range hc) u hint
  refine ⟨Ω,inst,L,R,fun i => (h i).trans ?_⟩
  have he : EqOn (fun x => φ (u x) i) (fun x => d^2*saw (x+z i)) UnitI := by
    intro x hx
    dsimp only [u]
    rw [projIcc_of_mem _ hx]
  unfold μ
  rw [setIntegral_congr_fun measurableSet_Icc he,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const_mul,mean_saw]
  ring

lemma fixed_upper_bound (hN : 0 < N) (hd : 0 < d) (hc : hi n N/d+3*N ≤ m)
    (h : Game (loss (m := m) (n+2)) r) : r ≤ d^2/4 := by
  obtain ⟨P,hP⟩ := lattice hN hd hc
  let t : UnitI := ⟨0,le_rfl,zero_le_one⟩
  by_contra! he
  obtain ⟨x,hx,hx'⟩ := h.2 (asPoint (P t)) _ he
  obtain ⟨z,hz⟩ := hP x hx
  exact hx'.not_ge ((hz t).trans ((mul_le_mul_of_nonneg_left (saw_bound _) (sq_nonneg _)).trans_eq
    (by ring)))

/-- Exact means of finitely many continuous majorants suffice. No
measurability of a choice of sorted and padded grids is required. -/
lemma public_upper_bound (hN : 0 < N) (hd : 0 < d) (hc : hi n N/d+3*N ≤ m)
    (h : Game (risk (m := m) (n+2)) r) : r ≤ d^2/6 := by
  classical
  obtain ⟨P,hP⟩ := lattice hN hd hc
  let A (x : UnitI) := {ν : ProbabilityMeasure (Space m) | risk (n+2) ν x ≤ d^2/6}
  have closed (x) : IsClosed (A x) :=
    isClosed_le (risk_coord (m := m) (k := n+2) (by omega) x.property) continuous_const
  have hfin (S : Finset UnitI) : (univ ∩ ⋂ x ∈ S, A x).Nonempty := by
    choose z hz using fun x : ↥S => hP _ x.val.property
    obtain ⟨Ω,inst,L,R,he⟩ := exact_phases z d
    refine ⟨atomic L (fun o => asPoint (P (R o))),mem_univ _,mem_iInter₂.mpr ?_⟩
    intro x hx
    change risk (n+2) (atomic L (fun o => asPoint ((P ∘ R) o))) x ≤ d^2/6
    rw [atomic_risk]
    exact (Finset.sum_le_sum fun o _ =>
      mul_le_mul_of_nonneg_left (hz ⟨x,hx⟩ (R o)) (L.nn o)).trans_eq (he ⟨x,hx⟩)
  obtain ⟨ν,_,ok⟩ := isCompact_univ.inter_iInter_nonempty A closed hfin
  by_contra! he
  obtain ⟨x,hx,hx'⟩ := h.2 ν _ he
  exact hx'.not_ge (mem_iInter.mp ok ⟨x,hx⟩)
