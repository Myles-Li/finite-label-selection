import FiniteLabels.Phase

open Set Filter Topology
noncomputable section
namespace FiniteLabels.Asymptotic

/-- The block count is held fixed in this limit. -/
lemma ratio (c a : ℝ) :
    Tendsto (fun m : ℕ => (m:ℝ)^2*(c/((m:ℝ)+a)^2)) atTop (𝓝 c) := by
  have h : Tendsto (fun m : ℕ => a/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h' := (tendsto_const_nhds (x := c)).div
    (((tendsto_const_nhds (x := (1:ℝ))).add h).pow 2) (by norm_num)
  norm_num at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (m:ℝ) ≠ 0 := by positivity
  dsimp
  rw [← div_self hm',← add_div,div_pow,div_div_eq_mul_div]
  ring

variable {n : ℕ} {R : ℕ → ℝ} {C : ℝ}

/-- Two successive limits with explicit, finite block-count penalties. -/
lemma squeeze_blocks (hC : 0 < C)
    (lower : ∀ (N m : ℕ), 0 < N → 0 < m → lo n N ^2 ≤ C*((m:ℝ)+N)^2*R m)
    (upper : ∀ (N m : ℕ), 0 < N → 3*N < m → ∀ d : ℝ, 0 < d →
      hi n N/d+3*N ≤ m → R m ≤ d^2/C) :
    Tendsto (fun m : ℕ => (m:ℝ)^2*R m) atTop (𝓝 (scale n^2/C)) := by
  apply tendsto_order.mpr
  constructor
  · intro u hu
    obtain ⟨N,hu',hn⟩ := ((((block_limits n).1.pow 2).div_const C).eventually
      (lt_mem_nhds hu) |>.and (eventually_gt_atTop 0)).exists
    filter_upwards [(ratio (lo n N^2/C) N).eventually (lt_mem_nhds hu'),
      eventually_gt_atTop 0] with m h hm
    apply h.trans_le
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [div_le_iff₀ (by positivity),div_le_iff₀ hC]
    exact (lower N m hn hm).trans_eq (by ring)
  · intro v hv
    obtain ⟨N,hv',hn⟩ := ((((block_limits n).2.pow 2).div_const C).eventually
      (gt_mem_nhds hv) |>.and (eventually_gt_atTop 0)).exists
    filter_upwards [(ratio (hi n N^2/C) (-3*N)).eventually (gt_mem_nhds hv'),
      eventually_gt_atTop (3*N)] with m h hm
    have hm' : (3:ℝ)*N < m := by exact_mod_cast hm
    let D := (m:ℝ)+ -3*N
    have hp : 0 < D := by unfold D;linarith
    have hhi := (scale_pos n).trans_le (mass_bounds hn n).2.2
    have hw : hi n N/(hi n N/D)+3*N ≤ m := by
      rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ hhi.ne']
      unfold D;linarith
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((upper N m hn hm _ (div_pos hhi hp) hw).trans_eq ?_) (sq_nonneg (m:ℝ))) h
    rw [div_pow,div_right_comm]

theorem fixed_limit
    (H : ∀ m : ℕ, ∀ [NeZero m], Game (loss (m := m) (n+2)) (R m)) :
    Tendsto (fun m : ℕ => (m:ℝ)^2*R m) atTop (𝓝 (((n:ℝ)+1)/(2*(n+2)))) := by
  rw [show ((n:ℝ)+1)/(2*(n+2)) = scale n ^2/4 by rw [norm_scale];field_simp;ring]
  apply squeeze_blocks (by norm_num)
  · intro N m hn hm
    have : NeZero m := ⟨hm.ne'⟩
    obtain ⟨p,hp⟩ := (H m).1
    exact fixed_lower hn p hp
  · intro N m hn hm d hd hc
    have : NeZero m := ⟨by omega⟩
    exact fixed_upper_bound hn hd hc (H m)

theorem public_limit
    (H : ∀ m : ℕ, ∀ [NeZero m], Game (risk (m := m) (n+2)) (R m)) :
    Tendsto (fun m : ℕ => (m:ℝ)^2*R m) atTop (𝓝 (((n:ℝ)+1)/(3*(n+2)))) := by
  rw [show ((n:ℝ)+1)/(3*(n+2)) = scale n ^2/6 by rw [norm_scale];field_simp;ring]
  apply squeeze_blocks (by norm_num)
  · intro N m hn hm
    have : NeZero m := ⟨hm.ne'⟩
    obtain ⟨p,hp⟩ := (H m).1
    exact public_lower hn p hp
  · intro N m hn hm d hd hc
    have : NeZero m := ⟨by omega⟩
    exact public_upper_bound hn hd hc (H m)

/-- Both asymptotic constants for the minimax regrets of actual protocols.
No choice of the value at the unused budget zero affects the limits. -/
theorem theorem_one_limits {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {F P : ℕ → ℝ} (hk : Fintype.card I = n+2)
    (H : ∀ m : ℕ, 0 < m → Minimax I m (F m) false ∧ Minimax I m (P m) true) :
    Tendsto (fun m : ℕ => (m:ℝ)^2*F m) atTop (𝓝 (((n:ℝ)+1)/(2*(n+2)))) ∧
    Tendsto (fun m : ℕ => (m:ℝ)^2*P m) atTop (𝓝 (((n:ℝ)+1)/(3*(n+2)))) := by
  constructor
  · apply fixed_limit
    intro m im
    obtain ⟨r,hr,hm⟩ := (theorem_one I m).1
    rw [← hk,minimax_unique (H m (NeZero.pos m)).1 hm]
    exact hr
  · apply public_limit
    intro m im
    obtain ⟨r,hr,hm⟩ := (theorem_one I m).2
    rw [← hk,minimax_unique (H m (NeZero.pos m)).2 hm]
    exact hr
