import FiniteLabels.Subdivision

open Set MeasureTheory Filter Topology
noncomputable section
namespace FiniteLabels.Asymptotic

def edge (N i : ℕ) := (i:ℝ) / N
def lo (n N : ℕ) := ∑ i ∈ Finset.range N, density n (edge N i)*(edge N (i+1)-edge N i)
def hi (n N : ℕ) := ∑ i ∈ Finset.range N, density n (edge N (i+1))*(edge N (i+1)-edge N i)

variable {n N m i j : ℕ} (hN : 0 < N)
include hN

lemma start : edge N 0 = 0 := by
  have _ := hN
  simp [edge]
lemma finish : edge N N = 1 := div_self (by positivity)

lemma edge_mono : StrictMono (edge N) :=
  fun _ _ h => div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)

lemma block (hi : i < N) : 0 ≤ edge N i ∧ edge N i < edge N (i+1) ∧ edge N (i+1) ≤ 1 :=
  ⟨by unfold edge;positivity,edge_mono hN (by omega),
    ((edge_mono hN).monotone hi).trans_eq (finish hN)⟩

lemma covering {x : ℝ} (hx : x ∈ UnitI) :
    ∃ i ∈ Finset.range N, x ∈ Icc (edge N i) (edge N (i+1)) := by
  have hp : 0 < (N:ℝ) := by positivity
  rcases hx.2.eq_or_lt with he|he
  · have hv : N-1 < N := by omega
    refine ⟨N-1,Finset.mem_range.mpr hv,?_⟩
    rw [Nat.sub_add_cancel hN,finish hN,he]
    exact ⟨((block hN hv).2.1.trans_le (block hN hv).2.2).le,le_rfl⟩
  let i := ⌊x*(N:ℝ)⌋₊
  have hn := mul_nonneg hx.1 hp.le
  refine ⟨i,Finset.mem_range.mpr ((Nat.floor_lt hn).mpr (by nlinarith)),?_⟩
  unfold edge
  exact ⟨(div_le_iff₀ hp).mpr (Nat.floor_le hn),(le_div_iff₀ hp).mpr
    (by rw [Nat.cast_add,Nat.cast_one];exact (Nat.lt_floor_add_one _).le)⟩

lemma mass_bounds (n : ℕ) : 0 ≤ lo n N ∧ lo n N ≤ scale n ∧ scale n ≤ hi n N := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (a := edge N) (n := N)
    (μ := volume) (fun i _ => (density_cont n).intervalIntegrable _ _)
  rw [start hN,finish hN,total] at h
  rw [← h]
  refine ⟨Finset.sum_nonneg fun i hi => mul_nonneg (nn n _)
    (sub_nonneg.mpr (block hN (Finset.mem_range.mp hi)).2.1.le),?_,?_⟩
  · refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨a,b,_⟩ := block hN (Finset.mem_range.mp hi)
    have hh := intervalIntegral.integral_mono_on b.le
      (intervalIntegrable_const (μ := volume) (c := density n (edge N i)))
      ((density_cont n).intervalIntegrable _ _) (fun x hx => density_mono n a hx.1)
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hh
    exact hh
  · refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨a,b,_⟩ := block hN (Finset.mem_range.mp hi)
    have hh := intervalIntegral.integral_mono_on b.le ((density_cont n).intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume) (c := density n (edge N (i+1))))
      (fun x hx => density_mono n (a.trans hx.1) hx.2)
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hh
    exact hh

lemma mesh_gap (n) :
    hi n N-lo n N = (density n 1-density n 0)/N := by
  have e (i : ℕ) : edge N (i+1)-edge N i = 1/(N:ℝ) := by
    unfold edge;push_cast;ring
  have h := Finset.sum_range_sub (fun i => density n (edge N i)) N
  rw [start hN,finish hN] at h
  simp only [lo,hi,e,← Finset.sum_mul,← sub_mul,← Finset.sum_sub_distrib,h]
  ring

lemma count (S : Finset ℝ) (hs : S.card ≤ m) :
    ∑ i ∈ Finset.range N, (((inside S (edge N i) (edge N (i+1))).card : ℝ)+1) ≤ (m:ℝ)+N := by
  let A (i) := inside S (edge N i) (edge N (i+1))
  have pair (i j) (h : i < j) : Disjoint (A i) (A j) := by
    apply Finset.disjoint_left.mpr
    intro x hi hj
    have h1 := (Finset.mem_filter.mp hi).2.2
    have h2 := (Finset.mem_filter.mp hj).2.1
    exact h1.not_ge (((edge_mono hN).monotone h).trans h2.le)
  have hp : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint A :=
    fun i _ j _ he => (lt_or_gt_of_ne he).elim (pair i j) (fun h => (pair j i h).symm)
  have hb : (Finset.range N).biUnion A ⊆ S := by
    intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hi).1
  have hc := (Finset.card_le_card hb).trans hs
  rw [Finset.card_biUnion hp] at hc
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  exact add_le_add_left (by exact_mod_cast hc) _

omit hN in
lemma block_limits (n : ℕ) :
    Tendsto (lo n) atTop (𝓝 (scale n)) ∧ Tendsto (hi n) atTop (𝓝 (scale n)) := by
  have gap : Tendsto (fun N : ℕ => (density n 1-density n 0)/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have l := (tendsto_const_nhds (x := scale n)).sub gap
  have u := (tendsto_const_nhds (x := scale n)).add gap
  rw [sub_zero] at l
  rw [add_zero] at u
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with N h
      linarith [(mass_bounds h n).2.2,mesh_gap h n]
    · exact (eventually_gt_atTop 0).mono fun _ h => (mass_bounds h n).2.1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
    · exact (eventually_gt_atTop 0).mono fun _ h => (mass_bounds h n).2.2
    · filter_upwards [eventually_gt_atTop 0] with N h
      linarith [(mass_bounds h n).2.1,mesh_gap h n]
