import FiniteLabels.Mesh

open Set MeasureTheory
noncomputable section
namespace FiniteLabels.Asymptotic
variable {m n N : ℕ} {d : ℝ}

def tile (n N : ℕ) (d t : ℝ) (i : ℕ) :=
  mesh (edge N i) (edge N (i+1)) (d / density n (edge N (i+1))) t

def points (n N : ℕ) (d t : ℝ) := (Finset.range N).biUnion (tile n N d t)

lemma size_bound (hN : 0 < N) (hd : 0 < d) (n : ℕ) (t : ℝ) :
    ((points n N d t).card : ℝ) ≤ hi n N/d+3*N := by
  have h := Finset.card_biUnion_le (s := Finset.range N) (t := tile n N d t)
  refine le_trans (Nat.cast_le (α := ℝ) |>.mpr h) ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range N, (density n (edge N (i+1))*(edge N (i+1)-edge N i)/d + 3) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨a,b,_⟩ := block hN (Finset.mem_range.mp hi)
      refine (mesh_size b.le (div_pos hd (pos n (a.trans_lt b))) t).trans_eq ?_
      rw [div_div_eq_mul_div,mul_comm (edge N (i+1)-edge N i)]
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
        mul_comm (N:ℝ)]
      rfl

lemma fit (hN : 0 < N) (hd : 0 < d) (hc : hi n N/d+3*N ≤ m) (t : UnitI) :
    ∃ P : Grid m, points n N d t ⊆ marks P := by
  apply makeGrid
  · intro x hx
    obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a,b,c⟩ := block hN (Finset.mem_range.mp hi)
    exact Icc_subset_Icc a c (mesh_range b.le (div_pos hd (pos n (a.trans_lt b))) t.property x hx)
  · refine Finset.mem_biUnion.mpr ⟨N-1,Finset.mem_range.mpr (by omega),?_⟩
    simp [tile,mesh,Nat.sub_add_cancel hN,finish hN]
  · exact Nat.cast_le (α := ℝ) |>.mp ((size_bound hN hd n t).trans hc)

/-- The point determining the phase offset depends only on the test
coordinate, independently of the realized shift and of padding choices. -/
lemma lattice [NeZero m] (hN : 0 < N) (hd : 0 < d) (hc : hi n N/d+3*N ≤ m) :
    ∃ P : UnitI → Grid m, ∀ x ∈ UnitI, ∃ z : ℝ, ∀ t : UnitI,
      loss (n+2) (asPoint (P t)) x ≤ d^2*saw (t+z) := by
  choose P hP using fit hN hd hc
  refine ⟨P,?_⟩
  intro x hx
  obtain ⟨i,hi,hx'⟩ := covering hN hx
  obtain ⟨a,b,_⟩ := block hN (Finset.mem_range.mp hi)
  have hρ := pos n (a.trans_lt b)
  refine ⟨(x-edge N i)/(d/density n (edge N (i+1))),?_⟩
  intro t
  have hz : 0 ∈ marks (P t) := hP t (Finset.mem_biUnion.mpr
    ⟨0,Finset.mem_range.mpr hN,by simp [tile,mesh,start hN]⟩)
  have sub : tile n N d t i ⊆ marks (P t) := fun _ he =>
    hP t (Finset.mem_biUnion.mpr ⟨i,hi,he⟩)
  obtain ⟨u,hu,v,hv,hl,hr,hb,hg⟩ := mesh_bracket (div_pos hd hρ) t.property hx'
  refine (bracket_upper (P t) n hz (sub hu) (sub hv) hx hl hr hb).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hg (sq_nonneg _)).trans_eq ?_
  rw [← mul_assoc,← mul_pow,mul_div_cancel₀ _ hρ.ne']
