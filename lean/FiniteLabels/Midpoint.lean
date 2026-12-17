import FiniteLabels.Unique

noncomputable section
open Set MeasureTheory
namespace FiniteLabels.Saddle

/-- A common quadratic correction controls the three branch functions.
At a midpoint choose the tangent of any active branch. -/
lemma dominates {a x : ℝ} (ha : a ∈ Icc 0 r) (_hx : x ∈ UnitI) :
    a^2-x^2 ≤ pairLoss a (b a) x ∧
    (x-a)*(b a-x) ≤ pairLoss a (b a) x ∧
    (x-b a)*(1-x) ≤ pairLoss a (b a) x := by
  have hab := (brow ha).le
  have hn := ha.1.trans hab
  have np := mul_nonneg (add_nonneg ha.1 hn) (le_max_right (x-a) 0)
  have nq := mul_nonneg (dn ha).le (le_max_right (x-b a) 0)
  refine ⟨by unfold pairLoss; linarith,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left (le_max_left (x-a) 0) (add_nonneg ha.1 hn)
    unfold pairLoss
    linarith
  · have h := mul_le_mul_of_nonneg_left (le_max_left (x-a) 0) (add_nonneg ha.1 hn)
    have h' := mul_le_mul_of_nonneg_left (le_max_left (x-b a) 0) (dn ha).le
    unfold pairLoss
    linarith

lemma tangent {c x : ℝ} (hc : c ∈ Icc 0 r) (hx : x ∈ UnitI) :
    ∃ s : ℝ, ∀ a ∈ Icc 0 r, pairLoss c (b c) x + s*(a-c) - (3/(4*r))*(a-c)^2 ≤
      pairLoss a (b a) x := by
  have hr := rp
  have hn : 0 ≤ 3/(4*r) := by positivity
  rcases le_total x c with h|h
  · refine ⟨2*c,fun a ha => le_trans ?_ (dominates ha hx).1⟩
    rw [first_pair (brow hc).le h]
    nlinarith [sq_nonneg (a-c),mul_nonneg hn (sq_nonneg (a-c))]
  rcases le_total x (b c) with h'|h'
  · refine ⟨(x-c)*(1-c)/(2*r)-(b c-x),fun a ha => le_trans ?_ (dominates ha hx).2.1⟩
    rw [middle_pair h h']
    have hz : 0 ≤ (a-c)^2*(1-x+a+2*c) :=
      mul_nonneg (sq_nonneg _) (by linarith [hx.2,ha.1,hc.1])
    unfold b
    field_simp
    linarith
  · refine ⟨-((1-c)*(1-x)/(2*r)),fun a ha => le_trans ?_ (dominates ha hx).2.2⟩
    rw [last_pair (brow hc).le h']
    have hz : 0 ≤ (a-c)^2*(4-x) := mul_nonneg (sq_nonneg _) (by linarith [hx.2])
    unfold b
    field_simp
    linarith

lemma quad_int (A B C c d : ℝ) :
    (∫ a in c-d/2..c+d/2, A+B*(a-c)+C*(a-c)^2) = d*A+C*d^3/12 := by
  have aux (t : ℝ) := cubic (A-B*c+C*c^2) (B-2*C*c) C 0 t
    (fun a => A+B*(a-c)+C*(a-c)^2) (by intro;ring)
  have hf : Continuous (fun a : ℝ => A+B*(a-c)+C*(a-c)^2) := by fun_prop
  have e := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 (c-d/2)) (hf.intervalIntegrable _ (c+d/2))
  rw [aux,aux] at e
  linarith

lemma mid_error {x c d : ℝ} (hx : x ∈ UnitI) (hd : 0 ≤ d)
    (ha : 0 ≤ c-d/2) (hb : c+d/2 ≤ r) :
    d*pairLoss c (b c) x - d^3/(16*r) ≤
      ∫ a in c-d/2..c+d/2, pairLoss a (b a) x := by
  obtain ⟨s,hs⟩ := tangent (c := c) ⟨by linarith,by linarith⟩ hx
  let f (a : ℝ) := pairLoss c (b c) x+s*(a-c)+(-(3/(4*r)))*(a-c)^2
  have cf : Continuous f := by unfold f;fun_prop
  have cg : Continuous fun a => pairLoss a (b a) x := by have := bc;unfold pairLoss;fun_prop
  have le (a : ℝ) (ha' : a ∈ Icc (c-d/2) (c+d/2)) : f a ≤ pairLoss a (b a) x := by
    simpa only [f,neg_mul,sub_eq_add_neg] using hs a ⟨ha.trans ha'.1,ha'.2.trans hb⟩
  have h := intervalIntegral.integral_mono_on (by linarith) (cf.intervalIntegrable (μ := volume) _ _)
    (cg.intervalIntegrable _ _) le
  unfold f at h
  rw [quad_int] at h
  exact le_trans (le_of_eq (by ring)) h

variable {s : ℕ} [NeZero s]

def width (s : ℕ) := r / (s:ℝ)
def mid (s : ℕ) (i : ℕ) := ((i:ℝ)+1/2)*width s

lemma width_pos (s : ℕ) [NeZero s] : 0 < width s :=
  div_pos rp (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s))
lemma widths (s : ℕ) [NeZero s] : (s:ℝ)*width s = r := mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne s)

lemma middle_bounds (i : Fin s) :
    0 ≤ mid s i - width s/2 ∧ mid s i + width s/2 ≤ r := by
  have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) (width_pos s).le
  have h1 := mul_le_mul_of_nonneg_right
    (show (i.val:ℝ) + 1 ≤ s by exact_mod_cast i.isLt) (width_pos s).le
  unfold mid
  constructor <;> linarith [widths s]

def coinUniform {s : ℕ} [NeZero s] : Lottery (Fin s) :=
  ⟨Hard.uniform s,Hard.uniform_nn,Hard.uniform_mass⟩

def mids (s : ℕ) [NeZero s] (i : Fin s) := draw (mid s i)

lemma mid_risk (s : ℕ) [NeZero s] {x : ℝ} (hx : x ∈ UnitI) :
    risk 2 (atomic coinUniform (mids s)) x ≤ V + r/(16*(s:ℝ)^2) := by
  let g := fun a => pairLoss a (b a) x
  let d := width s
  let xj (i : ℕ) := (i:ℝ)*d
  have cg : Continuous g := by unfold g pairLoss;have := bc;fun_prop
  have hi (i : Fin s) :
      d * loss 2 (mids s i) x - d^3/(16*r) ≤ ∫ a in xj i..xj (i.val+1), g a := by
    obtain ⟨ha,hb⟩ := middle_bounds i
    have e := mid_error hx (width_pos s).le ha hb
    have he : mid s i - width s/2 = xj i := by unfold xj mid d;ring
    have he' : mid s i + width s/2 = xj (i.val+1) := by unfold xj mid d;push_cast;ring
    have hc : mid s i ∈ Icc 0 r := by constructor <;> linarith [width_pos s]
    have hv : loss 2 (mids s i) x = g (mid s i) := by
      rw [mids,draw,path_value _ hx]
      simp [g,projIcc,max_eq_right hc.1,min_eq_right hc.2]
    rw [he,he'] at e
    rw [hv]
    exact e
  have t := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := xj) (n := s) (fun _ _ => cg.intervalIntegrable _ _)
  rw [← Fin.sum_univ_eq_sum_range,show xj 0 = 0 by simp [xj],show xj s = r from widths s] at hs
  rw [hs,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at t
  have hV := primal_bound x hx
  rw [risk_eq_mean hx,mean,div_le_iff₀ rp] at hV
  change (∫ a in (0:ℝ)..r, g a) ≤ V*r at hV
  rw [risk,atomic_integral]
  simp only [coinUniform,Hard.uniform,← Finset.mul_sum]
  have hr := rp
  have he : r * (1/(s:ℝ)) = d := by unfold d width;ring
  have he' : s*(d^3/(16*r)) = r*(r/(16*(s:ℝ)^2)) := by
    unfold d width;field_simp
  apply le_of_mul_le_mul_left _ rp
  rw [← mul_assoc,he,mul_add,← he']
  linarith
