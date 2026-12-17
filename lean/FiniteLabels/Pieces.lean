import FiniteLabels.Midpoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
open Set MeasureTheory
namespace FiniteLabels.Saddle

/-- A linear combination of hinges is affine between its breakpoints. -/
def affineBetween (f : ℝ → ℝ) (a b : ℝ) :=
  ∃ s t : ℝ, ∀ x ∈ Icc a b, f x = s*x+t

variable {a z : ℝ}
lemma affineBetween.add {f g} (hf : affineBetween f a z) (hg : affineBetween g a z) :
    affineBetween (fun x => f x + g x) a z := by
  obtain ⟨s,t,hf⟩ := hf
  obtain ⟨u,v,hg⟩ := hg
  exact ⟨s+u,t+v,fun x hx => by dsimp; rw [hf x hx,hg x hx];ring⟩

lemma affineBetween.mul {f} (hf : affineBetween f a z) (w : ℝ) :
    affineBetween (fun x => w * f x) a z := by
  obtain ⟨s,t,hf⟩ := hf
  exact ⟨w*s,w*t,fun x hx => by dsimp; rw [hf x hx];ring⟩

lemma hinge_affine {u : ℝ} (h : u ∉ Ioo a z) :
    affineBetween (fun x => max (x-u) 0) a z := by
  rcases le_or_gt u a with h1|h1
  · exact ⟨1,-u,fun x hx => by dsimp; rw [max_eq_left (sub_nonneg.mpr (h1.trans hx.1))];ring⟩
  · have h2 : z ≤ u := le_of_not_gt fun hu => h ⟨h1,hu⟩
    exact ⟨0,0,fun x hx => by dsimp; rw [max_eq_right (sub_nonpos.mpr (hx.2.trans h2))];ring⟩

lemma kernel_affine (p : Space 3) (h1 : first p ∉ Ioo a z) (h2 : second p ∉ Ioo a z) :
    affineBetween (fun x => kernel p x+x^2) a z := by
  obtain ⟨s,t,he⟩ := ((hinge_affine h1).mul (first p+second p)).add
    ((hinge_affine h2).mul (1-first p))
  refine ⟨s,t+(first p)^2,fun x hx => ?_⟩
  unfold kernel pairLoss
  linarith [he x hx]

variable {Ω : Type} [Fintype Ω] (L : Lottery Ω) (p : Ω → Space 3)
def boundaries : Finset ℝ :=
  (Finset.univ.image (fun i => first (p i))) ∪ (Finset.univ.image (fun i => second (p i)))

lemma count_boundaries : (boundaries p).card ≤ 2*Fintype.card Ω := by
  unfold boundaries
  exact (Finset.card_union_le _ _).trans (by
    rw [two_mul]
    exact Nat.add_le_add (Finset.card_image_le.trans_eq Finset.card_univ)
      (Finset.card_image_le.trans_eq Finset.card_univ))

def curve (x : ℝ) := ∑ i, L.w i * kernel (p i) x

lemma curve_cont : Continuous (curve L p) := by
  unfold curve
  refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
  unfold kernel pairLoss
  fun_prop

lemma curve_eq {x : ℝ} (hx : x ∈ UnitI) : curve L p x = risk 2 (atomic L p) x := by
  rw [risk,atomic_integral]
  exact Finset.sum_congr rfl fun i _ => congrArg (L.w i * ·) (kern (p i) hx)

lemma curve_affine (hd : ∀ t ∈ boundaries p, t ∉ Ioo a z) :
    affineBetween (fun x => curve L p x + x^2) a z := by
  have h (i : Ω) := kernel_affine (p i)
    (hd _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    (hd _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  unfold affineBetween at h
  choose s t he using h
  refine ⟨∑ i, L.w i*s i,∑ i,L.w i*t i,fun x hx => ?_⟩
  have heq := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => congrArg (L.w i * ·) (he i x hx))
  simp only [mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul,L.mass,one_mul] at heq
  exact heq

lemma local_gap {f : ℝ → ℝ} {W : ℝ} (haz : a ≤ z)
    (haff : affineBetween (fun x => f x+x^2) a z) (hw : ∀ x ∈ Icc a z, f x ≤ W) :
    (z-a)^3/12 ≤ ∫ x in a..z, W-f x := by
  obtain ⟨s,t,he⟩ := haff
  let c := (a+z)/2
  have hc : c ∈ Icc a z := ⟨by unfold c;linarith,by unfold c;linarith⟩
  have eq : EqOn (fun x => W-f x)
      (fun x => W-f c + (2*c-s)*(x-c)+1*(x-c)^2) (uIcc a z) := by
    rw [uIcc_of_le haz]
    intro x hx
    dsimp
    linarith [he x hx, he c hc]
  have hh := quad_int (W-f c) (2*c-s) 1 c (z-a)
  rw [show c-(z-a)/2 = a by unfold c;ring,show c+(z-a)/2 = z by unfold c;ring] at hh
  rw [intervalIntegral.integral_congr eq,hh]
  linarith [mul_nonneg (sub_nonneg.mpr haz) (sub_nonneg.mpr (hw c hc))]

/-- Use a common tangent to the cubic, avoiding a list of cell lengths. -/
lemma split_bound {f : ℝ → ℝ} {W : ℝ} (hf : Continuous f) (S : Finset ℝ)
    (hpiece : ∀ u v, (∀ t ∈ S, t ∉ Ioo u v) → affineBetween (fun x => f x+x^2) u v)
    (d : ℝ) (hd : 0 ≤ d) (haz : a ≤ z) (hw : ∀ x ∈ Icc a z, f x ≤ W) :
    (3*d^2*(z-a)-2*d^3*((S.filter (· ∈ Ioo a z)).card+1:ℝ))/12 ≤ ∫ x in a..z, W-f x := by
  let N (a z : ℝ) := (S.filter (· ∈ Ioo a z)).card
  suffices ∀ n : ℕ, N a z ≤ n →
      (3*d^2*(z-a)-2*d^3*((N a z:ℝ)+1))/12 ≤ ∫ x in a..z, W-f x from this _ le_rfl
  intro n
  induction n generalizing a z with
  | zero =>
    intro h
    have hh (t) (ht : t ∈ S) (he : t ∈ Ioo a z) : False :=
      (Nat.not_lt_of_le h) (Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,he⟩⟩)
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero]
    refine le_trans ?_ (local_gap haz (hpiece a z hh) hw)
    linarith [mul_nonneg (sq_nonneg (z-a-d)) (show 0 ≤ z-a+2*d by linarith)]
  | succ n ih =>
    intro hn
    by_cases hn' : N a z ≤ n
    · exact ih haz hw hn'
    have hp : 0 < N a z := by omega
    obtain ⟨b,hb⟩ := Finset.card_pos.mp hp
    have ht := Finset.mem_filter.mp hb
    have h1 := ht.2.1
    have h2 := ht.2.2
    let A := S.filter (· ∈ Ioo a b)
    let B := S.filter (· ∈ Ioo b z)
    have dis : Disjoint A B := Finset.disjoint_left.mpr fun _ i j =>
      (Finset.mem_filter.mp i).2.2.not_ge (Finset.mem_filter.mp j).2.1.le
    have hs : A ∪ B ⊆ (S.filter (· ∈ Ioo a z)).erase b := by
      intro t h
      rcases Finset.mem_union.mp h with g|g
      · obtain ⟨h0,h3,h4⟩ := Finset.mem_filter.mp g
        exact Finset.mem_erase.mpr ⟨h4.ne,Finset.mem_filter.mpr ⟨h0,h3,h4.trans h2⟩⟩
      · obtain ⟨h0,h3,h4⟩ := Finset.mem_filter.mp g
        exact Finset.mem_erase.mpr ⟨h3.ne',Finset.mem_filter.mpr ⟨h0,h1.trans h3,h4⟩⟩
    have hc := Finset.card_le_card hs
    rw [Finset.card_union_of_disjoint dis,Finset.card_erase_of_mem hb] at hc
    change N a b + N b z ≤ N a z - 1 at hc
    have hL := ih h1.le (fun x hx => hw x ⟨hx.1,hx.2.trans h2.le⟩) (by omega)
    have hR := ih h2.le (fun x hx => hw x ⟨h1.le.trans hx.1,hx.2⟩) (by omega)
    have hg : Continuous (fun x => W-f x) := continuous_const.sub hf
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable a b)
      (hg.intervalIntegrable b z)]
    have e : (N a b:ℝ) + N b z + 1 ≤ N a z := by exact_mod_cast (show N a b + N b z + 1 ≤ N a z by omega)
    linarith only [hL,hR,mul_le_mul_of_nonneg_left e (show 0 ≤ d^3 by positivity)]
