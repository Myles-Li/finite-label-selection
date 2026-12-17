import FiniteLabels.Supports

noncomputable section
open Finset Set
namespace FiniteLabels.Successive
variable {U : Curve} {n : ℕ} [NeZero n] (c : Chain U n)

def hinge (t w p : ℝ) := max (t*w-p) 0

/-- Splitting a ratio across adjacent slopes preserves the positive-part
transform at every slope knot. A zero proposal row needs no division. -/
lemma split_row {w p : ℝ} (hw : 0 ≤ w) (hp : 0 ≤ p) :
    ∃ f : Fin (n+1) → ℝ, (∀ i, 0 ≤ f i) ∧ ∑ i, f i = w ∧
      (∑ i, f i * (c.p i).t) ≤ p ∧
      ∀ j, (∑ i, f i * max ((c.p j).t - (c.p i).t) 0) = hinge (c.p j).t w p := by
  by_cases h : 3*w ≤ p
  · let l := Fin.last n
    have hl : (c.p l).t = 3 := c.last
    refine ⟨fun i => if i = l then w else 0, fun i => by dsimp;split <;> simp [hw],
      by simp,?_,?_⟩
    · simp only [ite_mul,zero_mul,sum_ite_eq',Finset.mem_univ,if_true,hl]
      linarith
    · intro j
      have e : (c.p j).t ≤ 3 := (c.p j).rng.2
      have he := (mul_le_mul_of_nonneg_right e hw).trans h
      simp [ite_mul,hl,max_eq_right (sub_nonpos.mpr e),hinge,max_eq_right (sub_nonpos.mpr he)]
  have hw' : 0 < w := lt_of_le_of_ne hw (by intro hz; apply h;rw [← hz,mul_zero];exact hp)
  obtain ⟨i,hl,hr⟩ := c.locate (t := p/w)
    ⟨div_nonneg hp hw, (div_le_iff₀ hw').mpr (le_of_not_ge h)⟩
  obtain ⟨u,hu,hu',he⟩ := Asymptotic.weights hl hr
  let a := (1-u)*w
  let b := u*w
  have ha : 0 ≤ a := mul_nonneg (sub_nonneg.mpr hu') hw
  have hb : 0 ≤ b := mul_nonneg hu hw
  have hs : a+b = w := by unfold a b;ring
  have he' : a*(c.p i.castSucc).t + b*(c.p i.succ).t = p := by
    unfold a b
    rw [div_eq_iff hw'.ne'] at he
    linarith only [he]
  let f (j : Fin (n+1)) := (if j = i.castSucc then a else 0) + (if j = i.succ then b else 0)
  have sumf (v : Fin (n+1) → ℝ) : ∑ j, f j*v j = a*v i.castSucc + b*v i.succ := by
    simp [f,add_mul,ite_mul,sum_add_distrib]
  refine ⟨f,fun j => add_nonneg (by split <;> simp [ha]) (by split <;> simp [hb]),
    by simpa [hs] using sumf (fun _ => 1), (sumf _).trans_le he'.le,fun j => ?_⟩
  rw [sumf,hinge]
  rcases le_or_gt j i.castSucc with hj|hj
  · have h1 := (c.mono hj).2
    have h2 := (c.mono (hj.trans Fin.castSucc_lt_succ.le)).2
    have hh := (le_div_iff₀ hw').mp (h1.trans hl)
    simp [max_eq_right (sub_nonpos.mpr h1),max_eq_right (sub_nonpos.mpr h2),
      max_eq_right (sub_nonpos.mpr hh)]
  · have h1 := (c.mono hj.le).2
    have h2 := (c.mono (show i.succ ≤ j by rw [Fin.le_def];simp;exact hj)).2
    have hh := (div_le_iff₀ hw').mp (hr.trans h2)
    rw [max_eq_left (sub_nonneg.mpr h1),max_eq_left (sub_nonneg.mpr h2),
      max_eq_left (sub_nonneg.mpr hh)]
    linarith only [he',congrArg (fun z => (c.p j).t*z) hs]
