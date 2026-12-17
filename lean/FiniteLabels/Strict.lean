import FiniteLabels.Route

open Set Filter Topology
noncomputable section
namespace FiniteLabels.Peak
variable {n m : ℕ} {a b c w z : ℝ}

def triple (n : ℕ) (a b c : ℝ) :=
  joinLine n b c (joinLine n a b (fun x => a^(n+1)-x^(n+1)))

def Improving (n m : ℕ) (c : ℝ) :=
  ∃ (t : ℝ) (f g : ℝ → ℝ), Nonempty (Route n m c f) ∧ Nonempty (Route n m c g) ∧
    0 < t ∧ t < 1 ∧ ∀ x ∈ Icc 0 c, (1-t)*f x + t*g x < 1

theorem initial_improvement (hn : 1 ≤ n) (h : Crest n 1 b w) (j : Crest n b c z) :
    Improving n 2 c := by
  let d := speed n w
  let A := drift n 1 d
  let B := drift n b (2/5)
  let R := triple n w z c
  have hw := h.left.trans h.lo
  have hwz := h.hi.trans j.lo
  have hz := hw.trans hwz
  have hb := h.lo.trans h.hi
  have hbc := j.lo.trans j.hi
  have r0 := ((Route.base n hw).append hwz).append j.hi
  have hr : Continuous R := r0.cont
  have hr0 : R 0 ≤ w^(n+1) := by simp [R,triple,joinLine,hw.le,hz.le]
  have hrw : R w ≤ 0 := by simp [R,triple,joinLine,hwz.le]
  have hrz : R z ≤ 0 := by simp [R,triple,joinLine,hwz.not_ge,err_right n hwz]
  have hh := flat_sign n w R hr hr0 c
  have hi := h.improve hn d (2/5) R hr hrw (middle_sign h hn) c
  have he := j.improve hn (2/5) 0 R hr hrz (last_sign h j hn) c
  have ca : ContinuousAt A 0 := (drift_der n 1 d).continuousAt
  have cb : ContinuousAt B 0 := (drift_der n b _).continuousAt
  have hA : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < A t :=
    (continuousAt_const.eventually_lt ca (by simp [A])).filter_mono nhdsWithin_le_nhds
  have hB : ∀ᶠ t in 𝓝[>] (0:ℝ), A t < B t :=
    (ca.eventually_lt cb (by simpa [A,B] using hb)).filter_mono nhdsWithin_le_nhds
  have hC : ∀ᶠ t in 𝓝[>] (0:ℝ), B t < c :=
    (cb.eventually_lt continuousAt_const (by simpa [B] using hbc)).filter_mono nhdsWithin_le_nhds
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 := (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have ht0 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht',ht0',ha,hb',hc,hf,hm,hl⟩ :=
    (ht.and (ht0.and (hA.and (hB.and (hC.and (hh.and (hi.and he))))))).exists
  refine ⟨t,triple n (A t) (B t) c,R,⟨((Route.base n ha).append hb').append hc⟩,
    ⟨r0⟩,ht0',ht',?_⟩
  intro x hx
  unfold triple joinLine
  split
  · split
    · exact hf x hx
    · exact hm x hx
  · have hlast := hl x hx
    rw [mixed,moving,show drift n c 0 t = c by simp [drift]] at hlast
    exact hlast

lemma enlarge (hn : 1 ≤ n) (imp : Improving n m a) (crest : Crest n a b w) :
    Improving n (m+1) b := by
  obtain ⟨t,f,g,⟨F⟩,⟨G⟩,ht0,ht1,hf⟩ := imp
  let A x := (1-t)*f x+t*g x
  have cA : Continuous A := (continuous_const.mul F.cont).add (continuous_const.mul G.cont)
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr F.stop_pos.le)
    cA.continuousOn
  have h1 : ∀ᶠ d in 𝓝[>] (1:ℝ), d^(n+1)*A x < 1 :=
    ((show Continuous (fun d : ℝ => d^(n+1)*A x) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by simpa using hf x hx)).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ d in 𝓝[>] (1:ℝ), d*a < b :=
    ((show Continuous (fun d : ℝ => d*a) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by simpa using crest.lo.trans crest.hi)).filter_mono nhdsWithin_le_nhds
  have h3 : ∀ᶠ d in 𝓝[>] (1:ℝ), 1 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hda,hdb⟩ := (h3.and (h1.and h2)).exists
  have hd' := zero_lt_one.trans hd
  have hbig : a < d*a := lt_mul_of_one_lt_left F.stop_pos hd
  let f' x := d^(n+1)*f (x/d)
  let g' x := d^(n+1)*g (x/d)
  refine ⟨t,joinLine n (d*a) b f',joinLine n (d*a) b g',
    ⟨(F.scale hd').append hdb⟩,⟨(G.scale hd').append hdb⟩,ht0,ht1,?_⟩
  intro u hu
  by_cases h : u ≤ d*a
  · have hh : A (u/d) ≤ A x := hm (show u/d ∈ Icc 0 a from
      ⟨div_nonneg hu.1 hd'.le,(div_le_iff₀' hd').mpr h⟩)
    simp only [joinLine,if_pos h,f',g']
    have ht := (mul_le_mul_of_nonneg_left hh (pow_pos hd' (n+1)).le).trans_lt hda
    unfold A at ht
    linarith
  · simp only [joinLine,if_neg h]
    have hu' : err n (d*a) b u < 1 := by
      rcases hu.2.eq_or_lt with he|he
      · rw [he,err_right n hdb];norm_num
      · exact (err_drop hn F.stop_pos.le hbig hdb he).trans_le (crest.upper hn hu.1)
    linarith
