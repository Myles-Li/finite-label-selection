import FiniteLabels.Curvature

noncomputable section
open Set
namespace FiniteLabels.Successive

/-- A convex envelope with bounded supporting slopes, including endpoints. -/
def Supports (K : ℝ → ℝ) (x t : ℝ) :=
  ∀ y ∈ UnitI, K x + t*(y-x) ≤ K y

structure Curve where
  K : ℝ → ℝ
  cont : Continuous K
  plane : ∀ x ∈ UnitI, ∃ t ∈ Icc (0:ℝ) 3, Supports K x t

variable (U : Curve)

lemma interpolation {x y t : ℝ} (hx : x ∈ UnitI) (hy : y ∈ UnitI) (ht : t ∈ UnitI) :
    U.K ((1-t)*x+t*y) ≤ (1-t)*U.K x+t*U.K y := by
  have hz : (1-t)*x+t*y ∈ UnitI := by
    simpa only [smul_eq_mul] using (convex_Icc (0:ℝ) 1) hx hy
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  obtain ⟨s,_,h⟩ := U.plane _ hz
  linarith only [mul_le_mul_of_nonneg_left (h x hx) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (h y hy) ht.1]

lemma monotone_planes {x y t s : ℝ} (hx : x ∈ UnitI) (hy : y ∈ UnitI)
    (h : Supports U.K x t) (g : Supports U.K y s) (hl : x < y) : t ≤ s := by
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hl)
  linarith [h y hy,g x hx]

/-- Minimizing a strictly convex perturbation locates a point on the
entire subgradient graph, including vertical pieces and both endpoints. -/
lemma proximal (a : ℝ) :
    ∃ x ∈ UnitI, Supports U.K x (3*(a-x)) := by
  let F (z : ℝ) := U.K z + 3/2*(z-a)^2
  have hc : Continuous F := U.cont.add (by fun_prop)
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) hc.continuousOn
  refine ⟨x,hx,?_⟩
  intro y hy
  have aux (t : ℝ) (ht : t ∈ UnitI) (hp : 0 < t) :
      U.K x + 3*(a-x)*(y-x) ≤ U.K y + t*(3/2*(y-x)^2) := by
    have hz : (1-t)*x+t*y ∈ UnitI := by
      simpa only [smul_eq_mul] using (convex_Icc (0:ℝ) 1) hx hy
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hc' : F x ≤ F ((1-t)*x+t*y) := hm hz
    unfold F at hc'
    apply le_of_mul_le_mul_left _ hp
    linarith only [hc',interpolation U hx hy ht]
  by_contra! bad
  let b := 3/2*(y-x)^2
  have hb : 0 ≤ b := by unfold b;positivity
  let D := U.K x + 3*(a-x)*(y-x) - U.K y
  have hD : 0 < D := sub_pos.mpr bad
  obtain ⟨t,ht,h⟩ := exists_between (lt_min (by norm_num : (0:ℝ)<1)
    (div_pos hD (by positivity : 0 < b+1)))
  have hl := (lt_div_iff₀ (by positivity : 0 < b+1)).mp (lt_min_iff.mp h).2
  have hr : D ≤ t*b := sub_le_iff_le_add'.mpr (aux t ⟨ht.le,(lt_min_iff.mp h).1.le⟩ ht)
  linarith

structure Knot (U : Curve) where
  x : ℝ
  t : ℝ
  dom : x ∈ UnitI
  rng : t ∈ Icc (0:ℝ) 3
  line : Supports U.K x t

lemma graph {a : ℝ} (ha : a ∈ Icc (0:ℝ) 2) :
    ∃ p : Knot U, p.t/3 + p.x = a := by
  obtain ⟨x,hx,h⟩ := proximal U a
  have lo : 0 ≤ 3*(a-x) := by
    rcases hx.1.eq_or_lt with e|e
    · linarith [ha.1]
    obtain ⟨s,hs,h0⟩ := U.plane 0 ⟨le_rfl,zero_le_one⟩
    exact hs.1.trans (monotone_planes U ⟨le_rfl,zero_le_one⟩ hx h0 h e)
  have hi : 3*(a-x) ≤ 3 := by
    rcases hx.2.eq_or_lt with e|e
    · linarith [ha.2]
    obtain ⟨s,hs,h1⟩ := U.plane 1 ⟨zero_le_one,le_rfl⟩
    exact (monotone_planes U hx ⟨zero_le_one,le_rfl⟩ h h1 e).trans hs.2
  refine ⟨⟨x,_,hx,⟨lo,hi⟩,h⟩,?_⟩
  dsimp;ring

lemma knot_order (p q : Knot U) (hle : p.t/3+p.x ≤ q.t/3+q.x) :
    p.x ≤ q.x ∧ p.t ≤ q.t := by
  rcases lt_trichotomy p.x q.x with h|h|h
  · exact ⟨h.le,monotone_planes U p.dom q.dom p.line q.line h⟩
  · exact ⟨h.le,by linarith⟩
  · linarith [monotone_planes U q.dom p.dom q.line p.line h]

variable {n : ℕ} [NeZero n]

structure Chain (U : Curve) (n : ℕ) where
  p : Fin (n+1) → Knot U
  along : ∀ i, (p i).t/3 + (p i).x = 2*(i.val:ℝ)/n

def chain (n : ℕ) [NeZero n] : Chain U n := by
  have hs (i : Fin (n+1)) : 2*(i.val:ℝ)/n ∈ Icc (0:ℝ) 2 := by
    have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    exact ⟨by positivity,(div_le_iff₀ hn).mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (show i.val ≤ n by omega)) (by norm_num))⟩
  exact ⟨fun i => (graph U (hs i)).choose,fun i => (graph U (hs i)).choose_spec⟩

variable {U} (c : Chain U n)

omit [NeZero n] in
lemma Chain.mono {i j} (h : i ≤ j) : (c.p i).x ≤ (c.p j).x ∧ (c.p i).t ≤ (c.p j).t := by
  apply knot_order
  rw [c.along,c.along]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (Fin.le_def.mp h)) (by norm_num)) (by positivity)

omit [NeZero n] in
lemma Chain.first : (c.p 0).t = 0 := by
  have h := c.along 0
  simp at h
  linarith [(c.p 0).dom.1,(c.p 0).rng.1]

lemma Chain.last : (c.p (Fin.last n)).t = 3 := by
  have h := c.along (Fin.last n)
  rw [Fin.val_last,mul_div_cancel_right₀ _ (by exact_mod_cast NeZero.ne n)] at h
  linarith [(c.p (Fin.last n)).dom.2,(c.p (Fin.last n)).rng.2]

omit [NeZero n] in
lemma Chain.step (i : Fin n) :
    ((c.p i.succ).t-(c.p i.castSucc).t)/3 + ((c.p i.succ).x-(c.p i.castSucc).x) = 2/n := by
  have e := congrArg₂ (· - ·) (c.along i.succ) (c.along i.castSucc)
  simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one,← sub_div] at e
  ring_nf at e ⊢
  linarith

lemma Chain.locate {t : ℝ} (ht : t ∈ Icc (0:ℝ) 3) :
    ∃ i : Fin n, (c.p i.castSucc).t ≤ t ∧ t ≤ (c.p i.succ).t := by
  classical
  rcases ht.1.eq_or_lt with e|e
  · refine ⟨0,?_,by linarith [(c.p (0 : Fin n).succ).rng.1]⟩
    change (c.p 0).t ≤ t
    rw [c.first,e]
  let S := Finset.univ.filter fun j => t ≤ (c.p j).t
  have hn : S.Nonempty := ⟨Fin.last n,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,c.last.symm ▸ ht.2⟩⟩
  let j := S.min' hn
  have hj : t ≤ (c.p j).t := (Finset.mem_filter.mp (S.min'_mem hn)).2
  have h0 : j ≠ 0 := by intro he;rw [he,c.first] at hj;linarith
  obtain ⟨i,hi⟩ := Fin.exists_succ_eq_of_ne_zero h0
  refine ⟨i,?_,by rw [hi];exact hj⟩
  by_contra! h
  have h' : j ≤ i.castSucc := S.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.le⟩)
  rw [← hi] at h'
  exact Fin.castSucc_lt_succ.not_ge h'
