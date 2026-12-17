import FiniteLabels.Mixture
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology

/-! Separation proof of the finite rank allocation step. Mixing ordered
assignments is private randomization inside the encoder, not a public seed. -/
open Finset
noncomputable section
namespace FiniteLabels
variable {T : Type} [Fintype T]

lemma prefix_order {n : ℕ} (v a : Fin n → ℝ) (hv : Antitone v) (ha : ∀ i, 0 ≤ v i)
    (hp : ∀ i, (∑ j ∈ Iic i, a j) ≤ 0) :
    ∑ i, v i * a i ≤ 0 := by
  have ind (s : Finset (Fin n)) (hs : ∀ i j, i ≤ j → j ∈ s → i ∈ s) (c : ℝ)
      (hc : ∀ i ∈ s, c ≤ v i) : ∑ i ∈ s, (v i - c) * a i ≤ 0 := by
    induction s using Finset.strongInductionOn generalizing c with
    | _ s ih =>
      by_cases h : s.Nonempty
      · let j := s.max' h
        have hjs : j ∈ s := s.max'_mem h
        have he : s = Iic j :=
          ext fun i => ⟨fun hi => mem_Iic.mpr (le_max' _ _ hi),fun hi => hs i j (mem_Iic.mp hi) hjs⟩
        have hprev : Iio j ⊂ s := by
          rw [he]
          exact ⟨fun i h => mem_Iic.mpr (mem_Iio.mp h).le,
            fun hx => (lt_irrefl j) (mem_Iio.mp (hx (mem_Iic.mpr le_rfl)))⟩
        have hprevsum := ih (Iio j) hprev
          (fun _ _ hle hj => mem_Iio.mpr (hle.trans_lt (mem_Iio.mp hj)))
          (v j) (fun _ hi => hv (mem_Iio.mp hi).le)
        have hx : (∑ i ∈ s, (v i-v j)*a i) ≤ 0 := by
          rw [he,← Iio_insert,sum_insert (by simp)]
          simpa using hprevsum
        have hneg := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hc j hjs)) (hp j)
        rw [← he,mul_sum] at hneg
        refine le_trans ?_ (add_nonpos hx hneg)
        rw [← sum_add_distrib]
        exact le_of_eq (sum_congr rfl (fun i _ => by ring))
      · simp [not_nonempty_iff_eq_empty.mp h]
  simpa using ind univ (by simp) 0 (fun i _ => ha i)

abbrev OrderingOf (T : Type) [Fintype T] := Fin (Fintype.card T) ≃ T

/-- For each order we are free to choose a different feasible ordered
assignment A. If each assignment obeys all its own prefix tests, a convex
combination of assignments meets every token constraint simultaneously. -/
theorem allocate [DecidableEq T] (p : T → ℝ) (A : OrderingOf T → T → ℝ)
    (hp : ∀ (e : OrderingOf T) i, ∑ j ∈ Iic i, A e (e j) ≤ ∑ j ∈ Iic i, p (e j)) :
    ∃ (J : Type) (_ : Fintype J) (L : Lottery J) (E : J → OrderingOf T),
      ∀ i, (∑ a, L.w a * A (E a) i) ≤ p i := by
  classical
  have feasible : ¬ Disjoint (Set.Iic p) (convexHull ℝ (Set.range A)) := by
    intro dis
    obtain ⟨f,u,v,hu,huv,hv⟩ := geometric_hahn_banach_closed_compact
      (convex_Iic p) isClosed_Iic (convex_convexHull ℝ _) ((Set.finite_range A).isCompact_convexHull ℝ) dis
    let w (i : T) := f (Pi.single i 1)
    have hup : f p < u := hu p (Set.mem_Iic.mpr le_rfl)
    have hw (i : T) : 0 ≤ w i := by
      by_contra! h
      let c := (u - f p)/(-w i)
      have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hup.le) (neg_nonneg.mpr h.le)
      have hx := hu (p - c • Pi.single i 1)
        (Set.mem_Iic.mpr (sub_le_self _ (smul_nonneg hc (Pi.single_nonneg.mpr zero_le_one))))
      rw [map_sub,map_smul,smul_eq_mul] at hx
      have he : c * (-w i) = u - f p := div_mul_cancel₀ _ (neg_pos.mpr h).ne'
      change f p - c * w i < u at hx
      linarith
    let d := (Fintype.equivFin T).symm
    let e : OrderingOf T := (Tuple.sort (fun i => -w (d i))).trans d
    have hm : Antitone (fun i => w (e i)) := by
      intro i j hij
      exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -w (d i)) hij)
    have h := prefix_order (fun i => w (e i)) (fun i => A e (e i) - p (e i))
      hm (fun i => hw _) (fun i => by rw [sum_sub_distrib]; exact sub_nonpos.mpr (hp e i))
    have form (x : T → ℝ) : f x = ∑ i, w (e i) * x (e i) := by
      calc
        _ = f (∑ i, x i • (Pi.single i (1:ℝ) : T → ℝ)) := by
          congr 1
          ext j
          simp [Finset.sum_apply,Pi.single_apply]
        _ = ∑ i, w i * x i := by simp [map_sum,w,mul_comm]
        _ = _ := (Equiv.sum_comp e (fun i => w i * x i)).symm
    have hv' := hv (A e) (subset_convexHull ℝ _ (Set.mem_range_self e))
    simp only [mul_sub,sum_sub_distrib] at h
    rw [← form (A e),← form p] at h
    linarith
  obtain ⟨z,hzp,hz⟩ := Set.not_disjoint_iff.mp feasible
  obtain ⟨J,hJ,w,y,hw,ht,hy,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hz
  choose E he using hy
  refine ⟨J,hJ,⟨w,hw,ht⟩,E,fun i => ?_⟩
  change (∑ a, w a * A (E a) i) ≤ p i
  simp only [he]
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using (show (∑ a, w a • y a) i ≤ p i from hzp i)
