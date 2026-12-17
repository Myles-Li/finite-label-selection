import FiniteLabels.Upper
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.SpecificCodomains.Pi

noncomputable section
open Finset MeasureTheory
namespace FiniteLabels

variable {D : Type} [Fintype D]
/-- Compactness of the finite-dimensional convex hull. The number of terms
in the Caratheodory representation is not prescribed in advance. -/
theorem compact_hull {s : Set (D → ℝ)} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  let A (n : ℕ) := stdSimplex ℝ (Fin n) ×ˢ {z : Fin n → D → ℝ | ∀ i, z i ∈ s}
  let B (n : ℕ) (p : (Fin n → ℝ) × (Fin n → D → ℝ)) := ∑ i, p.1 i • p.2 i
  have hc (n : ℕ) : IsCompact (B n '' A n) :=
    ((isCompact_stdSimplex ℝ (Fin n)).prod (isCompact_pi_infinite fun _ => hs)).image
      (by unfold B; fun_prop)
  have eq : convexHull ℝ s =
      ⋃ n ∈ (range (Fintype.card D + 2)), B n '' A n := by
    ext x
    simp only [Set.mem_iUnion,mem_range,Set.mem_image]
    constructor
    · intro hx
      obtain ⟨ι,hι,z,w,hz,hi,hw,ht,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hn : Fintype.card ι ≤ Fintype.card D + 1 := by
        have h := hi.card_le_finrank_succ.trans (Nat.add_le_add_right
          (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1)
        simpa only [Module.finrank_pi] using h
      let e := (Fintype.equivFin ι).symm
      refine ⟨Fintype.card ι,by omega,⟨w ∘ e,z ∘ e⟩,⟨⟨fun i => (hw _).le,?_⟩,
        fun i => hz (Set.mem_range_self _)⟩,?_⟩
      · exact (Equiv.sum_comp e w).trans ht
      · exact (Equiv.sum_comp e (fun i => w i • z i)).trans he
    · rintro ⟨n,_,⟨w,z⟩,⟨⟨hw,ht⟩,hz⟩,rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw i) ht
        (fun i _ => subset_convexHull ℝ s (hz i))
  rw [eq]
  exact (finite_toSet _).isCompact_biUnion fun n _ => hc n

/-- Exact finite matching of all requested statistics of an arbitrary law.
Only the observable vector needs to be integrable. -/
theorem match_law {X Y : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (φ : Y → D → ℝ) (hc : IsCompact (Set.range φ)) (u : X → Y)
    (hint : ∀ i, Integrable (fun x => φ (u x) i) μ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (L : Lottery Ω) (R : Ω → Y),
      ∀ i, ∑ o, L.w o * φ (R o) i = ∫ x, φ (u x) i ∂μ := by
  have hm : (∫ x, φ (u x) ∂μ) ∈ convexHull ℝ (Set.range φ) :=
    (convex_convexHull _ _).integral_mem (compact_hull hc).isClosed
      (Filter.Eventually.of_forall fun x => subset_convexHull ℝ _ (Set.mem_range_self _))
      (integrable_pi_iff.mpr hint)
  obtain ⟨Ω,inst,w,v,hw,ht,hv,he⟩ := mem_convexHull_iff_exists_fintype.mp hm
  choose R hr using hv
  refine ⟨Ω,inst,⟨w,hw,ht⟩,R,fun i => ?_⟩
  have h := congrFun he i
  rw [eval_integral hint] at h
  simpa only [hr,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h
