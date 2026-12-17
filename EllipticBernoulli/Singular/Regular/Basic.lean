/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Singular
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Regular free-boundary points: charts, openness, and a.e. bridges

* `isRegularFreeBoundaryPoint_of_chart`: if on an open `V ⊆ U` the function `u` is `max(F, 0)`
  for a smooth `F` with `|∇F| = 1` on `{F = 0}` and `ΔF = 0` on `{F > 0}`, then every
  free-boundary point of `u` in `V` is regular (the chart vanishes there automatically).
* `IsRegularFreeBoundaryPoint.exists_nhds`: the regular set is relatively open in the free
  boundary; `closure_singularSet_inter_subset`: the singular set is relatively closed in `U`.
* Bridges between the almost-everywhere notions of `Defs/Singular.lean` and their pointwise
  versions for continuous functions: `oneHomogeneousAE_iff`, `flatAE_iff`, `ae_nonneg_iff`,
  `not_ae_eq_zero_iff`.

## References

* B. Velichkov, *Regularity of the One-phase Free Boundaries*, Lecture Notes of the Unione
  Matematica Italiana 28, Springer, 2023, Chapter 10.
-/

open Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped ContDiff Gradient Laplacian

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-! ### Charts give regular points -/

/-- **A chart makes free-boundary points regular.** Let `V ⊆ U` be open and `F ∈ C^∞(V)` with
`u = max(F, 0)` on `V`, `|∇F| = 1` on `{F = 0} ∩ V` and `ΔF = 0` on `{F > 0} ∩ V`. Then every
free-boundary point `x ∈ V` of `u` in `U` is regular (and `F x = 0`). -/
theorem isRegularFreeBoundaryPoint_of_chart {U V : Set (E d)} {u F : E d → ℝ} (hV : IsOpen V)
    (hVU : V ⊆ U) (hF : ContDiffOn ℝ ∞ F V) (hu : ∀ y ∈ V, u y = max (F y) 0)
    (hgrad : ∀ y ∈ V, F y = 0 → ‖∇ F y‖ = 1) (hlap : ∀ y ∈ V, 0 < F y → Δ F y = 0) {x : E d}
    (hxV : x ∈ V) (hx : x ∈ freeBoundary u U) : IsRegularFreeBoundaryPoint U u x := by
  refine ⟨V, hV, hxV, hVU, F, hF, ?_, hu, hgrad, hlap⟩
  have hFc : ContinuousAt F x := (hF.continuousOn.mono subset_rfl).continuousAt (hV.mem_nhds hxV)
  rcases lt_trichotomy (F x) 0 with h | h | h
  · -- `u = 0` near `x`, so `x ∉ closure {u > 0}`
    exfalso
    have hW : ∀ᶠ y in 𝓝 x, y ∈ V ∧ F y < 0 :=
      (show ∀ᶠ y in 𝓝 x, y ∈ V from hV.mem_nhds hxV).and (hFc.eventually (gt_mem_nhds h))
    have hcl := frontier_subset_closure hx.1
    rw [mem_closure_iff_nhds] at hcl
    obtain ⟨y, hy, hyp⟩ := hcl _ hW
    have := hyp.2
    rw [hu y hy.1, max_eq_right hy.2.le] at this
    exact lt_irrefl _ this
  · exact h
  · -- `u > 0` near `x`, so `x ∈ interior {u > 0}`
    exfalso
    have hW : ∀ᶠ y in 𝓝 x, y ∈ V ∧ 0 < F y :=
      (show ∀ᶠ y in 𝓝 x, y ∈ V from hV.mem_nhds hxV).and (hFc.eventually (lt_mem_nhds h))
    apply hx.1.2
    refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset hW fun y hy ↦ ⟨hVU hy.1, ?_⟩)
    rw [hu y hy.1, max_eq_left hy.2.le]
    exact hy.2

/-! ### Openness of the regular set, closedness of the singular set -/

/-- **The regular set is relatively open in the free boundary**: a regular point has an open
neighbourhood all of whose free-boundary points are regular. -/
theorem IsRegularFreeBoundaryPoint.exists_nhds {U : Set (E d)} {u : E d → ℝ} {x : E d}
    (h : IsRegularFreeBoundaryPoint U u x) :
    ∃ V : Set (E d), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∀ y ∈ V, y ∈ freeBoundary u U → IsRegularFreeBoundaryPoint U u y := by
  obtain ⟨V, hV, hxV, hVU, F, hF, -, hu, hgrad, hlap⟩ := h
  exact ⟨V, hV, hxV, hVU, fun y hy hfb ↦
    isRegularFreeBoundaryPoint_of_chart hV hVU hF hu hgrad hlap hy hfb⟩

/-- The singular set lies in the free boundary. -/
theorem singularSet_subset_freeBoundary (U : Set (E d)) (u : E d → ℝ) :
    singularSet U u ⊆ freeBoundary u U := fun _ hx ↦ hx.1

/-- **The singular set is relatively closed in `U`**: `closure (singularSet U u) ∩ U ⊆
singularSet U u`. -/
theorem closure_singularSet_inter_subset (U : Set (E d)) (u : E d → ℝ) :
    closure (singularSet U u) ∩ U ⊆ singularSet U u := by
  rintro x ⟨hcl, hxU⟩
  have hfr : x ∈ frontier (posSet u U) :=
    closure_minimal (fun y (hy : y ∈ singularSet U u) ↦ hy.1.1) isClosed_frontier hcl
  refine ⟨⟨hfr, hxU⟩, fun hreg ↦ ?_⟩
  obtain ⟨V, hV, hxV, -, hreg'⟩ := hreg.exists_nhds
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 hcl V hV hxV
  exact hy.2 (hreg' y hyV hy.1)

/-- The singular set is closed in `U`: `singularSet U u = closure (singularSet U u) ∩ U`. -/
theorem singularSet_eq_closure_inter (U : Set (E d)) (u : E d → ℝ) :
    singularSet U u = closure (singularSet U u) ∩ U :=
  Subset.antisymm (fun _ hx ↦ ⟨subset_closure hx, hx.1.2⟩)
    (closure_singularSet_inter_subset U u)

/-! ### Almost everywhere versus pointwise, for continuous functions -/

/-- A closed set of full measure is everything. -/
private theorem eq_univ_of_ae {p : E d → Prop} (hp : IsClosed {x | p x})
    (h : ∀ᵐ x ∂(volume : Measure (E d)), p x) (x : E d) : p x := by
  have := (Measure.dense_of_ae h).closure_eq
  rw [hp.closure_eq] at this
  have hx : x ∈ {x | p x} := this ▸ mem_univ x
  exact hx

/-- For continuous `v`, a.e. nonnegativity is nonnegativity. -/
theorem ae_nonneg_iff {v : E d → ℝ} (hv : Continuous v) :
    (∀ᵐ x ∂(volume : Measure (E d)), 0 ≤ v x) ↔ ∀ x, 0 ≤ v x :=
  ⟨eq_univ_of_ae (isClosed_le continuous_const hv), fun h ↦ Eventually.of_forall h⟩

/-- For continuous `v`, `v = 0` a.e. iff `v = 0`. -/
theorem not_ae_eq_zero_iff {v : E d → ℝ} (hv : Continuous v) :
    ¬ v =ᵐ[volume] 0 ↔ v ≠ 0 := by
  rw [show (0 : E d → ℝ) = fun _ ↦ 0 from rfl, hv.ae_eq_iff_eq volume continuous_const]

/-- For continuous `v`, one-homogeneity a.e. is one-homogeneity. -/
theorem oneHomogeneousAE_iff {v : E d → ℝ} (hv : Continuous v) :
    OneHomogeneousAE v ↔ ∀ r : ℝ, 0 < r → ∀ x, v (r • x) = r * v x := by
  refine ⟨fun h r hr ↦ eq_univ_of_ae (isClosed_eq (hv.comp (continuous_const_smul r))
    (continuous_const.mul hv)) (h r hr), fun h r hr ↦ Eventually.of_forall (h r hr)⟩

/-- For continuous `v`, a.e. flatness is flatness. -/
theorem flatAE_iff {v : E d → ℝ} (hv : Continuous v) :
    FlatAE v ↔ ∃ e : E d, ‖e‖ = 1 ∧ ∀ x, v x = max (inner ℝ x e) 0 := by
  refine ⟨fun ⟨e, he, h⟩ ↦ ⟨e, he, eq_univ_of_ae (isClosed_eq hv (by fun_prop)) h⟩,
    fun ⟨e, he, h⟩ ↦ ⟨e, he, Eventually.of_forall h⟩⟩

/-- **Pointwise form of `HomogeneousMinimizersFlatIn`** for continuous functions. -/
theorem HomogeneousMinimizersFlatIn.flat {k : ℕ} (h : HomogeneousMinimizersFlatIn k)
    {v : E k → ℝ} (hv : Continuous v) (hnn : ∀ x, 0 ≤ v x)
    (hmin : IsLocalEnergyMinimizer univ (fun _ ↦ 1) v)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x, v (r • x) = r * v x) (hne : v ≠ 0) :
    ∃ e : E k, ‖e‖ = 1 ∧ ∀ x, v x = max (inner ℝ x e) 0 :=
  (flatAE_iff hv).1 (h v ((ae_nonneg_iff hv).2 hnn) hmin ((oneHomogeneousAE_iff hv).2 hhom)
    ((not_ae_eq_zero_iff hv).2 hne))

end EllipticBernoulli
