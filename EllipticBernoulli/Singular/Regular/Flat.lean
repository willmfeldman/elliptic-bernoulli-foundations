/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Singular
import EllipticBernoulli.Singular.Regular.Basic
import EllipticBernoulli.Singular.Regular.Epsilon
import EllipticBernoulli.Singular.Compactness.Homogeneity

/-!
# No singular points in low dimensions

`singularSet_eq_empty_of_flatIn`: the `d ≤ k` half of `SingularSetDimensionStatement`. If every
nonzero, nonnegative, one-homogeneous global minimizer in `ℝᵈ` is flat
(`HomogeneousMinimizersFlatIn d`), then a local minimizer in `U ⊆ ℝᵈ` has no singular
free-boundary points: a blow-up at a free-boundary point is a nonzero one-homogeneous global
minimizer (`exists_blowup_limit_homogeneous`), hence flat (a.e., so everywhere by continuity), and a
flat blow-up makes the point regular (`isRegularFreeBoundaryPoint_of_isBlowupLimit`).

## References

* G. S. Weiss, *Partial regularity for a minimum problem with free boundary*, J. Geom. Anal. 9
  (1999), no. 2, 317–326.
* B. Velichkov, *Regularity of the One-phase Free Boundaries*, Lecture Notes of the Unione
  Matematica Italiana 28, Springer, 2023, Chapter 10.
-/

open Set Filter Topology Metric InnerProductSpace

public section

namespace EllipticBernoulli

/-- **Every free-boundary point is regular when homogeneous minimizers in `ℝᵈ` are flat.** -/
theorem isRegularFreeBoundaryPoint_of_flatIn {d : ℕ} (hd : 2 ≤ d)
    (hflat : HomogeneousMinimizersFlatIn d) {U : Set (E d)} {u : E d → ℝ} (hU : IsOpen U)
    (hc : ContinuousOn u U) (hnn : ∀ x ∈ U, 0 ≤ u x)
    (hmin : IsLocalEnergyMinimizer U (fun _ ↦ 1) u) {x : E d} (hx : x ∈ freeBoundary u U) :
    IsRegularFreeBoundaryPoint U u x := by
  set r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) with hrdef
  have hr : ∀ n, 0 < r n := fun n ↦ by positivity
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, hφ, u₀, L, hL, hconv, hmin₀, hnn₀, -, hfb, hhom⟩ :=
    exists_blowup_limit_homogeneous hd hU hc hnn hmin hx hr hr0
  have hne : u₀ ≠ 0 := by
    intro h
    obtain ⟨y, -, hy⟩ :=
      mem_closure_iff.1 (frontier_subset_closure hfb.1) univ isOpen_univ (mem_univ _)
    have := hy.2
    rw [h] at this
    exact lt_irrefl _ this
  obtain ⟨e, he, heq⟩ := hflat.flat hL.continuous hnn₀ hmin₀ hhom hne
  refine isRegularFreeBoundaryPoint_of_isBlowupLimit hd hU hc hnn hmin hx he
    ⟨fun n ↦ r (φ n), fun n ↦ hr _, hr0.comp hφ.tendsto_atTop, ?_⟩
  rw [show (fun y ↦ max (inner ℝ y e) 0) = u₀ from (funext heq).symm]
  exact hconv

/-- **No singular points in low dimensions** (the `d ≤ k` half of
`SingularSetDimensionStatement`; Weiss (1999), Velichkov, Chapter 10). Let `d ≥ 2`, and suppose
that for `1 ≤ j ≤ k` every nonzero, nonnegative, one-homogeneous global minimizer in `ℝʲ` is flat.
If `d ≤ k`, then a continuous, nonnegative local minimizer `u` in an open `U ⊆ ℝᵈ` has no singular
free-boundary points. Only the case `j = d` of the hypothesis is used. -/
theorem singularSet_eq_empty_of_flatIn {d k : ℕ} (hd : 2 ≤ d)
    (hflat : ∀ j, 1 ≤ j → j ≤ k → HomogeneousMinimizersFlatIn j) {U : Set (E d)}
    {u : E d → ℝ} (hU : IsOpen U) (hc : ContinuousOn u U) (hnn : ∀ x ∈ U, 0 ≤ u x)
    (hmin : IsLocalEnergyMinimizer U (fun _ ↦ 1) u) (hdk : d ≤ k) :
    singularSet U u = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hx ↦ hx.2 <|
    isRegularFreeBoundaryPoint_of_flatIn hd (hflat d (by omega) hdk) hU hc hnn hmin hx.1

end EllipticBernoulli
