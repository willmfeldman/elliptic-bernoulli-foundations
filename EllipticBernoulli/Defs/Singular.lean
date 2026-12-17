/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Variational
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Regular and singular free-boundary points

* `IsRegularFreeBoundaryPoint U u x`: near `x`, `u = max(F, 0)` for a smooth `F` with `F x = 0`,
  `|∇F| = 1` on `{F = 0}` and `ΔF = 0` on `{F > 0}`.
* `singularSet U u`: the free-boundary points of `u` in `U` that are not regular.
* `OneHomogeneousAE`, `FlatAE`, `HomogeneousMinimizersFlatIn k`: the almost-everywhere
  formulation of "every nonzero, nonnegative, one-homogeneous global minimizer of
  `∫ |∇v|² + 1_{v>0}` in `ℝᵏ` is a half-plane solution `(x · e)₊`". This is the hypothesis of
  Federer's dimension reduction for the singular set (Weiss (1999)).

The coefficient is `Q ≡ 1` throughout.

## References

* G. S. Weiss, *Partial regularity for a minimum problem with free boundary*, J. Geom. Anal. 9
  (1999), no. 2, 317–326.
* B. Velichkov, *Regularity of the One-phase Free Boundaries*, Lecture Notes of the Unione
  Matematica Italiana 28, Springer, 2023.
-/

open Set Metric MeasureTheory InnerProductSpace
open scoped ContDiff Gradient Laplacian

@[expose] public noncomputable section

namespace EllipticBernoulli

variable {d : ℕ}

/-- `x` is a regular free-boundary point of `u` in `U`: there are an open `V ∋ x`, `V ⊆ U`, and
`F ∈ C^∞(V)` with `F x = 0`, `u = max(F, 0)` on `V`, `|∇F| = 1` on `{F = 0} ∩ V` and `ΔF = 0` on
`{F > 0} ∩ V`. -/
def IsRegularFreeBoundaryPoint (U : Set (E d)) (u : E d → ℝ) (x : E d) : Prop :=
  ∃ V : Set (E d), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∃ F : E d → ℝ, ContDiffOn ℝ ∞ F V ∧ F x = 0 ∧
    (∀ y ∈ V, u y = max (F y) 0) ∧ (∀ y ∈ V, F y = 0 → ‖∇ F y‖ = 1) ∧
    (∀ y ∈ V, 0 < F y → Δ F y = 0)

/-- The singular set of `u` in `U`: free-boundary points that are not regular. -/
def singularSet (U : Set (E d)) (u : E d → ℝ) : Set (E d) :=
  {x | x ∈ freeBoundary u U ∧ ¬ IsRegularFreeBoundaryPoint U u x}

/-- One-homogeneity almost everywhere, for each dilation factor: for every `r > 0`,
`u (r x) = r u x` for almost every `x`. -/
def OneHomogeneousAE (u : E d → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᵐ x ∂(volume : Measure (E d)), u (r • x) = r * u x

/-- Flatness almost everywhere: `u x = max ⟪x, e⟫ 0` for almost every `x`, for some unit
vector `e`. -/
def FlatAE (u : E d → ℝ) : Prop :=
  ∃ e : E d, ‖e‖ = 1 ∧ ∀ᵐ x ∂(volume : Measure (E d)), u x = max (inner ℝ x e) 0

/-- Every nonzero, nonnegative, one-homogeneous global minimizer of `∫ |∇v|² + 1_{v>0}` in `ℝᵏ` is
flat (almost everywhere formulation). -/
def HomogeneousMinimizersFlatIn (k : ℕ) : Prop :=
  ∀ v : E k → ℝ, (∀ᵐ x ∂(volume : Measure (E k)), 0 ≤ v x) →
    IsLocalEnergyMinimizer univ (fun _ ↦ 1) v → OneHomogeneousAE v → ¬ v =ᵐ[volume] 0 →
      FlatAE v

/-- For an open domain, the free boundary is the part of the frontier of `{u > 0}` in `U`. -/
theorem freeBoundary_eq_inter_frontier {U : Set (E d)} (hU : IsOpen U) (u : E d → ℝ) :
    freeBoundary u U = U ∩ frontier {x | 0 < u x} := by
  have h : posSet u U = {x | 0 < u x} ∩ U := by
    ext x; simp [posSet, and_comm]
  rw [freeBoundary, h, frontier_inter_open_inter hU, inter_comm]

end EllipticBernoulli
