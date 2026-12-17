/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.MonotoneCone
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Headline statements: monotone free boundaries

* `DeSilvaJerisonCylinderStatement`: a local minimizer of `J(v; B) = ∫_B |∇v|² + 1_{v>0}` in a
  cylinder, monotone along the axis, whose (nonempty) free boundary stays away from the top and
  bottom, has a smooth free boundary that is a graph over the cross-section, with a gradient bound
  in the half-width cylinder (De Silva–Jerison (2011), Theorem 1.1).
* `MonotoneConeFlatStatement`: a one-homogeneous global minimizer, monotone along `e`, positive at
  `e` and vanishing near `-e`, is a half-plane solution; in particular the origin is a regular
  free-boundary point.

## References

* D. De Silva, *Existence and regularity of monotone solutions to a free boundary problem*, Amer. J.
  Math. 131 (2009), no. 2, 351–378; arXiv:math/0701416.
* D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
  (2011), no. 4, 538–555; arXiv:1009.4694.
-/

open Set InnerProductSpace
open scoped ContDiff Gradient

@[expose] public section

namespace EllipticBernoulli

/-- **Gradient bound for monotone free boundaries** (De Silva–Jerison (2011), Theorem 1.1). Let
`d ≥ 2` and `0 < ε < L`. There is `C > 0` such that, for every unit `e` and every `u ≥ 0`
continuous on the cylinder `C_L = cylinder e 1 L` and a local minimizer of
`J(v; B) = ∫_B |∇v|² + 1_{v>0}` in `C_L`, non-decreasing along `e`, whose free boundary is
nonempty and contained in `cylinder e 1 (L - ε)`: the free boundary is the graph
`{⟪x, e⟫ = φ x}` of a function `φ` that is `C^∞` on `C_L` and constant along `e`, with
`|∇φ| ≤ C` and `φ` `C`-Lipschitz on `cylinder e (1/2) L`.

The source states the result for a minimizer with fixed boundary data on the cylinder; here
minimality is local, which is weaker. The source omits the hypothesis that the free boundary is
nonempty, without which the statement fails for `u ≡ 0`. -/
def DeSilvaJerisonCylinderStatement : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {L ε : ℝ}, 0 < ε → ε < L → ∃ C > 0,
    ∀ {u : E d → ℝ} {e : E d}, ‖e‖ = 1 →
      ContinuousOn u (cylinder e 1 L) → (∀ x ∈ cylinder e 1 L, 0 ≤ u x) →
      IsLocalEnergyMinimizer (cylinder e 1 L) (fun _ ↦ 1) u →
      (∀ x ∈ cylinder e 1 L, ∀ s : ℝ, 0 ≤ s → x + s • e ∈ cylinder e 1 L → u x ≤ u (x + s • e)) →
      (freeBoundary u (cylinder e 1 L)).Nonempty →
      freeBoundary u (cylinder e 1 L) ⊆ cylinder e 1 (L - ε) →
      ∃ φ : E d → ℝ, ContDiffOn ℝ ∞ φ (cylinder e 1 L) ∧ (∀ x (s : ℝ), φ (x + s • e) = φ x) ∧
        freeBoundary u (cylinder e 1 L) = {x ∈ cylinder e 1 L | inner ℝ x e = φ x} ∧
        (∀ x ∈ cylinder e (1 / 2) L, ‖∇ φ x‖ ≤ C) ∧
        LipschitzOnWith (Real.toNNReal C) φ (cylinder e (1 / 2) L)

/-- **Monotone one-homogeneous minimizers are half-plane solutions** (a consequence of De
Silva–Jerison (2011), Theorem 1.1). Let `d ≥ 2` and let `U ≥ 0` be continuous, one-homogeneous and
a local minimizer of `J(v; B) = ∫_B |∇v|² + 1_{v>0}` in `ℝᵈ`. If `U` is non-decreasing along a unit
vector `e`, `U e > 0` and `-e ∉ closure {U > 0}`, then `U = (x · ν)₊` for a unit `ν`; in particular
the origin is a regular free-boundary point. -/
def MonotoneConeFlatStatement : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : E d → ℝ} {e : E d}, Continuous U → (∀ x, 0 ≤ U x) →
    IsLocalEnergyMinimizer univ (fun _ ↦ 1) U → (∀ t : ℝ, 0 < t → ∀ x, U (t • x) = t * U x) →
    ‖e‖ = 1 → (∀ x, ∀ s : ℝ, 0 ≤ s → U x ≤ U (x + s • e)) → 0 < U e →
    -e ∉ closure {x | 0 < U x} →
      IsRegularFreeBoundaryPoint univ U 0 ∧ ∃ ν : E d, ‖ν‖ = 1 ∧ ∀ x, U x = max (inner ℝ x ν) 0

end EllipticBernoulli
