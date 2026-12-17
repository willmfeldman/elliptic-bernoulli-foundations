/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Singular
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Headline statements: connectedness of the positive phase and the singular set

* `PosSetPreconnectedStatement`: the positive phase of a global minimizer of
  `J(v; B) = ∫_B |∇v|² + 1_{v>0}` in `ℝᵈ`, `d ≥ 2`, is connected (Edelen–Spolaor–Velichkov (2024),
  Theorem 2.3).
* `SingularSetDimensionStatement`: if every nonzero, nonnegative, one-homogeneous global minimizer
  in `ℝʲ` is flat for `1 ≤ j ≤ k`, then a local minimizer in an open `U ⊆ ℝᵈ` has no singular
  free-boundary points when `d ≤ k`, and its singular set has Hausdorff dimension at most
  `d - k - 1` when `k < d` (Weiss (1999), Federer's dimension reduction).

## References

* N. Edelen, L. Spolaor, B. Velichkov, *A strong maximum principle for minimizers of the one-phase
  Bernoulli problem*, Indiana Univ. Math. J. 73 (2024); arXiv:2205.00401.
* G. S. Weiss, *Partial regularity for a minimum problem with free boundary*, J. Geom. Anal. 9
  (1999), no. 2, 317–326.
* B. Velichkov, *Regularity of the One-phase Free Boundaries*, Lecture Notes of the Unione
  Matematica Italiana 28, Springer, 2023.
-/

open Set
open scoped ENNReal

@[expose] public section

namespace EllipticBernoulli

/-- **Connectedness of the positive phase** (Edelen–Spolaor–Velichkov (2024), Theorem 2.3). Let
`d ≥ 2` and let `u : ℝᵈ → ℝ` be continuous, non-negative, and a local minimizer of
`J(v; B) = ∫_B |∇v|² + 1_{v>0}` in `ℝᵈ`. Then `{u > 0}` is preconnected. -/
def PosSetPreconnectedStatement : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {u : E d → ℝ}, Continuous u → (∀ x, 0 ≤ u x) →
    IsLocalEnergyMinimizer univ (fun _ ↦ 1) u → IsPreconnected {x | 0 < u x}

/-- **Dimension of the singular set** (Weiss (1999); Velichkov, Chapter 10). Let `d ≥ 2`, and
suppose that for `1 ≤ j ≤ k` every nonzero, nonnegative, one-homogeneous global minimizer of
`∫ |∇v|² + 1_{v>0}` in `ℝʲ` is flat. Let `U ⊆ ℝᵈ` be open and `u` continuous, non-negative, and a
local minimizer of `J(v; B) = ∫_B |∇v|² + 1_{v>0}` in `U`. Then
* if `d ≤ k`, every free-boundary point of `u` in `U` is regular;
* if `k < d`, the singular set has Hausdorff dimension at most `d - k - 1`. -/
def SingularSetDimensionStatement : Prop :=
  ∀ {d k : ℕ}, 2 ≤ d → (∀ j, 1 ≤ j → j ≤ k → HomogeneousMinimizersFlatIn j) →
    ∀ {U : Set (E d)} {u : E d → ℝ}, IsOpen U → ContinuousOn u U → (∀ x ∈ U, 0 ≤ u x) →
      IsLocalEnergyMinimizer U (fun _ ↦ 1) u →
      (d ≤ k → singularSet U u = ∅) ∧
        (k < d → dimH (singularSet U u) ≤ ((d - k - 1 : ℕ) : ℝ≥0∞))

end EllipticBernoulli
