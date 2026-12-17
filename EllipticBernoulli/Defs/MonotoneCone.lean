/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Singular
public import Mathlib.Analysis.Convex.Basic

/-!
# Cylinders and Lipschitz cones

* `cylinder e r L`: the open cylinder with unit axis `e`, radius `r` and half-height `L`, centred at
  the origin.
* `LipschitzConeFlatIn d`: every nonzero, nonnegative, continuous, one-homogeneous global
  minimizer of `∫ |∇v|² + 1_{v>0}` in `ℝᵈ`, monotone along `e`, whose positive phase is invariant
  under translations by an open convex cone `Γ ∋ e`, is a half-plane solution. For a positive phase
  that is the strict supergraph of an `M`-Lipschitz function in the direction `e`, take
  `Γ = {a · e > M |a'|}`.
-/

open Set Metric

@[expose] public noncomputable section

namespace EllipticBernoulli

variable {d : ℕ}

/-- The open cylinder `{x : |x - ⟪x, e⟫ e| < r, |⟪x, e⟫| < L}`. -/
def cylinder (e : E d) (r L : ℝ) : Set (E d) :=
  {x | ‖x - inner ℝ x e • e‖ < r ∧ |inner ℝ x e| < L}

/-- Every one-homogeneous global minimizer in `ℝᵈ` that is monotone along `e` and whose positive
phase is invariant under an open convex cone `Γ ∋ e` of translations is a half-plane solution. -/
def LipschitzConeFlatIn (d : ℕ) : Prop :=
  ∀ {U : E d → ℝ} {e : E d} {Γ : Set (E d)}, Continuous U → (∀ x, 0 ≤ U x) →
    IsLocalEnergyMinimizer univ (fun _ ↦ 1) U → (∀ t : ℝ, 0 < t → ∀ x, U (t • x) = t * U x) →
    (∃ x, 0 < U x) → IsOpen Γ → Convex ℝ Γ → (∀ t : ℝ, 0 < t → ∀ a ∈ Γ, t • a ∈ Γ) → e ∈ Γ →
    (∀ x, 0 < U x → ∀ a ∈ Γ, 0 < U (x + a)) → (∀ x, ∀ s : ℝ, 0 ≤ s → U x ≤ U (x + s • e)) →
    ∃ ν : E d, ‖ν‖ = 1 ∧ ∀ x, U x = max (inner ℝ x ν) 0

end EllipticBernoulli
