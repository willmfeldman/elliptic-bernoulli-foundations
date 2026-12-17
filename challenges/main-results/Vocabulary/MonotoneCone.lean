/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import Vocabulary.Singular
public import Mathlib.Analysis.Convex.Basic

/-!
# Cylinders

Restates the definition `cylinder` of `EllipticBernoulli/Defs/MonotoneCone.lean`: the open
cylinder with unit axis `e`, radius `r` and half-height `L`, centred at the origin.
-/

open Set Metric

@[expose] public section

noncomputable section

namespace EllipticBernoulli

variable {d : ℕ}

/-- The open cylinder `{x : |x - ⟪x, e⟫ e| < r, |⟪x, e⟫| < L}`. -/
def cylinder (e : E d) (r L : ℝ) : Set (E d) :=
  {x | ‖x - inner ℝ x e • e‖ < r ∧ |inner ℝ x e| < L}

end EllipticBernoulli

end
