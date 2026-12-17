/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Variational
public import EllipticBernoulli.Basic.Setting
import EllipticBernoulli.Lipschitz.Estimate
import EllipticBernoulli.Lipschitz.LinearGrowth
import EllipticBernoulli.Variational.OneSided
import EllipticBernoulli.Viscosity.Harmonic
import EllipticBernoulli.Viscosity.Local

/-!
# Universal Lipschitz bound for minimizers (Alt–Caffarelli, Corollary 3.3)

Let `Q ≡ 1`, `U` open, `u ≥ 0` continuous on `U` and a local energy minimizer in `U`. Near a zero of
`u` the minimizer is Lipschitz with a constant depending on `d` only, and it grows at most linearly
away from the zero.

## Main results

* `exists_lipschitzOnWith_of_isLocalEnergyMinimizer`: the core estimate. If `u` vanishes at a point
  of `B̄_ρ(x)`, `ρ ≤ s` and `B̄_{4s+ρ}(x) ⊆ U`, then `u ≤ C (2s + ρ)` on `B_{2s}(x)` and `u` is
  `C`-Lipschitz on `B_s(x)`.
* `IsLocalEnergyMinimizer.lipschitzOnWith_of_eq_zero`, `…_of_mem_freeBoundary`: if `u x = 0` (for
  instance `x ∈ freeBoundary u U`) and `B̄_{2r}(x) ⊆ U`, then `u` is `C`-Lipschitz on `B_{r/2}(x)`
  and `u ≤ C r` on `B_r(x)`.
* `IsLocalEnergyMinimizer.lipschitzOnWith_of_exists_zero`: if `u` vanishes somewhere in `B̄_r(x)`
  and `B̄_{5r}(x) ⊆ U`, then `u` is `C`-Lipschitz on `B_r(x)` and `u ≤ C r` on `B_{2r}(x)`.
* `IsLocalEnergyMinimizer.lipschitzWith_of_exists_zero`: a global minimizer with a zero is
  `C`-Lipschitz on `ℝᵈ`.

The route is linear growth `u(y) ≤ C₁ dist(y, {u = 0})` (`exists_le_mul_of_isViscSuper`) plus the
Lipschitz estimate for viscosity supersolutions harmonic in `{u > 0}`
(`lipschitzOnWith_of_isViscSuper`, which uses the interior gradient estimate). The radii are the
ones this route gives; the Alt–Caffarelli proof by energy comparison gives the bound on `B_r` from
`B_{2r} ⊆ U` directly.

Dimension: `1 ≤ d`.
-/

open Set Metric InnerProductSpace
open scoped NNReal

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- **Universal Lipschitz bound, core form.** For `1 ≤ d` there is `C = C(d) ≥ 0` such that: if
`u ≥ 0` is a continuous local minimizer (`Q ≡ 1`) in the open set `U`, `u` vanishes at a point of
`B̄_ρ(x)`, `0 < s`, `ρ ≤ s` and `B̄_{4s+ρ}(x) ⊆ U`, then `u ≤ C (2s + ρ)` on `B_{2s}(x)` and `u` is
`C`-Lipschitz on `B_s(x)`. -/
theorem exists_lipschitzOnWith_of_isLocalEnergyMinimizer (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set (E d)) (u : E d → ℝ) (x : E d) (s ρ : ℝ), IsOpen U →
      ContinuousOn u U → (∀ y ∈ U, 0 ≤ u y) → IsLocalEnergyMinimizer U (fun _ ↦ 1) u →
      0 < s → ρ ≤ s → (∃ z ∈ closedBall x ρ, u z = 0) → closedBall x (4 * s + ρ) ⊆ U →
      (∀ y ∈ ball x (2 * s), u y ≤ C * (2 * s + ρ)) ∧
        LipschitzOnWith C.toNNReal u (ball x s) := by
  obtain ⟨C₁, hC₁, hlin⟩ := exists_le_mul_of_isViscSuper hd
  obtain ⟨C₂, hlip⟩ := lipschitzOnWith_of_isViscSuper hd
  refine ⟨max C₁ (C₂ * (1 + 3 * C₁)), le_max_of_le_left hC₁, ?_⟩
  intro U u x s ρ hU hc hnn hmin hs hρs ⟨z, hz, hz0⟩ hB
  have hvisc : IsViscSolution U (fun _ ↦ 1) u :=
    IsLocalEnergyMinimizer.isViscSolution hU continuousOn_const (fun _ _ ↦ zero_le_one) hc hnn
      hmin
  have hH : HarmonicOnNhd u (posSet u U) := IsViscSolution.harmonicOnNhd_posSet hU hvisc
  have hρ0 : 0 ≤ ρ := dist_nonneg.trans (mem_closedBall.1 hz)
  -- linear growth on `B_{2s}(x)`
  have hgrow : ∀ y ∈ ball x (2 * s), u y ≤ C₁ * (2 * s + ρ) := by
    intro y hy
    have hyx : dist y x < 2 * s := mem_ball.1 hy
    have hsub : closedBall y (2 * s + ρ) ⊆ U := fun w hw ↦ hB (by
      rw [mem_closedBall] at hw ⊢
      linarith [dist_triangle w y x])
    have hzy : z ∈ closedBall y (2 * s + ρ) := by
      rw [mem_closedBall]
      have := mem_closedBall.1 hz
      linarith [dist_triangle z x y, dist_comm x y]
    have := hlin U (fun _ ↦ 1) u y (2 * s + ρ) 1 hU hvisc.1 hH hsub (fun _ _ ↦ le_rfl) zero_le_one
      ⟨z, hzy, hz0⟩
    simpa using this
  refine ⟨fun y hy ↦ (hgrow y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (by linarith)), ?_⟩
  -- the Lipschitz estimate on `B_s(x)` with `M = 3 C₁ s`
  have hB2 : ball x (2 * s) ⊆ U := ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (by linarith)).trans hB)
  have hM : ∀ y ∈ ball x (2 * s), u y ≤ 3 * C₁ * s := fun y hy ↦
    (hgrow y hy).trans (by nlinarith)
  have h := hlip U (fun _ ↦ 1) u x s 1 (3 * C₁ * s) hU hs hB2 hvisc.1 hH (fun _ _ ↦ le_rfl)
    zero_le_one hM
  have hcst : C₂ * (1 + 3 * C₁ * s / s) = C₂ * (1 + 3 * C₁) := by
    rw [mul_div_assoc, div_self hs.ne', mul_one]
  rw [hcst] at h
  exact h.weaken (Real.toNNReal_le_toNNReal (le_max_right _ _))

/-- **Universal Lipschitz bound at a zero.** For `1 ≤ d` there is `C = C(d) ≥ 0` such that: if
`u ≥ 0` is a continuous local minimizer (`Q ≡ 1`) in the open set `U`, `u x = 0` and
`B̄_{2r}(x) ⊆ U`, then `u` is `C`-Lipschitz on `B_{r/2}(x)` and `u ≤ C r` on `B_r(x)`. -/
theorem IsLocalEnergyMinimizer.lipschitzOnWith_of_eq_zero (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set (E d)) (u : E d → ℝ) (x : E d) (r : ℝ), IsOpen U →
      ContinuousOn u U → (∀ y ∈ U, 0 ≤ u y) → IsLocalEnergyMinimizer U (fun _ ↦ 1) u →
      0 < r → u x = 0 → closedBall x (2 * r) ⊆ U →
      LipschitzOnWith C.toNNReal u (ball x (r / 2)) ∧ ∀ y ∈ ball x r, u y ≤ C * r := by
  obtain ⟨C, hC, h⟩ := exists_lipschitzOnWith_of_isLocalEnergyMinimizer hd
  refine ⟨C, hC, fun U u x r hU hc hnn hmin hr hx hB ↦ ?_⟩
  have h' := h U u x (r / 2) 0 hU hc hnn hmin (by positivity) (by positivity)
    ⟨x, mem_closedBall_self le_rfl, hx⟩ (by convert hB using 2; ring)
  refine ⟨h'.2, fun y hy ↦ ?_⟩
  have := h'.1 y (by convert hy using 2; ring)
  convert this using 2; ring

/-- **Universal Lipschitz bound at a free-boundary point.** For `1 ≤ d` there is `C = C(d) ≥ 0`
such that: if `u ≥ 0` is a continuous local minimizer (`Q ≡ 1`) in the open set `U`,
`x ∈ freeBoundary u U` and `B̄_{2r}(x) ⊆ U`, then `u` is `C`-Lipschitz on `B_{r/2}(x)` and
`u ≤ C r` on `B_r(x)`. -/
theorem IsLocalEnergyMinimizer.lipschitzOnWith_of_mem_freeBoundary (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set (E d)) (u : E d → ℝ) (x : E d) (r : ℝ), IsOpen U →
      ContinuousOn u U → (∀ y ∈ U, 0 ≤ u y) → IsLocalEnergyMinimizer U (fun _ ↦ 1) u →
      0 < r → x ∈ freeBoundary u U → closedBall x (2 * r) ⊆ U →
      LipschitzOnWith C.toNNReal u (ball x (r / 2)) ∧ ∀ y ∈ ball x r, u y ≤ C * r := by
  obtain ⟨C, hC, h⟩ := IsLocalEnergyMinimizer.lipschitzOnWith_of_eq_zero hd
  exact ⟨C, hC, fun U u x r hU hc hnn hmin hr hx hB ↦
    h U u x r hU hc hnn hmin hr (eq_zero_of_mem_freeBoundary hU hc hnn hx) hB⟩

/-- **Universal Lipschitz bound near a zero.** For `1 ≤ d` there is `C = C(d) ≥ 0` such that: if
`u ≥ 0` is a continuous local minimizer (`Q ≡ 1`) in the open set `U`, `u` vanishes somewhere in
`B̄_r(x)` and `B̄_{5r}(x) ⊆ U`, then `u` is `C`-Lipschitz on `B_r(x)` and `u ≤ C r` on
`B_{2r}(x)`. -/
theorem IsLocalEnergyMinimizer.lipschitzOnWith_of_exists_zero (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set (E d)) (u : E d → ℝ) (x : E d) (r : ℝ), IsOpen U →
      ContinuousOn u U → (∀ y ∈ U, 0 ≤ u y) → IsLocalEnergyMinimizer U (fun _ ↦ 1) u →
      0 < r → (∃ z ∈ closedBall x r, u z = 0) → closedBall x (5 * r) ⊆ U →
      LipschitzOnWith C.toNNReal u (ball x r) ∧ ∀ y ∈ ball x (2 * r), u y ≤ C * r := by
  obtain ⟨C, hC, h⟩ := exists_lipschitzOnWith_of_isLocalEnergyMinimizer hd
  refine ⟨3 * C, by positivity, fun U u x r hU hc hnn hmin hr hz hB ↦ ?_⟩
  have h' := h U u x r r hU hc hnn hmin hr le_rfl hz (by convert hB using 2; ring)
  refine ⟨h'.2.weaken (Real.toNNReal_le_toNNReal (by linarith)), fun y hy ↦ ?_⟩
  have := h'.1 y hy
  linarith

/-- **Global Lipschitz bound.** For `1 ≤ d` there is `C = C(d) ≥ 0` such that every continuous
global minimizer `u ≥ 0` (`Q ≡ 1`) with a zero is `C`-Lipschitz on `ℝᵈ`. -/
theorem IsLocalEnergyMinimizer.lipschitzWith_of_exists_zero (hd : 1 ≤ d) :
    ∃ C : ℝ≥0, ∀ u : E d → ℝ, Continuous u → (∀ y, 0 ≤ u y) →
      IsLocalEnergyMinimizer univ (fun _ ↦ 1) u → (∃ z, u z = 0) → LipschitzWith C u := by
  obtain ⟨C, -, h⟩ := exists_lipschitzOnWith_of_isLocalEnergyMinimizer hd
  refine ⟨C.toNNReal, fun u hc hnn hmin ⟨z, hz⟩ ↦ LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
  set s := max (dist a z) (dist a b) + 1 with hs
  have hs0 : 0 < s := by positivity
  have h' := h univ u a s (dist a z) isOpen_univ hc.continuousOn (fun y _ ↦ hnn y) hmin hs0
    (by rw [hs]; linarith [le_max_left (dist a z) (dist a b)])
    ⟨z, by rw [mem_closedBall, dist_comm], hz⟩ (subset_univ _)
  have hb : b ∈ ball a s := by
    rw [mem_ball, dist_comm, hs]; linarith [le_max_right (dist a z) (dist a b)]
  exact h'.2.dist_le_mul a (mem_ball_self hs0) b hb

end EllipticBernoulli
