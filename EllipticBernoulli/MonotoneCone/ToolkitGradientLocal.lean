/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Variational
public import EllipticBernoulli.Basic.Setting
public import Mathlib.Analysis.Calculus.Gradient.Basic
import EllipticBernoulli.MonotoneCone.ToolkitGradient
import EllipticBernoulli.Singular.Lipschitz
import EllipticBernoulli.Variational.OneSided
import EllipticBernoulli.Viscosity.Harmonic
import EllipticBernoulli.Viscosity.Local
import EllipticBernoulli.TwoPhase.ACF

/-!
# The gradient bound near the free boundary of a local minimizer

Let `d ≥ 2` and `u ≥ 0` a continuous local minimizer of
`J(v, B) = ∫_B |∇v|² + |{v > 0} ∩ B|` in an open set `U`.

* `exists_norm_gradient_le_one_add`: for every `η > 0` there is `κ = κ(d, η) > 0` such that, if
  `u(z) = 0` and `B̄_r(z) ⊆ U`, then `|∇u| ≤ 1 + η` in `{u > 0} ∩ B_{κr}(z)`.
* `eventually_norm_gradient_le_one_add`: hence `limsup_{x → Q, u(x) > 0} |∇u(x)| ≤ 1` at every
  zero `Q ∈ U` of `u`, in particular at every free-boundary point.

## Proof

By contradiction and compactness: rescalings of counterexamples at `x_k`, by
`δ_k = dist(x_k, {u_k = 0}) → 0` relative to `r_k`, converge to a global minimizer `v` with
`v(0) > 0` and `|∇v(0)| ≥ 1 + η` (gradients converge in the positive phase), contradicting
`IsLocalEnergyMinimizer.norm_gradient_le_one`.
-/

open Set Filter Topology Metric InnerProductSpace
open scoped Gradient NNReal

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- **Uniform gradient bound near zeros of local minimizers.** For `2 ≤ d` and `η > 0` there is
`κ = κ(d, η) > 0` such that: if `u ≥ 0` is a continuous local minimizer (`Q ≡ 1`) in the open set
`U`, `u(z) = 0`, `r > 0` and `B̄_r(z) ⊆ U`, then `|∇u(x)| ≤ 1 + η` for every `x ∈ B_{κr}(z)` with
`u(x) > 0`. -/
theorem exists_norm_gradient_le_one_add (hd : 2 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (U : Set (E d)) (u : E d → ℝ) (z : E d) (r : ℝ), IsOpen U →
      ContinuousOn u U → (∀ y ∈ U, 0 ≤ u y) → IsLocalEnergyMinimizer U (fun _ ↦ 1) u →
      u z = 0 → 0 < r → closedBall z r ⊆ U →
      ∀ x ∈ ball z (κ * r), 0 < u x → ‖∇ u x‖ ≤ 1 + η := by
  by_contra hcon
  push Not at hcon
  have hseq : ∀ k : ℕ, ∃ (U : Set (E d)) (u : E d → ℝ) (z : E d) (r : ℝ), IsOpen U ∧
      ContinuousOn u U ∧ (∀ y ∈ U, 0 ≤ u y) ∧ IsLocalEnergyMinimizer U (fun _ ↦ 1) u ∧
      u z = 0 ∧ 0 < r ∧ closedBall z r ⊆ U ∧
      ∃ x ∈ ball z (1 / ((k : ℝ) + 10) * r), 0 < u x ∧ 1 + η < ‖∇ u x‖ := fun k ↦ by
    obtain ⟨U, u, z, r, h1, h2, h3, h4, h5, h6, h7, x, hx, h8, h9⟩ :=
      hcon (1 / ((k : ℝ) + 10)) (by positivity)
    exact ⟨U, u, z, r, h1, h2, h3, h4, h5, h6, h7, x, hx, h8, h9⟩
  choose U u z r hU hc hnn hmin hz hr hB x hx hxpos hgrad using hseq
  obtain ⟨C, hC0, hLipThm⟩ := IsLocalEnergyMinimizer.lipschitzOnWith_of_exists_zero (d := d)
    (by omega)
  -- distances
  have hk10 : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 10 := fun k ↦ by positivity
  have hxz : ∀ k, dist (x k) (z k) < r k / ((k : ℝ) + 10) := fun k ↦ by
    have := mem_ball.1 (hx k); rw [one_div_mul_eq_div] at this; exact this
  have hxz10 : ∀ k, dist (x k) (z k) < r k / 10 := fun k ↦
    (hxz k).trans_le (div_le_div_of_nonneg_left (hr k).le (by norm_num)
      (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith))
  set D : ℕ → Set (E d) := fun k ↦ posSet (u k) (U k) with hDdef
  have hxD : ∀ k, x k ∈ D k := fun k ↦
    ⟨hB k (ball_subset_closedBall (ball_subset_ball (by
      have := hr k; have : 1 / ((k : ℝ) + 10) ≤ 1 := by
        rw [div_le_one (hk10 k)]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
      nlinarith) (hx k))), hxpos k⟩
  have hzD : ∀ k, z k ∈ (D k)ᶜ := fun k h ↦ by
    have := h.2; rw [hz k] at this; exact lt_irrefl _ this
  set δ : ℕ → ℝ := fun k ↦ infDist (x k) (D k)ᶜ with hδdef
  have hδle : ∀ k, δ k < r k / ((k : ℝ) + 10) := fun k ↦
    (infDist_le_dist_of_mem (hzD k)).trans_lt (hxz k)
  -- Lipschitz on `B_{r/10}(x k)`
  have hLip : ∀ k, LipschitzOnWith C.toNNReal (u k) (ball (x k) (r k / 10)) := fun k ↦
    (hLipThm (U k) (u k) (x k) (r k / 10) (hU k) (hc k) (hnn k) (hmin k)
      (div_pos (hr k) (by norm_num))
      ⟨z k, by rw [mem_closedBall, dist_comm]; exact (hxz10 k).le, hz k⟩ (fun y hy ↦ hB k (by
        rw [mem_closedBall] at hy ⊢
        linarith [dist_triangle y (x k) (z k), hxz10 k, hr k]))).1
  have hBx : ∀ k, closedBall (x k) (r k / 10) ⊆ U k := fun k y hy ↦ hB k (by
    rw [mem_closedBall] at hy ⊢
    linarith [dist_triangle y (x k) (z k), hr k, hxz10 k])
  have hδρ : ∀ k, δ k < r k / 10 := fun k ↦ (hδle k).trans_le
    (div_le_div_of_nonneg_left (hr k).le (by norm_num)
      (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith))
  have hdata := fun k ↦ blowup_data_of_mem_posSet (hU k) (hc k) (hnn k) (hmin k) (hxD k)
    ⟨z k, hzD k⟩ (hδρ k) (hBx k) (hLip k)
  have hδ0 : ∀ k, 0 < δ k := fun k ↦ (hdata k).1
  -- the radii `R_k = (r_k / 10) / δ_k ≥ (k + 10) / 10 → ∞`
  have hRk : ∀ k : ℕ, ((k : ℝ) + 10) / 10 ≤ r k / 10 / δ k := fun k ↦ by
    rw [le_div_iff₀ (hδ0 k)]
    have := hδle k
    rw [lt_div_iff₀ (hk10 k)] at this
    nlinarith
  have hR : Tendsto (fun k ↦ r k / 10 / δ k) atTop atTop := by
    refine tendsto_atTop_mono hRk ?_
    exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_div_const
      (by norm_num)
  set f : ℕ → E d → ℝ := fun k ↦ blowup (u k) (x k) (δ k) with hfdef
  set V : ℕ → Set (E d) := fun k ↦ (fun y ↦ x k + δ k • y) ⁻¹' U k with hVdef
  have hVo : ∀ k, IsOpen (V k) := fun k ↦ (hU k).preimage (by fun_prop)
  have hfc : ∀ k, ContinuousOn (f k) (V k) := fun k ↦ by
    have h1 : ContinuousOn (fun y ↦ u k (x k + δ k • y)) (V k) :=
      (hc k).comp (f := fun y ↦ x k + δ k • y) (by fun_prop) (fun y hy ↦ hy)
    exact h1.div_const _
  have hfnn : ∀ k, ∀ y ∈ V k, 0 ≤ f k y := fun k y hy ↦ div_nonneg (hnn k _ hy) (hδ0 k).le
  have hRpos : ∀ k, 0 < r k / 10 / δ k := fun k ↦ by have := hr k; have := hδ0 k; positivity
  have hfmin : ∀ k, IsLocalEnergyMinimizer (V k) (fun _ ↦ 1) (f k) := fun k ↦ (hdata k).2.1
  have hfB : ∀ k, closedBall 0 (r k / 10 / δ k) ⊆ V k := fun k ↦ (hdata k).2.2.1
  have hfL : ∀ k, LipschitzOnWith C.toNNReal (f k) (ball 0 (r k / 10 / δ k)) := fun k ↦
    (hdata k).2.2.2.1
  have hfM : ∀ k, |f k 0| ≤ C := fun k ↦ (hdata k).2.2.2.2.2.trans (Real.coe_toNNReal _ hC0).le
  have hfpos : ∀ k, ∀ y ∈ ball (0 : E d) 1, 0 < f k y := fun k ↦ (hdata k).2.2.2.2.1
  obtain ⟨φ, hφ, v, hvc, hvnn, hvmin, hv0, -, hgr⟩ :=
    exists_limit_of_pos_ball hd hR hRpos hVo hfB hfc hfnn hfmin hfL hfM hfpos
  -- the gradient at `0`
  have hg0 : ∀ k, ∇ (f k) 0 = ∇ (u k) (x k) := fun k ↦ by
    have := gradient_blowup (u k) (x k) (hδ0 k).ne' 0
    rwa [smul_zero, add_zero] at this
  have hlim : 1 + η ≤ ‖∇ v 0‖ := by
    refine ge_of_tendsto (hgr 0 hv0).norm (Eventually.of_forall fun k ↦ ?_)
    rw [hg0]
    exact (hgrad (φ k)).le
  have := IsLocalEnergyMinimizer.norm_gradient_le_one hd hvc hvnn hvmin 0 hv0
  linarith

/-- **`limsup |∇u| ≤ 1` at the free boundary.** For `2 ≤ d`, if `u ≥ 0` is a continuous local
minimizer (`Q ≡ 1`) in the open set `U` and `Q ∈ U` is a zero of `u` (for instance a
free-boundary point), then for every `η > 0`, `|∇u| ≤ 1 + η` at all points of `{u > 0}` near
`Q`. -/
theorem eventually_norm_gradient_le_one_add (hd : 2 ≤ d) {U : Set (E d)} {u : E d → ℝ}
    (hU : IsOpen U) (hc : ContinuousOn u U) (hnn : ∀ y ∈ U, 0 ≤ u y)
    (hmin : IsLocalEnergyMinimizer U (fun _ ↦ 1) u) {Q : E d} (hQ : Q ∈ U) (hQ0 : u Q = 0)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ x in 𝓝 Q, 0 < u x → ‖∇ u x‖ ≤ 1 + η := by
  obtain ⟨κ, hκ, h⟩ := exists_norm_gradient_le_one_add hd hη
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU Q hQ
  have hB : closedBall Q (r / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hrU
  filter_upwards [ball_mem_nhds Q (show 0 < κ * (r / 2) by positivity)] with x hx hxpos
  exact h U u Q (r / 2) hU hc hnn hmin hQ0 (half_pos hr) hB x hx hxpos

end EllipticBernoulli
