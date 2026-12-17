/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Singular
public import EllipticBernoulli.Defs.Regularity
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import EllipticBernoulli.Singular.Regular.Basic
import EllipticBernoulli.Singular.Regular.Rescale
import EllipticBernoulli.Singular.Regular.Epsilon
import EllipticBernoulli.Singular.Compactness.Blowup
import EllipticBernoulli.QuantChart.LocalChart
import EllipticBernoulli.Viscosity.Local
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Upper semicontinuity of the singular set

Let `d ≥ 2`, `u k` continuous, nonnegative local minimizers of `J(v; B) = ∫_B |∇v|² + 1_{v>0}` in
open sets `V k` exhausting the open `U` (every closed ball of `U` lies in `V k` for `k` large),
with `u k → u₀` locally uniformly on `U` and `u₀` continuous on `U`.

* `mem_freeBoundary_of_tendsto`: if `x k ∈ freeBoundary (u k) (V k)` and `x k → x₀ ∈ U`, then
  `x₀ ∈ freeBoundary u₀ U` (`u₀ x₀ = 0`, and non-degeneracy with the uniform constant `ndConst d`
  passes to the limit).
* `mem_singularSet_of_tendsto`: if moreover `x k ∈ singularSet (V k) (u k)`, then
  `x₀ ∈ singularSet U u₀`. If `x₀` were regular for `u₀`, its chart `F` (with `F x₀ = 0`,
  `|∇F(x₀)| = 1`) makes `u₀` `ε₀/4`-flat at small scales around `x₀`; uniform convergence makes
  `u k` `ε₀`-flat at `x k` at a fixed scale for `k` large, so `x k` is regular by
  `exists_epsRegularity`.
* `zero_mem_singularSet_of_blowup`: the same for blow-ups `blowup u (x k) (r k)` of one minimizer
  at singular points `x k → x₀`, `r k → 0⁺` (the setting of `exists_blowup_limit`): the limit has
  `0` as a singular point.

## References

* B. Velichkov, *Regularity of the One-phase Free Boundaries*, Lecture Notes of the Unione
  Matematica Italiana 28, Springer, 2023, Chapter 10.
* G. S. Weiss, *Partial regularity for a minimum problem with free boundary*, J. Geom. Anal. 9
  (1999), no. 2, 317–326.
-/

open Set Filter Topology Metric InnerProductSpace
open scoped ContDiff Gradient

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- **Flatness at a regular point.** If `x₀` is a regular free-boundary point of `u₀` in `U`, then
for every `ε > 0` there are a unit vector `ν` and `δ > 0` with `B_δ(x₀) ⊆ U` and
`|u₀ (x₀ + h) - (h · ν)₊| ≤ ε |h|` for `|h| < δ`. -/
theorem IsRegularFreeBoundaryPoint.exists_flat {U : Set (E d)} {u₀ : E d → ℝ} {x₀ : E d}
    (hreg : IsRegularFreeBoundaryPoint U u₀ x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : E d, ‖ν‖ = 1 ∧ ∃ δ > 0, ball x₀ δ ⊆ U ∧
      ∀ h : E d, ‖h‖ < δ → |u₀ (x₀ + h) - max (inner ℝ h ν) 0| ≤ ε * ‖h‖ := by
  obtain ⟨W, hW, hxW, hWU, F, hF, hF0, hu, hgrad, -⟩ := hreg
  refine ⟨∇ F x₀, hgrad x₀ hxW hF0, ?_⟩
  have hdiff : HasFDerivAt F (fderiv ℝ F x₀) x₀ :=
    ((hF.differentiableOn (by simp) x₀ hxW).differentiableAt (hW.mem_nhds hxW)).hasFDerivAt
  have hlo := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hdiff).def hε
  have hmem : ∀ᶠ h in 𝓝 (0 : E d), x₀ + h ∈ W := by
    have : Tendsto (fun h : E d ↦ x₀ + h) (𝓝 0) (𝓝 x₀) := by
      simpa using (continuous_const_add x₀).tendsto (0 : E d)
    exact this.eventually (hW.mem_nhds hxW)
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 (hlo.and hmem)
  refine ⟨δ, hδ, fun y hy ↦ ?_, fun h hh ↦ ?_⟩
  · have := (hδP (y := y - x₀) (by rwa [dist_zero_right, ← dist_eq_norm])).2
    rw [add_sub_cancel] at this
    exact hWU this
  · have hP := hδP (y := h) (by rwa [dist_zero_right])
    have hinner : inner ℝ h (∇ F x₀) = fderiv ℝ F x₀ h := by
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    rw [hu _ hP.2]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have h1 := hP.1
    rw [hF0, sub_zero, Real.norm_eq_abs] at h1
    rwa [hinner]

/-- **Free boundaries converge.** In the setting above, `x k ∈ freeBoundary (u k) (V k)` and
`x k → x₀ ∈ U` imply `x₀ ∈ freeBoundary u₀ U`. -/
theorem mem_freeBoundary_of_tendsto (hd : 2 ≤ d) {U : Set (E d)} {V : ℕ → Set (E d)}
    {u : ℕ → E d → ℝ} {u₀ : E d → ℝ} {x : ℕ → E d} {x₀ : E d} (hU : IsOpen U)
    (hV : ∀ k, IsOpen (V k)) (hc : ∀ k, ContinuousOn (u k) (V k))
    (hnn : ∀ k, ∀ y ∈ V k, 0 ≤ u k y)
    (hmin : ∀ k, IsLocalEnergyMinimizer (V k) (fun _ ↦ 1) (u k))
    (hVU : ∀ y r, closedBall y r ⊆ U → ∀ᶠ k in atTop, closedBall y r ⊆ V k)
    (hconv : TendstoLocallyUniformlyOn u u₀ atTop U) (hc₀ : ContinuousOn u₀ U) (hx₀ : x₀ ∈ U)
    (hx : ∀ k, x k ∈ freeBoundary (u k) (V k)) (hxlim : Tendsto x atTop (𝓝 x₀)) :
    x₀ ∈ freeBoundary u₀ U := by
  have hux : ∀ k, u k (x k) = 0 := fun k ↦ eq_zero_of_mem_freeBoundary (hV k) (hc k) (hnn k) (hx k)
  have hxU : Tendsto x atTop (𝓝[U] x₀) :=
    tendsto_nhdsWithin_iff.2 ⟨hxlim, hxlim.eventually (hU.mem_nhds hx₀)⟩
  have h0 : u₀ x₀ = 0 :=
    tendsto_nhds_unique (hconv.tendsto_comp (hc₀ x₀ hx₀) hx₀ hxU) (by simp [hux])
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  have hc₀' := ndConst_pos hd
  refine ⟨⟨Metric.mem_closure_iff.2 fun ε hε ↦ ?_, fun h ↦ ?_⟩, hx₀⟩
  · -- non-degeneracy of `u k` at `x k` passes to the limit
    set ρ : ℝ := min (ε / 3) (R / 3) with hρdef
    have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
    have hK : closedBall x₀ (2 * ρ) ⊆ U := fun z hz ↦ hRU (by
      rw [mem_ball]; rw [mem_closedBall] at hz
      have := min_le_right (ε / 3) (R / 3); linarith)
    have hunif := Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hconv _ hK (isCompact_closedBall _ _))
      (ndConst d * ρ / 2) (by positivity)
    obtain ⟨k, hk1, hk2, hk3⟩ := ((hVU x₀ (2 * ρ) hK).and
      (hunif.and (Metric.tendsto_nhds.1 hxlim ρ hρ))).exists
    have hB : closedBall (x k) ρ ⊆ V k := fun z hz ↦ hk1 (by
      rw [mem_closedBall] at hz ⊢
      linarith [dist_triangle z (x k) x₀])
    obtain ⟨y, hy, hyu⟩ := nondegenerate_of_isLocalEnergyMinimizer hd (hV k) (hc k) (hnn k)
      (hmin k) (x k) (frontier_subset_closure (hx k).1) ρ hρ hB
    have hyK : y ∈ closedBall x₀ (2 * ρ) := by
      rw [mem_closedBall] at hy ⊢
      linarith [dist_triangle y (x k) x₀]
    have hd2 := hk2 y hyK
    rw [Real.dist_eq] at hd2
    refine ⟨y, ⟨hK hyK, ?_⟩, ?_⟩
    · have : ndConst d * ρ / 2 > 0 := by positivity
      linarith [(abs_lt.1 hd2).1]
    · rw [dist_comm]
      have := mem_closedBall.1 hyK
      have := min_le_left (ε / 3) (R / 3)
      linarith
  · have := (interior_subset h : x₀ ∈ posSet u₀ U).2
    rw [h0] at this
    exact lt_irrefl _ this

/-- **Upper semicontinuity of the singular set** (Velichkov, Chapter 10). Let `d ≥ 2`, `U` open,
`u k ≥ 0` continuous local minimizers of `J` in open sets `V k` such that every closed ball of
`U` lies in `V k` for `k` large, `u k → u₀` locally uniformly on `U`, `u₀` continuous on `U`. If
`x k ∈ singularSet (V k) (u k)` and `x k → x₀ ∈ U`, then `x₀ ∈ singularSet U u₀`. -/
theorem mem_singularSet_of_tendsto (hd : 2 ≤ d) {U : Set (E d)} {V : ℕ → Set (E d)}
    {u : ℕ → E d → ℝ} {u₀ : E d → ℝ} {x : ℕ → E d} {x₀ : E d} (hU : IsOpen U)
    (hV : ∀ k, IsOpen (V k)) (hc : ∀ k, ContinuousOn (u k) (V k))
    (hnn : ∀ k, ∀ y ∈ V k, 0 ≤ u k y)
    (hmin : ∀ k, IsLocalEnergyMinimizer (V k) (fun _ ↦ 1) (u k))
    (hVU : ∀ y r, closedBall y r ⊆ U → ∀ᶠ k in atTop, closedBall y r ⊆ V k)
    (hconv : TendstoLocallyUniformlyOn u u₀ atTop U) (hc₀ : ContinuousOn u₀ U) (hx₀ : x₀ ∈ U)
    (hx : ∀ k, x k ∈ singularSet (V k) (u k)) (hxlim : Tendsto x atTop (𝓝 x₀)) :
    x₀ ∈ singularSet U u₀ := by
  refine ⟨mem_freeBoundary_of_tendsto hd hU hV hc hnn hmin hVU hconv hc₀ hx₀ (fun k ↦ (hx k).1)
    hxlim, fun hreg ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hεreg⟩ := exists_epsRegularity hd
  obtain ⟨ν, hν, δ, hδ, hδU, hflat⟩ := hreg.exists_flat (ε := ε₀ / 4) (by positivity)
  set ρ : ℝ := δ / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hK : closedBall x₀ (3 * ρ / 2) ⊆ U :=
    (closedBall_subset_ball (by linarith)).trans hδU
  have hunif := Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hconv _ hK (isCompact_closedBall _ _))
    (ε₀ * ρ / 4) (by positivity)
  have hη : 0 < min (ρ / 2) (ε₀ * ρ / 4) := lt_min (by positivity) (by positivity)
  obtain ⟨k, hk1, hk2, hk3⟩ := ((hVU x₀ (3 * ρ / 2) hK).and
    (hunif.and (Metric.tendsto_nhds.1 hxlim _ hη))).exists
  have hxk1 : dist (x k) x₀ < ρ / 2 := hk3.trans_le (min_le_left _ _)
  have hxk2 : dist (x k) x₀ < ε₀ * ρ / 4 := hk3.trans_le (min_le_right _ _)
  -- `u k` is `ε₀`-flat at `x k` at scale `ρ`
  have hB : ball (x k) ρ ⊆ V k := fun z hz ↦ hk1 (by
    rw [mem_closedBall]; rw [mem_ball] at hz
    linarith [dist_triangle z (x k) x₀])
  have hflatk : ∀ y ∈ ball (0 : E d) 1,
      |blowup (u k) (x k) ρ y - max (inner ℝ y ν) 0| ≤ ε₀ := by
    intro y hy
    rw [mem_ball, dist_zero_right] at hy
    set p := x k + ρ • y with hpdef
    have hρy : ‖ρ • y‖ < ρ := by
      rw [norm_smul, Real.norm_of_nonneg hρ.le]; nlinarith
    have hpK : p ∈ closedBall x₀ (3 * ρ / 2) := by
      rw [mem_closedBall, hpdef, dist_eq_norm]
      have : x k + ρ • y - x₀ = (x k - x₀) + ρ • y := by abel
      rw [this]
      have := norm_add_le (x k - x₀) (ρ • y)
      rw [← dist_eq_norm] at this
      linarith
    set h := (x k - x₀) + ρ • y with hhdef
    have hph : p = x₀ + h := by rw [hpdef, hhdef]; abel
    have hh : ‖h‖ < 3 * ρ / 2 := by
      have := norm_add_le (x k - x₀) (ρ • y)
      rw [← dist_eq_norm] at this
      linarith
    have e1 : |u k p - u₀ p| < ε₀ * ρ / 4 := by
      have := hk2 p hpK; rw [Real.dist_eq, abs_sub_comm] at this; exact this
    have e2 : |u₀ p - max (inner ℝ h ν) 0| ≤ ε₀ / 4 * ‖h‖ := by
      rw [hph]; exact hflat h (by linarith)
    have e3 : |max (inner ℝ h ν) 0 - max (inner ℝ (ρ • y) ν) 0| ≤ ε₀ * ρ / 4 := by
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [hhdef, inner_add_left, add_sub_cancel_right]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hν, mul_one, ← dist_eq_norm]
      exact hxk2.le
    have hmax : max (inner ℝ (ρ • y) ν) 0 = ρ * max (inner ℝ y ν) 0 := by
      rw [real_inner_smul_left, mul_max_of_nonneg _ _ hρ.le, mul_zero]
    have e4 : |u k p - ρ * max (inner ℝ y ν) 0| ≤ ε₀ * ρ := by
      rw [← hmax]
      have : ε₀ / 4 * ‖h‖ ≤ ε₀ / 4 * (3 * ρ / 2) :=
        mul_le_mul_of_nonneg_left hh.le (by positivity)
      calc |u k p - max (inner ℝ (ρ • y) ν) 0|
          ≤ |u k p - u₀ p| + |u₀ p - max (inner ℝ h ν) 0| +
            |max (inner ℝ h ν) 0 - max (inner ℝ (ρ • y) ν) 0| := by
            refine (abs_sub_le _ (max (inner ℝ h ν) 0) _).trans ?_
            gcongr
            exact abs_sub_le _ _ _
        _ ≤ ε₀ * ρ := by nlinarith
    have hbl : blowup (u k) (x k) ρ y - max (inner ℝ y ν) 0 =
        (u k p - ρ * max (inner ℝ y ν) 0) / ρ := by
      simp only [blowup, ← hpdef]; field_simp
    rw [hbl, abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
    exact e4
  exact (hx k).2 (hεreg (hV k) (hc k) (hnn k) (hmin k) hρ hB hν hflatk (x k)
    (mem_ball_self (half_pos hρ)) (hx k).1)

/-- **Blow-ups at singular points have a singular point at the origin.** Let `d ≥ 2`, `U` open,
`u ≥ 0` continuous on `U` and a local minimizer of `J` in `U`; let `x k ∈ singularSet U u` with
`x k → x₀ ∈ U`, `r k → 0⁺`, and `blowup u (x k) (r k) → u₀` locally uniformly on `ℝᵈ` with `u₀`
continuous (as in `exists_blowup_limit`). Then `0 ∈ singularSet univ u₀`. -/
theorem zero_mem_singularSet_of_blowup (hd : 2 ≤ d) {U : Set (E d)} {u : E d → ℝ}
    {x : ℕ → E d} {x₀ : E d} {r : ℕ → ℝ} {u₀ : E d → ℝ} (hU : IsOpen U)
    (hc : ContinuousOn u U) (hnn : ∀ y ∈ U, 0 ≤ u y)
    (hmin : IsLocalEnergyMinimizer U (fun _ ↦ 1) u) (hx₀ : x₀ ∈ U)
    (hx : ∀ k, x k ∈ singularSet U u) (hxlim : Tendsto x atTop (𝓝 x₀)) (hr : ∀ k, 0 < r k)
    (hr0 : Tendsto r atTop (𝓝 0))
    (hconv : TendstoLocallyUniformly (fun k ↦ blowup u (x k) (r k)) u₀ atTop)
    (hc₀ : Continuous u₀) :
    0 ∈ singularSet univ u₀ := by
  refine mem_singularSet_of_tendsto hd isOpen_univ (V := fun k ↦ (fun y ↦ x k + r k • y) ⁻¹' U)
    (fun k ↦ hU.preimage (by fun_prop)) (fun k ↦ ?_) (fun k y hy ↦ ?_)
    (fun k ↦ blowup_isLocalEnergyMinimizer hU hmin (x k) (hr k))
    (fun y s _ ↦ eventually_closedBall_subset_preimage hU hx₀ hxlim hr hr0 y s)
    (tendstoLocallyUniformlyOn_univ.2 hconv) hc₀.continuousOn (mem_univ _) (x := fun _ ↦ 0)
    (fun k ↦ ⟨?_, fun hreg ↦ ?_⟩) tendsto_const_nhds
  · exact (hc.comp (by fun_prop : Continuous fun y : E d ↦ x k + r k • y).continuousOn
      fun y hy ↦ hy).div_const _
  · exact div_nonneg (hnn _ hy) (hr k).le
  · rw [mem_freeBoundary_blowup_iff (x k) (hr k), smul_zero, add_zero]
    exact (hx k).1
  · have := hreg.of_blowup (hr k)
    rw [smul_zero, add_zero] at this
    exact (hx k).2 this

end EllipticBernoulli
