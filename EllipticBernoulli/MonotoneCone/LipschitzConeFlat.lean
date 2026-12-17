/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.MonotoneCone.LipschitzConeRatio
import EllipticBernoulli.MonotoneCone.LipschitzConeRobin
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lipschitz cones with smooth charts off the vertex are flat

`IsLipschitzCone.flat_of_hasOneSidedCharts`: let `d ≥ 2` and let `U` be a Lipschitz cone
(`IsLipschitzCone U e Γ`) with a smooth one-sided chart at every free-boundary point other than
the vertex. Then `U = (x · ν)⁺` for a unit vector `ν`.

Proof. By the ratio argument (`IsLipschitzCone.exists_fderiv_eq_mul`), `∇U = (∂_e U) c` in
`Ω = {U > 0}` for a fixed vector `c`. Then `∂_e U` is constant in `Ω`: its derivative vanishes along
`c^⊥` (symmetry of `D²U`) and along `x` (`0`-homogeneity), and these span `ℝᵈ` because
`U(x) = (∂_e U(x)) ⟪c, x⟫ > 0` (Euler). Hence `U = β ⟪c, x⟫` in `Ω`, and `Ω` is the half-space
`{⟪c, x⟫ > 0}` (connectedness). The slope `β |c| = 1` is read off the chart at any point of
`c^⊥ ∖ {0}`, where `|∇F| = 1`.

The proof is new; it follows the approach of D. De Silva, D. Jerison, *A gradient bound for free
boundary graphs*, Comm. Pure Appl. Math. 64 (2011), 538–555.
-/

open Set Filter Topology Metric InnerProductSpace
open scoped Gradient ContDiff RealInnerProductSpace

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- In dimension `d ≥ 2` every vector has a nonzero orthogonal vector. -/
theorem exists_ne_zero_inner_eq_zero (hd : 2 ≤ d) {c : E d} (hc : c ≠ 0) :
    ∃ y : E d, y ≠ 0 ∧ ⟪c, y⟫ = 0 := by
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ c)
  rw [finrank_span_singleton hc, finrank_euclideanSpace_fin] at h
  have hne : (ℝ ∙ c)ᗮ ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at h
    omega
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨y, hy0, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hy⟩

namespace IsLipschitzCone

variable {U : E d → ℝ} {e : E d} {Γ : Set (E d)} (hU : IsLipschitzCone U e Γ)
include hU

/-- **Lipschitz cones with smooth charts off the vertex are flat.** -/
theorem flat_of_hasOneSidedCharts (hd : 2 ≤ d) (hch : HasOneSidedCharts U) :
    ∃ ν : E d, ‖ν‖ = 1 ∧ ∀ x, U x = max ⟪x, ν⟫ 0 := by
  set Ω := {x | 0 < U x} with hΩ
  obtain ⟨x₀, hx₀⟩ := hU.exists_pos
  set w : E d → ℝ := fun x ↦ fderiv ℝ U x e with hwdef
  have hw₀ : 0 < w x₀ := hU.fderiv_apply_pos hx₀
  set c : E d := (w x₀)⁻¹ • ∇ U x₀ with hcdef
  -- Step 1: `∇U = (∂_e U) c`
  have hgrad : ∀ x ∈ Ω, ∀ a, fderiv ℝ U x a = ⟪c, a⟫ * w x := by
    intro x hx a
    obtain ⟨k, hk⟩ := hU.exists_fderiv_eq_mul (by omega) hch a
    have hka : k = ⟪c, a⟫ := by
      rw [hcdef, real_inner_smul_left, ← fderiv_apply_eq_inner_gradient, hk x₀ hx₀]
      change k = (w x₀)⁻¹ * (k * w x₀)
      field_simp
    rw [hk x hx, hka]
  have hEuler : ∀ x ∈ Ω, U x = ⟪c, x⟫ * w x := fun x hx ↦ by
    rw [← hU.fderiv_apply_self hx, hgrad x hx x]
  have hcx : ∀ x ∈ Ω, 0 < ⟪c, x⟫ := fun x hx ↦ by
    have h1 : 0 < ⟪c, x⟫ * w x := by rw [← hEuler x hx]; exact hx
    exact pos_of_mul_pos_left h1 (hU.fderiv_apply_pos hx).le
  -- Step 2: `∂_e U` is constant
  have hsm : ∀ x ∈ Ω, ContDiffAt ℝ ∞ U x := fun x hx ↦
    hU.regular.1.contDiffAt (hU.isOpen_posSet.mem_nhds hx)
  have hD : ∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ U) x := fun x hx ↦
    ((hsm x hx).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hwd : ∀ x ∈ Ω, HasFDerivAt w ((fderiv ℝ (fderiv ℝ U) x).flip e) x := fun x hx ↦
    hasFDerivAt_fderiv_apply_of_differentiableAt (hD x hx) e
  have hfw : ∀ x ∈ Ω, fderiv ℝ w x = 0 := by
    intro x hx
    have hsymm := (hsm x hx).isSymmSndFDerivAt (by simp)
    -- derivative along `c^⊥`
    have htan : ∀ τ, ⟪c, τ⟫ = 0 → fderiv ℝ w x τ = 0 := by
      intro τ hτ
      have h1 := hasFDerivAt_fderiv_apply_of_differentiableAt (hD x hx) τ
      have h2 : HasFDerivAt (fun z ↦ fderiv ℝ U z τ) (0 : E d →L[ℝ] ℝ) x := by
        refine (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq ?_
        filter_upwards [hU.isOpen_posSet.mem_nhds hx] with z hz
        rw [hgrad z hz τ, hτ, zero_mul]
      have h3 := congrArg (fun L ↦ L e) (h1.unique h2)
      simp only [ContinuousLinearMap.flip_apply, zero_apply] at h3
      rw [(hwd x hx).fderiv, ContinuousLinearMap.flip_apply, hsymm, h3]
    -- derivative along `x`
    have hrad : fderiv ℝ w x x = 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ w (t • x)) (fderiv ℝ w x x) 1 := by
        have hl : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
          simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
        have hw' : HasFDerivAt w (fderiv ℝ w x) ((1 : ℝ) • x) := by
          rw [one_smul]; exact (hwd x hx).differentiableAt.hasFDerivAt
        exact hw'.comp_hasDerivAt (1 : ℝ) hl
      have h2 : HasDerivAt (fun t : ℝ ↦ w (t • x)) 0 1 := by
        refine (hasDerivAt_const (1 : ℝ) (w x)).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds one_pos] with t ht
        simp only [hwdef, hU.fderiv_smul hx ht]
      exact h1.unique h2
    ext v
    set k := ⟪c, v⟫ / ⟪c, x⟫
    have hτ : ⟪c, v - k • x⟫ = 0 := by
      rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ (hcx x hx).ne', sub_self]
    have hv : v = k • x + (v - k • x) := by abel
    rw [zero_apply, hv, map_add, map_smul, hrad, htan _ hτ, smul_zero,
      add_zero]
  have hwdiff : DifferentiableOn ℝ w Ω := fun x hx ↦
    (hwd x hx).differentiableAt.differentiableWithinAt
  set β := w x₀ with hβdef
  have hconst : ∀ x ∈ Ω, w x = β := fun x hx ↦
    hU.isOpen_posSet.is_const_of_fderiv_eq_zero hU.isPreconnected_posSet hwdiff
      (fun y hy ↦ hfw y hy) hx hx₀
  -- Step 3: the positive phase is the half-space `{⟪c, x⟫ > 0}`
  have hUlin : EqOn U (fun x ↦ β * ⟪c, x⟫) Ω := fun x hx ↦ by
    simp only; rw [hEuler x hx, hconst x hx, mul_comm]
  have hcont : Continuous fun x : E d ↦ β * ⟪c, x⟫ := by fun_prop
  have hUcl := hUlin.closure hU.continuous hcont
  have hH : {x : E d | 0 < ⟪c, x⟫} ⊆ Ω := by
    have hconv : Convex ℝ {x : E d | 0 < ⟪c, x⟫} :=
      convex_halfSpace_gt (innerₛₗ ℝ c).isLinear 0
    refine hconv.isPreconnected.subset_of_closure_inter_subset hU.isOpen_posSet
      ⟨x₀, hcx x₀ hx₀, hx₀⟩ fun x ⟨hxcl, hxH⟩ ↦ ?_
    change 0 < U x
    rw [hUcl hxcl]
    exact mul_pos hw₀ hxH
  have hformula : ∀ x, U x = max (β * ⟪c, x⟫) 0 := by
    intro x
    by_cases hx : 0 < ⟪c, x⟫
    · rw [hUlin (hH hx), max_eq_left (mul_pos hw₀ hx).le]
    · have hxΩ : ¬ 0 < U x := fun h ↦ hx (hcx x h)
      push Not at hx
      rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hw₀.le hx)]
      exact le_antisymm (not_lt.1 hxΩ) (hU.nonneg x)
  -- Step 4: slope one, from the chart at a point of `c^⊥ ∖ {0}`
  have hc0 : c ≠ 0 := by
    intro h0
    have := hEuler e (hU.pos_of_mem hU.mem)
    rw [h0, inner_zero_left, zero_mul] at this
    exact (hU.pos_of_mem hU.mem).ne' this
  obtain ⟨y, hy0, hyc⟩ := exists_ne_zero_inner_eq_zero hd hc0
  have hyU : ¬ 0 < U y := by rw [hformula y, hyc, mul_zero, max_self]; exact lt_irrefl 0
  have hycl : y ∈ closure Ω := by
    have hlim : Tendsto (fun t : ℝ ↦ y + t • c) (𝓝[>] 0) (𝓝 y) := by
      have : Tendsto (fun t : ℝ ↦ y + t • c) (𝓝 0) (𝓝 (y + (0 : ℝ) • c)) :=
        (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
      rw [zero_smul, add_zero] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    refine hH ?_
    change 0 < ⟪c, y + t • c⟫
    rw [inner_add_right, inner_smul_right, hyc, zero_add]
    exact mul_pos ht (real_inner_self_pos.2 hc0)
  obtain ⟨F, ρ, hF⟩ := hch y ((hU.mem_freeBoundary_iff).2 ⟨hycl, hyU⟩) hy0
  have hF0 := hF.apply_eq_zero hycl hyU
  have := mem_closure_iff_nhdsWithin_neBot.1 hycl
  have hgF : ∇ F y = β • c := by
    refine ext_inner_right ℝ fun a ↦ ?_
    rw [← fderiv_apply_eq_inner_gradient, real_inner_smul_left]
    refine tendsto_nhds_unique (hF.tendsto_fderiv a) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hgrad z hz a, hconst z hz, mul_comm]
  refine ⟨β • c, ?_, fun x ↦ ?_⟩
  · rw [← hgF]; exact hF.norm_gradient y (mem_ball_self hF.pos) hF0
  · rw [hformula x, real_inner_smul_right, real_inner_comm]

end IsLipschitzCone

end EllipticBernoulli
