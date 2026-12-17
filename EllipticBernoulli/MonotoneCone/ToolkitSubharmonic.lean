/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Viscosity
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import EllipticBernoulli.Harmonic.MaxPrinciple
import EllipticBernoulli.Harmonic.SubMeanValue

/-!
# Zero extension of a subharmonic function vanishing on the boundary

Let `B, D ⊆ ℝᵈ` be open and `S ≥ 0` subharmonic in `D ∩ B` with `S → 0` at `∂D ∩ B`. Then the
zero extension `S̃ = 1_D S` is subharmonic in `B`.

* `IsViscSubharmonicOn.indicator`: viscosity form. At a point of `D` the test passes to `S`; at a
  point `x ∉ D` a smooth `φ` touching `S̃ ≥ 0` from above has `φ(x) = 0 ≤ φ` near `x`, so `x` is a
  local minimum of `φ` and `Δφ(x) ≥ 0`. No boundary behaviour is needed for this part.
* `continuousOn_indicator_of_tendsto`: `S̃` is continuous on `B` if `S` is continuous on `D ∩ B`
  and `S → 0` at every point of `∂D ∩ B`.
* `le_integral_toSphere_indicator`, `le_setIntegral_ball_indicator`: the sub-mean-value
  inequalities for `S̃` on spheres and balls `B̄_r(x) ⊆ B`.

This is the classical gluing lemma for subharmonic functions (e.g. Armitage–Gardiner,
*Classical Potential Theory*, Springer 2001, Corollary 3.2.4), in the form used for
`(|∇u| - 1)⁺` in the boundary Harnack argument of De Silva–Jerison (2011).
-/

open Set Filter Topology Metric MeasureTheory
open scoped Laplacian ContDiff

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- **Zero extension, viscosity form.** Let `B` be open, `S` viscosity subharmonic in `D ∩ B`
and `S ≥ 0` in `D ∩ B`. Then `1_D S` is viscosity subharmonic in `B`. -/
theorem IsViscSubharmonicOn.indicator {B D : Set (E d)} (hB : IsOpen B)
    {S : E d → ℝ} (hS : IsViscSubharmonicOn S (D ∩ B)) (hS0 : ∀ x ∈ D ∩ B, 0 ≤ S x) :
    IsViscSubharmonicOn (D.indicator S) B := by
  intro φ hφ x hx ⟨_, hφx, hev⟩
  by_cases hxD : x ∈ D
  · refine hS φ hφ x ⟨hxD, hx⟩ ⟨⟨hxD, hx⟩, by rwa [indicator_of_mem hxD] at hφx, ?_⟩
    have hDB : D ∩ B ∈ 𝓝[D ∩ B] x := self_mem_nhdsWithin
    filter_upwards [nhdsWithin_mono x inter_subset_right hev, hDB] with y hy hyDB
    rwa [indicator_of_mem hyDB.1] at hy
  · rw [indicator_of_notMem hxD] at hφx
    rw [hB.nhdsWithin_eq hx] at hev
    have hmin : IsLocalMin φ x := by
      filter_upwards [hev, hB.mem_nhds hx] with y hy hyB
      rw [hφx]
      refine le_trans ?_ hy
      by_cases hyD : y ∈ D
      · rw [indicator_of_mem hyD]; exact hS0 y ⟨hyD, hyB⟩
      · rw [indicator_of_notMem hyD]
    exact laplacian_nonneg_of_isLocalMin_of_contDiffAt hmin (hφ.contDiffAt.of_le (by norm_cast))

/-- **Continuity of the zero extension.** Let `D` be open, `S` continuous on `D ∩ B`, and
`S → 0` at every point of `frontier D ∩ B` (along `D`). Then `1_D S` is continuous on `B`. -/
theorem continuousOn_indicator_of_tendsto {B D : Set (E d)} (hB : IsOpen B) (hD : IsOpen D)
    {S : E d → ℝ} (hS : ContinuousOn S (D ∩ B))
    (hlim : ∀ p ∈ frontier D ∩ B, Tendsto S (𝓝[D] p) (𝓝 0)) :
    ContinuousOn (D.indicator S) B := by
  intro x hx
  rw [ContinuousWithinAt, hB.nhdsWithin_eq hx]
  by_cases hxD : x ∈ D
  · have hS' : ContinuousAt S x := hS.continuousAt ((hD.inter hB).mem_nhds ⟨hxD, hx⟩)
    have heq : D.indicator S =ᶠ[𝓝 x] S := by
      filter_upwards [hD.mem_nhds hxD] with y hy
      rw [indicator_of_mem hy]
    exact hS'.congr heq.symm
  · rw [indicator_of_notMem hxD]
    have hsplit : 𝓝 x = 𝓝[D] x ⊔ 𝓝[Dᶜ] x := by
      rw [← nhdsWithin_union, union_compl_self, nhdsWithin_univ]
    rw [hsplit]
    refine Tendsto.sup ?_ ?_
    · by_cases hxc : x ∈ closure D
      · have hfr : x ∈ frontier D := by rw [hD.frontier_eq]; exact ⟨hxc, hxD⟩
        refine (hlim x ⟨hfr, hx⟩).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [indicator_of_mem hy]
      · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 hxc]
        exact tendsto_bot
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : y ∉ D)
      rw [indicator_of_notMem hy]

variable (μ : Measure (E d)) [μ.IsAddHaarMeasure]

/-- **Sub-mean-value inequality on spheres for the zero extension.** Under the hypotheses of
`IsViscSubharmonicOn.indicator` and `continuousOn_indicator_of_tendsto`, for every closed ball
`B̄_r(x) ⊆ B`, `S̃(x) σ(S^{d-1}) ≤ ∫_{S^{d-1}} S̃(x + r θ) dσ(θ)`, where `S̃ = 1_D S`. -/
theorem le_integral_toSphere_indicator (hd : 1 ≤ d) {B D : Set (E d)} (hB : IsOpen B)
    (hD : IsOpen D) {S : E d → ℝ} (hS : IsViscSubharmonicOn S (D ∩ B))
    (hS0 : ∀ x ∈ D ∩ B, 0 ≤ S x) (hSc : ContinuousOn S (D ∩ B))
    (hlim : ∀ p ∈ frontier D ∩ B, Tendsto S (𝓝[D] p) (𝓝 0)) {x : E d} {r : ℝ} (hr : 0 < r)
    (hxr : closedBall x r ⊆ B) :
    μ.toSphere.real univ * D.indicator S x ≤
      ∫ θ : sphere (0 : E d) 1, D.indicator S (x + r • (θ : E d)) ∂μ.toSphere :=
  IsViscSubharmonicOn.le_integral_toSphere (μ := μ) hd (hS.indicator hB hS0)
    (continuousOn_indicator_of_tendsto hB hD hSc hlim) hr hxr

/-- **Sub-mean-value inequality on balls for the zero extension.** Under the hypotheses of
`le_integral_toSphere_indicator`, `|B_r(x)| S̃(x) ≤ ∫_{B_r(x)} S̃` for every `B̄_r(x) ⊆ B`. -/
theorem le_setIntegral_ball_indicator (hd : 1 ≤ d) {B D : Set (E d)} (hB : IsOpen B)
    (hD : IsOpen D) {S : E d → ℝ} (hS : IsViscSubharmonicOn S (D ∩ B))
    (hS0 : ∀ x ∈ D ∩ B, 0 ≤ S x) (hSc : ContinuousOn S (D ∩ B))
    (hlim : ∀ p ∈ frontier D ∩ B, Tendsto S (𝓝[D] p) (𝓝 0)) {x : E d} {r : ℝ} (hr : 0 < r)
    (hxr : closedBall x r ⊆ B) :
    μ.real (ball x r) * D.indicator S x ≤ ∫ y in ball x r, D.indicator S y ∂μ :=
  IsViscSubharmonicOn.le_setIntegral_ball (μ := μ) hd (hS.indicator hB hS0)
    (continuousOn_indicator_of_tendsto hB hD hSc hlim) hr hxr

end EllipticBernoulli
