/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.MonotoneCone.LipschitzConeBasic
public import Mathlib.Analysis.Calculus.Gradient.Basic
import EllipticBernoulli.MonotoneCone.LipschitzConeRobin
import EllipticBernoulli.Harmonic.StrongMax
import EllipticBernoulli.Harmonic.GradientEstimate
import EllipticBernoulli.Harmonic.Hopf
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Lipschitz cones: the ratio of two directional derivatives

Let `U` be a Lipschitz cone (`IsLipschitzCone U e Γ`) with a smooth one-sided chart
(`IsOneSidedChart`) at every free-boundary point `y ≠ 0`: `U = max(F, 0)` near `y`, `F` smooth,
`|∇F| = 1` on `{F = 0}`, `F` harmonic in `{F > 0}`.

* `IsLipschitzCone.fderiv_chart_pos`: `∂_e F(y) > 0` at such points (`Γ` is open and the positive
  phase is `Γ`-invariant).
* `IsLipschitzCone.exists_fderiv_eq_mul`: for every `a`, `∂_a U = c(a) ∂_e U` in `{U > 0}`.
  The ratio `q = ∂_a U / ∂_e U` is `0`-homogeneous and extends continuously to the closure of the
  positive phase minus the vertex; at a maximum point `p` of `q` on the unit sphere, either `p` is
  interior (strong maximum principle), or `p` is a free-boundary point where the Hopf lemma for
  `h = ∂_a U - q(p) ∂_e U` contradicts the Robin identity `∂_n h(p) = κ h(p) = 0`
  (`fderiv_fderiv_gradient_apply`).

The proof is new; it follows the approach of the Hopf-lemma arguments in D. De Silva,
D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64 (2011),
538–555.
-/

open Set Filter Topology Metric InnerProductSpace
open scoped Gradient ContDiff Laplacian RealInnerProductSpace

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- A smooth one-sided chart of `U` on `B_ρ(y)`: `U = max(F, 0)` there, `F` is `C^∞`,
`|∇F| = 1` on `{F = 0}` and `F` is harmonic in `{F > 0}`. -/
structure IsOneSidedChart (U F : E d → ℝ) (y : E d) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  smooth : ContDiffOn ℝ ∞ F (ball y ρ)
  eq_max : ∀ x ∈ ball y ρ, U x = max (F x) 0
  norm_gradient : ∀ x ∈ ball y ρ, F x = 0 → ‖∇ F x‖ = 1
  laplacian : ∀ x ∈ ball y ρ, 0 < F x → Δ F x = 0

namespace IsOneSidedChart

variable {U F : E d → ℝ} {y : E d} {ρ : ℝ} (hF : IsOneSidedChart U F y ρ)
include hF

theorem contDiffAt {x : E d} (hx : x ∈ ball y ρ) : ContDiffAt ℝ ∞ F x :=
  hF.smooth.contDiffAt (isOpen_ball.mem_nhds hx)

theorem pos_iff {x : E d} (hx : x ∈ ball y ρ) : 0 < U x ↔ 0 < F x := by
  rw [hF.eq_max x hx]
  exact ⟨fun h ↦ by by_contra h'; push Not at h'; rw [max_eq_right h'] at h; exact lt_irrefl _ h,
    fun h ↦ lt_max_of_lt_left h⟩

theorem isOpen_pos : IsOpen ({x | 0 < F x} ∩ ball y ρ) :=
  isOpen_iff_mem_nhds.2 fun x hx ↦ by
    filter_upwards [(hF.contDiffAt hx.2).continuousAt.eventually (lt_mem_nhds hx.1),
      isOpen_ball.mem_nhds hx.2] with z hz1 hz2 using ⟨hz1, hz2⟩

theorem eventuallyEq {x : E d} (hx : x ∈ ball y ρ) (hpos : 0 < U x) : U =ᶠ[𝓝 x] F := by
  filter_upwards [hF.isOpen_pos.mem_nhds ⟨(hF.pos_iff hx).1 hpos, hx⟩] with z hz
  rw [hF.eq_max z hz.2, max_eq_left hz.1.le]

theorem fderiv_eq {x : E d} (hx : x ∈ ball y ρ) (hpos : 0 < U x) : fderiv ℝ U x = fderiv ℝ F x :=
  (hF.eventuallyEq hx hpos).fderiv_eq

theorem harmonicOnNhd : HarmonicOnNhd F ({x | 0 < F x} ∩ ball y ρ) := by
  intro x hx
  refine ⟨(hF.contDiffAt hx.2).of_le (by norm_cast), ?_⟩
  filter_upwards [hF.isOpen_pos.mem_nhds hx] with z hz using hF.laplacian z hz.2 hz.1

/-- The chart function vanishes at the centre, if the centre is a free-boundary point. -/
theorem apply_eq_zero (hyc : y ∈ closure {x | 0 < U x}) (hy : ¬ 0 < U y) : F y = 0 := by
  have hy0 : F y ≤ 0 := by
    by_contra h; push Not at h; exact hy ((hF.pos_iff (mem_ball_self hF.pos)).2 h)
  refine le_antisymm hy0 (not_lt.1 fun hlt ↦ ?_)
  have h1 : ∀ᶠ z in 𝓝 y, z ∈ ball y ρ := isOpen_ball.mem_nhds (mem_ball_self hF.pos)
  have hev : ∀ᶠ z in 𝓝 y, z ∈ ball y ρ ∧ F z < 0 :=
    h1.and ((hF.contDiffAt (mem_ball_self hF.pos)).continuousAt.eventually (gt_mem_nhds hlt))
  obtain ⟨z, hz, hzpos⟩ := mem_closure_iff_nhds.1 hyc _ hev
  exact (lt_asymm ((hF.pos_iff hz.1).1 hzpos)) hz.2

theorem tendsto_fderiv (a : E d) :
    Tendsto (fun z ↦ fderiv ℝ U z a) (𝓝[{x | 0 < U x}] y) (𝓝 (fderiv ℝ F y a)) := by
  have hc : ContinuousAt (fun z ↦ fderiv ℝ F z a) y :=
    ((hF.smooth.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self hF.pos))).clm_apply continuousAt_const
  refine (tendsto_nhdsWithin_of_tendsto_nhds hc).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hF.pos))] with z hz hzb
  rw [hF.fderiv_eq hzb hz]

end IsOneSidedChart

/-- `U` has a smooth one-sided chart at every free-boundary point other than the vertex. -/
@[expose] def HasOneSidedCharts (U : E d → ℝ) : Prop :=
  ∀ y ∈ freeBoundary U univ, y ≠ 0 → ∃ F : E d → ℝ, ∃ ρ, IsOneSidedChart U F y ρ

/-- `x ↦ ∂_a F(x)` has derivative `v ↦ D²F(x)(v, a)`. -/
theorem hasFDerivAt_fderiv_apply_of_differentiableAt {F : E d → ℝ} {x : E d}
    (hF : DifferentiableAt ℝ (fderiv ℝ F) x) (a : E d) :
    HasFDerivAt (fun z ↦ fderiv ℝ F z a) ((fderiv ℝ (fderiv ℝ F) x).flip a) x := by
  have := hF.hasFDerivAt.clm_apply (hasFDerivAt_const a x)
  simpa using this

namespace IsLipschitzCone

variable {U : E d → ℝ} {e : E d} {Γ : Set (E d)} (hU : IsLipschitzCone U e Γ)
include hU

theorem mem_freeBoundary_iff {x : E d} :
    x ∈ freeBoundary U univ ↔ x ∈ closure {x | 0 < U x} ∧ ¬ 0 < U x := by
  have hpos : posSet U univ = {x | 0 < U x} := by ext; simp [posSet]
  rw [freeBoundary, hpos, inter_univ, frontier, hU.isOpen_posSet.interior_eq]
  rfl

/-- **Boundary monotonicity.** At a chart centre `y` with `F(y) = 0`, `∂_a F(y) ≥ 0` for every
`a ∈ Γ`. -/
theorem fderiv_chart_nonneg {F : E d → ℝ} {y : E d} {ρ : ℝ} (hF : IsOneSidedChart U F y ρ)
    (hy : F y = 0) {a : E d} (ha : a ∈ Γ) : 0 ≤ fderiv ℝ F y a := by
  set n := ∇ F y with hndef
  have hn : ‖n‖ = 1 := hF.norm_gradient y (mem_ball_self hF.pos) hy
  have hfd : ∀ v, fderiv ℝ F y v = ⟪n, v⟫ := fderiv_apply_eq_inner_gradient F y
  by_contra hneg
  push Not at hneg
  rw [hfd] at hneg
  set β := -⟪n, a⟫ with hβdef
  have hβ : 0 < β := by linarith
  set K := 1 + 2 * ‖a‖ / β with hKdef
  have hK : 1 ≤ K := by have : 0 ≤ 2 * ‖a‖ / β := by positivity
                        linarith
  have hdiff : HasFDerivAt F (fderiv ℝ F y) y :=
    ((hF.contDiffAt (mem_ball_self hF.pos)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨δ, hδ, hlo⟩ := Metric.eventually_nhds_iff.1
    ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hdiff).def (show 0 < 1 / (2 * K) by positivity))
  set m := min δ ρ with hmdef
  have hm : 0 < m := lt_min hδ hF.pos
  set s := m / (2 * K) with hsdef
  have hs : 0 < s := by positivity
  have hsK : s * K = m / 2 := by rw [hsdef]; field_simp
  have hbd : ∀ v : E d, ‖v‖ ≤ s * K → |F (y + v) - ⟪n, v⟫| ≤ s / 2 ∧ y + v ∈ ball y ρ := by
    intro v hv
    have hvm : ‖v‖ < m := by rw [hsK] at hv; linarith
    have h1 := hlo (show dist v 0 < δ by
      rw [dist_zero_right]; exact hvm.trans_le (min_le_left _ _))
    rw [hy, sub_zero, hfd, Real.norm_eq_abs] at h1
    refine ⟨h1.trans ?_, ?_⟩
    · calc 1 / (2 * K) * ‖v‖ ≤ 1 / (2 * K) * (s * K) := by gcongr
        _ = s / 2 := by field_simp
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hvm.trans_le (min_le_right _ _)
  set v₁ := s • n
  set v₂ := s • n + (2 * s / β) • a
  have hv₁ : ‖v₁‖ ≤ s * K := by
    rw [norm_smul, hn, Real.norm_of_nonneg hs.le, mul_one]; nlinarith
  have hv₂ : ‖v₂‖ ≤ s * K := by
    calc ‖v₂‖ ≤ ‖s • n‖ + ‖(2 * s / β) • a‖ := norm_add_le _ _
      _ = s + 2 * s / β * ‖a‖ := by
          rw [norm_smul, norm_smul, hn, Real.norm_of_nonneg hs.le,
            Real.norm_of_nonneg (by positivity), mul_one]
      _ = s * K := by rw [hKdef]; field_simp
  have hi₁ : ⟪n, v₁⟫ = s := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring
  have hi₂ : ⟪n, v₂⟫ = -s := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hn,
      ← neg_neg ⟪n, a⟫, ← hβdef]
    field_simp; ring
  obtain ⟨hF₁, hb₁⟩ := hbd v₁ hv₁
  obtain ⟨hF₂, hb₂⟩ := hbd v₂ hv₂
  rw [hi₁] at hF₁
  rw [hi₂] at hF₂
  have hpos₁ : 0 < U (y + v₁) := (hF.pos_iff hb₁).2 (by linarith [(abs_le.1 hF₁).1])
  have hpos₂ := hU.pos_add _ hpos₁ _ (hU.smul_mem (2 * s / β) (by positivity) a ha)
  rw [add_assoc] at hpos₂
  have := (hF.pos_iff hb₂).1 hpos₂
  linarith [(abs_le.1 hF₂).2]

/-- **Boundary positivity of `∂_e`.** At a chart centre `y` with `F(y) = 0`, `∂_e F(y) > 0`. -/
theorem fderiv_chart_pos {F : E d → ℝ} {y : E d} {ρ : ℝ} (hF : IsOneSidedChart U F y ρ)
    (hy : F y = 0) : 0 < fderiv ℝ F y e := by
  set n := ∇ F y with hndef
  have hn : ‖n‖ = 1 := hF.norm_gradient y (mem_ball_self hF.pos) hy
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU.isOpen e hU.mem
  have hmem : e - (ε / 2) • n ∈ Γ := hball (by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hn, mul_one,
      Real.norm_of_nonneg (by positivity)]; linarith)
  have h := hU.fderiv_chart_nonneg hF hy hmem
  rw [fderiv_apply_eq_inner_gradient, ← hndef, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, hn] at h
  rw [fderiv_apply_eq_inner_gradient, ← hndef]
  linarith

/-- The ratio `∂_a U / ∂_e U` has a limit at every point of the closed positive phase other
than the vertex. -/
theorem exists_tendsto_ratio (hch : HasOneSidedCharts U) (a : E d) {x : E d}
    (hx : x ∈ closure {x | 0 < U x}) (hx0 : x ≠ 0) :
    ∃ q, Tendsto (fun z ↦ fderiv ℝ U z a / fderiv ℝ U z e) (𝓝[{x | 0 < U x}] x) (𝓝 q) := by
  by_cases hpos : 0 < U x
  · have hc : ContinuousOn (fderiv ℝ U) {x | 0 < U x} :=
      hU.regular.1.continuousOn_fderiv_of_isOpen hU.isOpen_posSet (by simp)
    have hcx := (hc.continuousAt (hU.isOpen_posSet.mem_nhds hpos))
    refine ⟨_, tendsto_nhdsWithin_of_tendsto_nhds
      ((hcx.clm_apply continuousAt_const).div (hcx.clm_apply continuousAt_const)
        (hU.fderiv_apply_pos hpos).ne')⟩
  · obtain ⟨F, ρ, hF⟩ := hch x ((hU.mem_freeBoundary_iff).2 ⟨hx, hpos⟩) hx0
    have hF0 := hF.apply_eq_zero hx hpos
    exact ⟨_, (hF.tendsto_fderiv a).div (hF.tendsto_fderiv e) (hU.fderiv_chart_pos hF hF0).ne'⟩

/-- **The ratio argument.** If `U` has smooth one-sided charts off the vertex, then for every
`a` there is `c` with `∂_a U = c ∂_e U` in the positive phase. -/
theorem exists_fderiv_eq_mul (hd : 1 ≤ d) (hch : HasOneSidedCharts U) (a : E d) :
    ∃ c : ℝ, ∀ x, 0 < U x → fderiv ℝ U x a = c * fderiv ℝ U x e := by
  set Ω := {x | 0 < U x} with hΩ
  set q : E d → ℝ := fun z ↦ fderiv ℝ U z a / fderiv ℝ U z e with hqdef
  set K := closure Ω ∩ sphere (0 : E d) 1 with hKdef
  have hKc : IsCompact K := (isCompact_sphere 0 1).inter_left isClosed_closure
  obtain ⟨x₀, hx₀⟩ := hU.exists_pos
  have hn₀ : ‖x₀‖ ≠ 0 := norm_ne_zero_iff.2 (hU.ne_zero_of_pos hx₀)
  have hunit : ∀ x : E d, x ≠ 0 → ‖‖x‖⁻¹ • x‖ = 1 := fun x hx ↦ by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have hKne : K.Nonempty := ⟨‖x₀‖⁻¹ • x₀, subset_closure
    (hU.pos_smul hx₀ (inv_pos.2 (norm_pos_iff.2 (hU.ne_zero_of_pos hx₀)))), by
      rw [mem_sphere_zero_iff_norm]; exact hunit _ (hU.ne_zero_of_pos hx₀)⟩
  have hK0 : ∀ x ∈ K, x ≠ 0 := fun x hx h ↦ by
    have := hx.2; rw [h, mem_sphere_zero_iff_norm, norm_zero] at this; exact zero_ne_one this
  have hQc : ContinuousOn (extendFrom Ω q) K :=
    continuousOn_extendFrom inter_subset_left fun x hx ↦
      hU.exists_tendsto_ratio hch a hx.1 (hK0 x hx)
  obtain ⟨p, hpK, hpmax⟩ := hKc.exists_isMaxOn hKne hQc
  set qs := extendFrom Ω q p with hqs
  have hfc : ContinuousOn (fderiv ℝ U) Ω :=
    hU.regular.1.continuousOn_fderiv_of_isOpen hU.isOpen_posSet (by simp)
  have hqc : ContinuousOn q Ω := fun x hx ↦
    (((hfc x hx).clm_apply continuousWithinAt_const).div
      ((hfc x hx).clm_apply continuousWithinAt_const) (hU.fderiv_apply_pos hx).ne')
  -- `q ≤ q(p)` on `Ω`
  have hqle : ∀ x ∈ Ω, q x ≤ qs := by
    intro x hx
    have hx0 := hU.ne_zero_of_pos hx
    have ht : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx0)
    have hmem : ‖x‖⁻¹ • x ∈ Ω := hU.pos_smul hx ht
    have h1 : q x = q (‖x‖⁻¹ • x) := by
      simp only [hqdef, hU.fderiv_smul hx ht]
    rw [h1, ← extendFrom_extends hqc _ hmem]
    exact hpmax ⟨subset_closure hmem, by rw [mem_sphere_zero_iff_norm]; exact hunit x hx0⟩
  set h : E d → ℝ := fun z ↦ fderiv ℝ U z a - qs * fderiv ℝ U z e with hhdef
  have hle : ∀ x ∈ Ω, h x ≤ 0 := by
    intro x hx
    have := hqle x hx
    have hpos := hU.fderiv_apply_pos hx
    simp only [hqdef, div_le_iff₀ hpos] at this
    simp only [hhdef]; linarith
  have hharm : HarmonicOnNhd h Ω :=
    (HarmonicOnNhd.fderiv_apply hU.isOpen_posSet hU.harmonicOnNhd a).sub
      ((HarmonicOnNhd.fderiv_apply hU.isOpen_posSet hU.harmonicOnNhd e).const_smul (c := qs))
  refine ⟨qs, fun x hx ↦ ?_⟩
  suffices h x = 0 by simp only [hhdef] at this; linarith
  by_contra hne
  -- `h < 0` in `Ω`
  have hneg : ∀ z ∈ Ω, h z < 0 := by
    have := HarmonicOnNhd.pos_of_nonneg hU.isOpen_posSet hU.isPreconnected_posSet hharm.neg
      (fun z hz ↦ by simp only [Pi.neg_apply]; linarith [hle z hz]) hx
      (by simp only [Pi.neg_apply, neg_ne_zero]; exact hne)
    exact fun z hz ↦ by have := this z hz; simp only [Pi.neg_apply] at this; linarith
  by_cases hpΩ : p ∈ Ω
  · -- interior maximum
    have hqp : qs = q p := extendFrom_extends hqc p hpΩ
    have : h p = 0 := by
      simp only [hhdef]
      rw [hqp, hqdef]
      dsimp only
      rw [div_mul_cancel₀ _ (hU.fderiv_apply_pos hpΩ).ne', sub_self]
    linarith [hneg p hpΩ]
  -- boundary maximum: Hopf + Robin
  obtain ⟨F, ρ, hF⟩ := hch p ((hU.mem_freeBoundary_iff).2 ⟨hpK.1, hpΩ⟩) (hK0 p hpK)
  have hF0 := hF.apply_eq_zero hpK.1 hpΩ
  have hFe := hU.fderiv_chart_pos hF hF0
  have hqsp : qs = fderiv ℝ F p a / fderiv ℝ F p e :=
    extendFrom_eq hpK.1 ((hF.tendsto_fderiv a).div (hF.tendsto_fderiv e) hFe.ne')
  have hn : ‖∇ F p‖ = 1 := hF.norm_gradient p (mem_ball_self hF.pos) hF0
  have hF2 : ContDiffOn ℝ 2 F (ball p ρ) := hF.smooth.of_le (by norm_cast)
  obtain ⟨s₀, hs₀, hball⟩ := exists_ball_subset_pos hF.pos hF2 hF0 hn
  set H : E d → ℝ := fun z ↦ fderiv ℝ F z a - qs * fderiv ℝ F z e with hHdef
  have hHp : H p = 0 := by
    simp only [hHdef, hqsp]; rw [div_mul_cancel₀ _ hFe.ne', sub_self]
  have hBΩ : ∀ z ∈ ball (p + s₀ • ∇ F p) s₀, z ∈ Ω ∧ H z = h z := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := hball s₀ hs₀ le_rfl hz
    have hzU : 0 < U z := (hF.pos_iff hz2).2 hz1
    refine ⟨hzU, ?_⟩
    simp only [hHdef, hhdef, hF.fderiv_eq hz2 hzU]
  have hHharm : HarmonicOnNhd H (ball (p + s₀ • ∇ F p) s₀) := by
    have hS := hF.harmonicOnNhd
    have := (HarmonicOnNhd.fderiv_apply hF.isOpen_pos hS a).sub
      ((HarmonicOnNhd.fderiv_apply hF.isOpen_pos hS e).const_smul (c := qs))
    exact this.mono (hball s₀ hs₀ le_rfl)
  have hD : DifferentiableAt ℝ (fderiv ℝ F) p :=
    ((hF.contDiffAt (mem_ball_self hF.pos)).fderiv_right (m := 1) (by simp)).differentiableAt
      (by simp)
  have hHd : HasFDerivAt H ((fderiv ℝ (fderiv ℝ F) p).flip a -
      qs • (fderiv ℝ (fderiv ℝ F) p).flip e) p :=
    (hasFDerivAt_fderiv_apply_of_differentiableAt hD a).sub
      ((hasFDerivAt_fderiv_apply_of_differentiableAt hD e).const_mul qs)
  have hhopf := HasFDerivAt.hopf_neg hd hs₀ hn hHd hHharm
    (fun z hz ↦ by rw [(hBΩ z hz).2]; exact hneg z (hBΩ z hz).1) hHp
  have hR := fderiv_fderiv_gradient_apply hF.pos hF2 hF0 hF.norm_gradient
  simp only [sub_apply, smul_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul, hR a, hR e] at hhopf
  have : fderiv ℝ (fderiv ℝ F) p (∇ F p) (∇ F p) * fderiv ℝ F p a -
      qs * (fderiv ℝ (fderiv ℝ F) p (∇ F p) (∇ F p) * fderiv ℝ F p e) =
      fderiv ℝ (fderiv ℝ F) p (∇ F p) (∇ F p) * H p := by simp only [hHdef]; ring
  rw [this, hHp, mul_zero] at hhopf
  exact lt_irrefl _ hhopf

end IsLipschitzCone

end EllipticBernoulli
