/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.MonotoneCone
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import EllipticBernoulli.Variational.EnergyMinimizer
import EllipticBernoulli.Harmonic.StrongMax
import EllipticBernoulli.Harmonic.GradientEstimate
import EllipticBernoulli.MonotoneCone.ToolkitMonotone
import Mathlib.Analysis.Convex.Topology

/-!
# Lipschitz cones: elementary properties

`IsLipschitzCone U e Γ` bundles the hypotheses of `LipschitzConeFlatIn`: `U ≥ 0` is a nonzero,
continuous, one-homogeneous global minimizer of `∫ |∇v|² + 1_{v>0}`, monotone along `e`, and its
positive phase `Ω = {U > 0}` is invariant under translations by an open convex cone `Γ ∋ e`.

Elementary consequences:
* `IsLipschitzCone.apply_zero`: `U 0 = 0`;
* `IsLipschitzCone.pos_of_mem`: `Γ ⊆ Ω`;
* `IsLipschitzCone.isPreconnected_posSet`: `Ω` is connected;
* `IsLipschitzCone.harmonicOnNhd`: `U` is harmonic (hence smooth) in `Ω`;
* `IsLipschitzCone.fderiv_smul`, `IsLipschitzCone.fderiv_apply_self`: the gradient is
  `0`-homogeneous, and Euler's identity `∇U(x) · x = U(x)` holds in `Ω`;
* `IsLipschitzCone.fderiv_apply_pos`: `∂_e U > 0` in `Ω`.

The proof that such cones are flat is new; it follows the approach of Caffarelli's flatness
theory (L. Caffarelli, *A Harnack inequality approach to the regularity of free boundaries.
Part I: Lipschitz free boundaries are `C^{1,α}`*, Rev. Mat. Iberoam. 3 (1987), 139–162) by
reducing to blow-ups, combined with a Hopf-lemma argument for the ratio of two directional
derivatives (cf. D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure
Appl. Math. 64 (2011), 538–555).
-/

open Set Filter Topology Metric InnerProductSpace
open scoped ContDiff Laplacian

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- The hypotheses of `LipschitzConeFlatIn`, bundled: `U ≥ 0` is a nonzero, continuous,
one-homogeneous global minimizer, monotone along `e`, whose positive phase is invariant under
translations by the open convex cone `Γ ∋ e`. -/
structure IsLipschitzCone (U : E d → ℝ) (e : E d) (Γ : Set (E d)) : Prop where
  continuous : Continuous U
  nonneg : ∀ x, 0 ≤ U x
  minimizer : IsLocalEnergyMinimizer univ (fun _ ↦ 1) U
  homogeneous : ∀ t : ℝ, 0 < t → ∀ x, U (t • x) = t * U x
  exists_pos : ∃ x, 0 < U x
  isOpen : IsOpen Γ
  convex : Convex ℝ Γ
  smul_mem : ∀ t : ℝ, 0 < t → ∀ a ∈ Γ, t • a ∈ Γ
  mem : e ∈ Γ
  pos_add : ∀ x, 0 < U x → ∀ a ∈ Γ, 0 < U (x + a)
  monotone : ∀ x, ∀ s : ℝ, 0 ≤ s → U x ≤ U (x + s • e)

/-- `LipschitzConeFlatIn d` in terms of `IsLipschitzCone`. -/
theorem lipschitzConeFlatIn_iff : LipschitzConeFlatIn d ↔
    ∀ {U : E d → ℝ} {e : E d} {Γ : Set (E d)}, IsLipschitzCone U e Γ →
      ∃ ν : E d, ‖ν‖ = 1 ∧ ∀ x, U x = max (inner ℝ x ν) 0 :=
  ⟨fun h _ _ _ hU ↦ h hU.1 hU.2 hU.3 hU.4 hU.5 hU.6 hU.7 hU.8 hU.9 hU.10 hU.11,
    fun h _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ↦
      h ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

namespace IsLipschitzCone

variable {U : E d → ℝ} {e : E d} {Γ : Set (E d)} (hU : IsLipschitzCone U e Γ)
include hU

theorem apply_zero : U 0 = 0 := by
  have := hU.homogeneous 2 two_pos 0
  rw [smul_zero] at this
  linarith

theorem isOpen_posSet : IsOpen {x | 0 < U x} := isOpen_lt continuous_const hU.continuous

theorem pos_smul {x : E d} (hx : 0 < U x) {t : ℝ} (ht : 0 < t) : 0 < U (t • x) := by
  rw [hU.homogeneous t ht]; positivity

theorem ne_zero_of_pos {x : E d} (hx : 0 < U x) : x ≠ 0 := by
  rintro rfl; rw [hU.apply_zero] at hx; exact lt_irrefl _ hx

/-- There are points of the positive phase arbitrarily close to the vertex. -/
theorem exists_pos_norm_lt {δ : ℝ} (hδ : 0 < δ) : ∃ x, 0 < U x ∧ ‖x‖ < δ := by
  obtain ⟨x₀, hx₀⟩ := hU.exists_pos
  have hn : 0 < ‖x₀‖ := norm_pos_iff.2 (hU.ne_zero_of_pos hx₀)
  refine ⟨(δ / (2 * ‖x₀‖)) • x₀, hU.pos_smul hx₀ (by positivity), ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-- `Γ ⊆ Ω`. -/
theorem pos_of_mem {a : E d} (ha : a ∈ Γ) : 0 < U a := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU.isOpen a ha
  obtain ⟨x, hx, hxδ⟩ := hU.exists_pos_norm_lt hδ
  have hmem : a - x ∈ Γ := hball (by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hxδ)
  simpa using hU.pos_add x hx _ hmem

theorem segment_subset {x v : E d} (hx : 0 < U x) (hv : v ∈ Γ) :
    segment ℝ x (x + v) ⊆ {y | 0 < U y} := by
  rw [segment_eq_image']
  rintro _ ⟨θ, hθ, rfl⟩
  simp only [add_sub_cancel_left, mem_ofPred_eq]
  rcases hθ.1.lt_or_eq with h | h
  · exact hU.pos_add x hx _ (hU.smul_mem θ h v hv)
  · rw [← h, zero_smul, add_zero]; exact hx

/-- The positive phase is connected. -/
theorem isPreconnected_posSet : IsPreconnected {x | 0 < U x} := by
  refine isPreconnected_of_forall_pair fun x hx x' hx' ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU.isOpen e hU.mem
  set T : ℝ := (‖x - x'‖ + 1) / ε with hT
  have hT0 : 0 < T := by positivity
  have hmem : T⁻¹ • (x - x') + e ∈ Γ := by
    refine hball ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, norm_inv,
      Real.norm_of_nonneg hT0.le, hT, inv_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hb : x - x' + T • e ∈ Γ := by
    have := hU.smul_mem T hT0 _ hmem
    rwa [smul_add, smul_smul, mul_inv_cancel₀ hT0.ne', one_smul] at this
  have hTe : T • e ∈ Γ := hU.smul_mem T hT0 e hU.mem
  have hend : x' + (x - x' + T • e) = x + T • e := by abel
  refine ⟨segment ℝ x (x + T • e) ∪ segment ℝ x' (x' + (x - x' + T • e)),
    union_subset (hU.segment_subset hx hTe) (hU.segment_subset hx' hb),
    Or.inl (left_mem_segment _ _ _), Or.inr (left_mem_segment _ _ _), ?_⟩
  refine IsPreconnected.union (x + T • e) (right_mem_segment _ _ _) ?_
    (convex_segment _ _).isPreconnected (convex_segment _ _).isPreconnected
  rw [hend]; exact right_mem_segment _ _ _

/-- `U` is smooth and harmonic in its positive phase (it is its own regular representative). -/
theorem regular : ContDiffOn ℝ ∞ U {x | 0 < U x} ∧ ∀ x, 0 < U x → Δ U x = 0 := by
  obtain ⟨v, hvu, hlip, -, hsm, hΔ⟩ :=
    exists_regular_representative_univ (Eventually.of_forall hU.nonneg) hU.minimizer
  have hv : v = U :=
    (Continuous.ae_eq_iff_eq MeasureTheory.volume hlip.continuous hU.continuous).1 hvu
  subst hv
  exact ⟨hsm, hΔ⟩

theorem harmonicOnNhd : HarmonicOnNhd U {x | 0 < U x} := by
  intro x hx
  refine ⟨(hU.regular.1.contDiffAt (hU.isOpen_posSet.mem_nhds hx)).of_le (by norm_cast), ?_⟩
  filter_upwards [hU.isOpen_posSet.mem_nhds hx] with y hy using hU.regular.2 y hy

theorem differentiableAt {x : E d} (hx : 0 < U x) : DifferentiableAt ℝ U x :=
  (hU.regular.1.contDiffAt (hU.isOpen_posSet.mem_nhds hx)).differentiableAt (by simp)

/-- The gradient is `0`-homogeneous in the positive phase. -/
theorem fderiv_smul {x : E d} (hx : 0 < U x) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ U (t • x) = fderiv ℝ U x := by
  have h1 : HasFDerivAt (fun y ↦ U (t • y))
      ((fderiv ℝ U (t • x)).comp (t • ContinuousLinearMap.id ℝ (E d))) x :=
    (hU.differentiableAt (hU.pos_smul hx ht)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul t)
  have h2 : HasFDerivAt (fun y ↦ U (t • y)) (t • fderiv ℝ U x) x := by
    have := (hU.differentiableAt hx).hasFDerivAt.const_smul t
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    simp [hU.homogeneous t ht, smul_eq_mul]
  have h := h1.unique h2
  ext v
  have hv := congrArg (fun L ↦ L v) h
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq, map_smul, smul_eq_mul] at hv
  exact mul_left_cancel₀ ht.ne' hv

/-- Euler's identity `∇U(x) · x = U(x)` in the positive phase. -/
theorem fderiv_apply_self {x : E d} (hx : 0 < U x) : fderiv ℝ U x x = U x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ U (t • x)) (fderiv ℝ U x x) 1 := by
    have hl : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have hU' : HasFDerivAt U (fderiv ℝ U x) ((1 : ℝ) • x) := by
      rw [one_smul]; exact (hU.differentiableAt hx).hasFDerivAt
    exact hU'.comp_hasDerivAt (1 : ℝ) hl
  have h2 : HasDerivAt (fun t : ℝ ↦ U (t • x)) (U x) 1 := by
    have : HasDerivAt (fun t : ℝ ↦ t * U x) (U x) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (U x)
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds one_pos] with t ht
    exact hU.homogeneous t ht x
  exact h1.unique h2

theorem fderiv_apply_nonneg {x : E d} (hx : 0 < U x) : 0 ≤ fderiv ℝ U x e :=
  fderiv_apply_nonneg_of_monotone isOpen_univ (fun y _ s hs _ ↦ hU.monotone y s hs)
    (mem_univ x) (hU.differentiableAt hx)

/-- `U` is unbounded along `x + s e`, `s → ∞`. -/
theorem exists_lt_add_smul {x : E d} (hx : 0 < U x) : ∃ s : ℝ, 0 ≤ s ∧ U x < U (x + s • e) := by
  have he : 0 < U e := hU.pos_of_mem hU.mem
  have hlim : Tendsto (fun s : ℝ ↦ U (s⁻¹ • x + e)) atTop (𝓝 (U e)) := by
    have : Tendsto (fun s : ℝ ↦ s⁻¹ • x + e) atTop (𝓝 e) := by
      simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const x).add_const e
    exact (hU.continuous.tendsto e).comp this
  obtain ⟨s, hs1, hs2⟩ := ((hlim.eventually (lt_mem_nhds (half_lt_self he))).and
    (eventually_gt_atTop (2 * U x / U e + 1 : ℝ))).exists
  have hs0 : 0 < s := by
    have : 0 ≤ 2 * U x / U e := by positivity
    linarith
  refine ⟨s, hs0.le, ?_⟩
  have heq : x + s • e = s • (s⁻¹ • x + e) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
  rw [heq, hU.homogeneous s hs0]
  have h3 : 2 * U x / U e < s := by linarith
  rw [div_lt_iff₀ he] at h3
  nlinarith

/-- `∂_e U > 0` in the positive phase (strong maximum principle). -/
theorem fderiv_apply_pos {x : E d} (hx : 0 < U x) : 0 < fderiv ℝ U x e := by
  refine (hU.fderiv_apply_nonneg hx).lt_of_ne fun h0 ↦ ?_
  have hw := HarmonicOnNhd.fderiv_apply hU.isOpen_posSet hU.harmonicOnNhd e
  have hz := HarmonicOnNhd.eq_zero_of_nonneg_of_eq_zero hU.isOpen_posSet hU.isPreconnected_posSet
    hw (fun y hy ↦ hU.fderiv_apply_nonneg hy) hx h0.symm
  obtain ⟨s, hs, hlt⟩ := hU.exists_lt_add_smul hx
  have := eq_add_smul_of_fderiv_apply_eq_zero (C := {y | 0 < U y}) hs (fun t ht ↦ by
      rcases ht.1.lt_or_eq with h | h
      · exact hU.pos_add x hx _ (hU.smul_mem t h e hU.mem)
      · rw [← h, zero_smul, add_zero]; exact hx)
    (fun y hy ↦ hU.differentiableAt hy) hz
  rw [this] at hlt
  exact lt_irrefl _ hlt

end IsLipschitzCone

end EllipticBernoulli
