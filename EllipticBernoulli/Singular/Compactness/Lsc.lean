/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Basic.Sobolev
public import Mathlib.Topology.UniformSpace.UniformConvergence
import EllipticBernoulli.Sobolev.Closure
import EllipticBernoulli.Sobolev.L2
import EllipticBernoulli.Sobolev.Lipschitz
import EllipticBernoulli.Sobolev.Uniqueness
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Weak convergence of gradients of uniformly Lipschitz sequences in a ball

Let `f k` be `L`-Lipschitz on the ball `B = B_{ρ₀}(x)` and `f k → f₀` uniformly on `B`.

* `tendstoLpLoc_of_tendstoUniformlyOn`: uniform convergence on an open set implies `L²_loc`
  convergence there.
* `lipschitzOnWith_of_tendsto`: `f₀` is `L`-Lipschitz on `B`.
* `exists_subseq_tendstoWeakL2_gradient_ball`: along a subsequence, `∇f_k ⇀ ∇f₀` weakly in
  `L²(B)`. The weak limit of a bounded subsequence (`exists_tendstoWeakL2_subseq`) is a weak
  gradient of `f₀` (`HasWeakGradient.of_tendsto`), hence equals `∇f₀` a.e. (uniqueness of weak
  gradients).

This is the local version of `exists_subseq_tendstoWeakL2_gradient`, which assumes global
Lipschitz bounds.
-/

open Set Filter Topology MeasureTheory Metric
open scoped Gradient NNReal ENNReal

namespace EllipticBernoulli

variable {d : ℕ}

/-- Uniform convergence on an open set `Ω` implies `L²_loc(Ω)` convergence, for functions
continuous on `Ω`. -/
public theorem tendstoLpLoc_of_tendstoUniformlyOn {Ω : Set (E d)} {f : ℕ → E d → ℝ}
    {f₀ : E d → ℝ} (hf : ∀ k, ContinuousOn (f k) Ω) (hf₀ : ContinuousOn f₀ Ω)
    (hconv : TendstoUniformlyOn f f₀ atTop Ω) :
    TendstoLpLoc 2 volume Ω f f₀ atTop := by
  intro K hKΩ hK
  set c : ℝ≥0∞ := volume K ^ (2 : ℝ≥0∞).toReal⁻¹ with hc
  have hcfin : c ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_lt_top.ne
  have hbd : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
      eLpNorm (f k - f₀) 2 (volume.restrict K) ≤ c * ENNReal.ofReal δ := by
    intro δ hδ
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hconv δ hδ] with k hk
    refine (eLpNorm_le_of_ae_bound (C := δ)
      (((hf k).mono hKΩ).sub (hf₀.mono hKΩ) |>.aestronglyMeasurable hK.measurableSet)
      ((ae_restrict_mem hK.measurableSet).mono fun y hy ↦ ?_)).trans (le_of_eq ?_)
    · rw [Pi.sub_apply, Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
      exact (hk y (hKΩ hy)).le
    · rw [Measure.restrict_apply_univ, mul_comm]
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hlim : Tendsto (fun δ : ℝ ↦ c * ENNReal.ofReal δ) (𝓝 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ))))
      (Or.inr hcfin)
    simpa using this
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually (ge_mem_nhds hε))
  have hδ : (0 : ℝ) < r / 2 := half_pos hr
  filter_upwards [hbd (r / 2) hδ] with k hk
  exact hk.trans (hr' (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; linarith))

/-- Spheres of positive radius are Lebesgue-null (also for `d = 0`, where they are empty). -/
public theorem volume_sphere_eq_zero_of_pos (x : E d) {r : ℝ} (hr : 0 < r) :
    volume (sphere x r) = 0 := by
  rcases subsingleton_or_nontrivial (E d) with h | h
  · have : sphere x r = ∅ := eq_empty_of_forall_notMem fun y hy ↦ by
      rw [mem_sphere, Subsingleton.elim y x, dist_self] at hy; exact hr.ne hy
    rw [this, measure_empty]
  · exact Measure.addHaar_sphere volume x r

/-- A pointwise limit of `L`-Lipschitz functions on `s` is `L`-Lipschitz on `s`. -/
public theorem lipschitzOnWith_of_tendsto {s : Set (E d)} {f : ℕ → E d → ℝ} {f₀ : E d → ℝ}
    {L : ℝ≥0} (hf : ∀ᶠ k in atTop, LipschitzOnWith L (f k) s)
    (hconv : ∀ y ∈ s, Tendsto (fun k ↦ f k y) atTop (𝓝 (f₀ y))) : LipschitzOnWith L f₀ s :=
  LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ le_of_tendsto
    ((hconv y hy).dist (hconv z hz)) (hf.mono fun _ hk ↦ hk.dist_le_mul y hy z hz)

/-- A function Lipschitz on an open set is locally Lipschitz there. -/
public theorem locallyLipschitzOn_of_lipschitzOnWith {s : Set (E d)} {f : E d → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) : LocallyLipschitzOn s f :=
  fun _ _ ↦ ⟨K, s, self_mem_nhdsWithin, hf⟩

/-- The gradient of a function `L`-Lipschitz on an open set `Ω` is bounded by `L` on `Ω`. -/
public theorem norm_gradient_le_of_lipschitzOnWith {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {f : E d → ℝ} {L : ℝ≥0} (hf : LipschitzOnWith L f Ω) {y : E d} (hy : y ∈ Ω) :
    ‖∇ f y‖ ≤ L := by
  rw [norm_gradient_eq_norm_fderiv]
  exact norm_fderiv_le_of_lipschitzOn ℝ (hΩ.mem_nhds hy) hf

/-- The gradient of an `L`-Lipschitz function on the ball `B` is in `L²(B)`, with norm at most
`|B|^{1/2} L`. -/
public theorem memLp_gradient_ball {x : E d} {ρ : ℝ} {f : E d → ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (ball x ρ)) :
    MemLp (∇ f) 2 (volume.restrict (ball x ρ)) ∧
      eLpNorm (∇ f) 2 (volume.restrict (ball x ρ)) ≤
        ENNReal.ofReal ((volume (ball x ρ)).toReal ^ (2 : ℝ≥0∞).toReal⁻¹ * L) := by
  have hbd : ∀ᵐ y ∂(volume.restrict (ball x ρ)), ‖∇ f y‖ ≤ L :=
    (ae_restrict_mem measurableSet_ball).mono fun y hy ↦
      norm_gradient_le_of_lipschitzOnWith isOpen_ball hf hy
  have hfin : IsFiniteMeasure (volume.restrict (ball x ρ)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  refine ⟨MemLp.of_bound (measurable_gradient f).aestronglyMeasurable _ hbd, ?_⟩
  refine (eLpNorm_le_of_ae_bound (measurable_gradient f).aestronglyMeasurable hbd).trans
    (le_of_eq ?_)
  rw [Measure.restrict_apply_univ, ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_toReal measure_ball_lt_top.ne, ENNReal.ofReal_coe_nnreal]

/-- **Weak convergence of the gradients in a ball.** If `f k` is `L`-Lipschitz on `B_{ρ₀}(x)` and
`f k → f₀` uniformly there, then `f₀` is `L`-Lipschitz on `B_{ρ₀}(x)` and, along a subsequence,
`∇f_k ⇀ ∇f₀` weakly in `L²(B_{ρ₀}(x))`. -/
public theorem exists_subseq_tendstoWeakL2_gradient_ball {x : E d} {ρ₀ : ℝ}
    {f : ℕ → E d → ℝ} {f₀ : E d → ℝ} {L : ℝ≥0}
    (hf : ∀ k, LipschitzOnWith L (f k) (ball x ρ₀))
    (hconv : TendstoUniformlyOn f f₀ atTop (ball x ρ₀)) :
    LipschitzOnWith L f₀ (ball x ρ₀) ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoWeakL2 volume (ball x ρ₀) (fun k ↦ ∇ (f (φ k))) (∇ f₀) atTop := by
  have hf₀ : LipschitzOnWith L f₀ (ball x ρ₀) :=
    lipschitzOnWith_of_tendsto (Eventually.of_forall hf) fun y hy ↦ hconv.tendsto_at hy
  refine ⟨hf₀, ?_⟩
  obtain ⟨φ, hφ, G₀, hG₀⟩ := exists_tendstoWeakL2_subseq volume (ball x ρ₀) (fun k ↦ ∇ (f k))
    _ (fun k ↦ (memLp_gradient_ball (hf k)).1) (fun k ↦ (memLp_gradient_ball (hf k)).2)
  have hH1 : ∀ k, MemH1Loc (ball x ρ₀) (f k) (∇ (f k)) := fun k ↦
    memH1Loc_gradient_of_locallyLipschitzOn isOpen_ball
      (locallyLipschitzOn_of_lipschitzOnWith (hf k))
  have hH1₀ : MemH1Loc (ball x ρ₀) f₀ (∇ f₀) :=
    memH1Loc_gradient_of_locallyLipschitzOn isOpen_ball (locallyLipschitzOn_of_lipschitzOnWith hf₀)
  have hconv' : TendstoUniformlyOn (fun k ↦ f (φ k)) f₀ atTop (ball x ρ₀) :=
    fun s hs ↦ hφ.tendsto_atTop.eventually (hconv s hs)
  have hW : HasWeakGradient (ball x ρ₀) f₀ G₀ :=
    HasWeakGradient.of_tendsto isOpen_ball (fun k ↦ (hH1 (φ k)).1)
      (hf₀.continuousOn.aestronglyMeasurable measurableSet_ball)
      (tendstoLpLoc_of_tendstoUniformlyOn (fun k ↦ (hf (φ k)).continuousOn) hf₀.continuousOn
        hconv')
      (fun K hKU hK ↦ hG₀.mono_set hK.measurableSet hKU)
  have hae : ∀ᵐ y ∂(volume.restrict (ball x ρ₀)), G₀ y = ∇ f₀ y :=
    hW.ae_eq_of_eqOn isOpen_ball isOpen_ball subset_rfl hH1₀.1 fun _ _ ↦ rfl
  exact ⟨φ, hφ, hG₀.congr_ae hae⟩

end EllipticBernoulli
