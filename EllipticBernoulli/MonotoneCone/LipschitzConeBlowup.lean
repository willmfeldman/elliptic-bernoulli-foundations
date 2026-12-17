/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.MonotoneCone.LipschitzConeRatio
public import EllipticBernoulli.Defs.Regularity
import EllipticBernoulli.Singular.Compactness.Homogeneity
import EllipticBernoulli.Singular.Reduction.Translation
import EllipticBernoulli.Singular.Reduction.Splitting
import EllipticBernoulli.TwoPhase.Rescaling
import EllipticBernoulli.Harmonic.Limit
import EllipticBernoulli.Harmonic.StrongMax
import EllipticBernoulli.Hodograph.Chart
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Lipschitz cones: blow-ups off the vertex

Let `U` be a Lipschitz cone (`IsLipschitzCone U e Γ`) in `ℝᵈ`, `d ≥ 2`, and `y ≠ 0` a
free-boundary point.

* `IsLipschitzCone.of_tendstoLocallyUniformly`: every blow-up limit `U₀` of `U` at `y` is again a
  Lipschitz cone with the same data `(e, Γ)`. The `Γ`-invariance of the positive phase passes to
  the limit by the strong maximum principle on the connected open set `B_ρ(x) + Γ`, where all the
  rescalings are positive and harmonic.
* `IsLipschitzCone.flat_of_invariant`: a Lipschitz cone invariant under translations along
  `y ≠ 0` factors through a Lipschitz cone in `ℝ^{d-1}` (data: the projections of `e` and `Γ`);
  so it is flat if Lipschitz cones in `ℝ^{d-1}` are.
* `IsLipschitzCone.hasOneSidedCharts`: if Lipschitz cones in `ℝ^{d-1}` are flat, then every
  free-boundary point `y ≠ 0` of `U` has a flat blow-up, hence a smooth one-sided chart
  (Kinderlehrer–Nirenberg, `chart_of_flat_blowup_univ`).

Blow-ups at free-boundary points: Weiss (1999); Alt–Caffarelli (1981), §4.7. The proof is new; it
follows the approach of the dimension reduction of Federer, as used for the singular set of
minimizers in G. S. Weiss, *Partial regularity for a minimum problem with free boundary*, J. Geom.
Anal. 9 (1999), 317–326.
-/

open Set Filter Topology Metric InnerProductSpace Pointwise
open scoped RealInnerProductSpace

public section

namespace EllipticBernoulli

variable {d : ℕ}

namespace IsLipschitzCone

variable {U : E d → ℝ} {e : E d} {Γ : Set (E d)} (hU : IsLipschitzCone U e Γ)
include hU

theorem blowup_pos_add {y x : E d} {r : ℝ} (hr : 0 < r) (hx : 0 < blowup U y r x) {a : E d}
    (ha : a ∈ Γ) : 0 < blowup U y r (x + a) := by
  simp only [blowup] at hx ⊢
  have h1 : 0 < U (y + r • x) := (div_pos_iff_of_pos_right hr).1 hx
  have h2 := hU.pos_add _ h1 _ (hU.smul_mem r hr a ha)
  rw [smul_add, ← add_assoc]
  exact div_pos h2 hr

/-- **Blow-ups off the vertex stay in the class.** -/
theorem of_tendstoLocallyUniformly {y : E d} {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) {U₀ : E d → ℝ}
    (hconv : TendstoLocallyUniformly (fun k ↦ blowup U y (r k)) U₀ atTop)
    (hc₀ : Continuous U₀) (hnn₀ : ∀ x, 0 ≤ U₀ x)
    (hmin₀ : IsLocalEnergyMinimizer univ (fun _ ↦ 1) U₀)
    (hhom₀ : ∀ t : ℝ, 0 < t → ∀ x, U₀ (t • x) = t * U₀ x)
    (hfb₀ : (0 : E d) ∈ freeBoundary U₀ univ) : IsLipschitzCone U₀ e Γ := by
  have hpt : ∀ x, Tendsto (fun k ↦ blowup U y (r k) x) atTop (𝓝 (U₀ x)) := fun x ↦
    (hconv.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)
  refine ⟨hc₀, hnn₀, hmin₀, hhom₀, ?_, hU.isOpen, hU.convex, hU.smul_mem, hU.mem, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := (closure_nonempty_iff.1 ⟨0, frontier_subset_closure hfb₀.1⟩)
    exact ⟨z, hz.2⟩
  · -- `Γ`-invariance via the strong maximum principle
    intro x hx a ha
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
      (hc₀.continuousAt.eventually (lt_mem_nhds (half_lt_self hx)))
    have hunif := (tendstoLocallyUniformly_iff_forall_isCompact.1 hconv) _
      (isCompact_closedBall x ρ)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1
      (Metric.tendstoUniformlyOn_iff.1 hunif _ (half_pos hx))
    have hposk : ∀ k ≥ k₀, ∀ z ∈ ball x ρ, 0 < blowup U y (r k) z := by
      intro k hk z hz
      have h1 := hk₀ k hk z (ball_subset_closedBall hz)
      have h2 := hball (show dist z x < ρ from hz)
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.1 h1).2]
    set W := ball x ρ + Γ with hW
    have hWo : IsOpen W := hU.isOpen.add_left
    have hWc : Convex ℝ W := (convex_ball x ρ).add hU.convex
    have hposW : ∀ k ≥ k₀, ∀ z ∈ W, 0 < blowup U y (r k) z := by
      rintro k hk _ ⟨b, hb, a', ha', rfl⟩
      exact hU.blowup_pos_add (hr k) (hposk k hk b hb) ha'
    have hharm : ∀ k, HarmonicOnNhd (blowup U y (r (k + k₀))) W := fun k ↦
      (harmonicOnNhd_blowup_posSet hU.harmonicOnNhd y (hr _)).mono
        fun z hz ↦ hposW _ (by omega) z hz
    have hconv' : TendstoLocallyUniformlyOn (fun k ↦ blowup U y (r (k + k₀))) U₀ atTop W := by
      refine TendstoLocallyUniformly.tendstoLocallyUniformlyOn ?_
      intro u hu z
      obtain ⟨t, ht, hev⟩ := hconv u hu z
      exact ⟨t, ht, (tendsto_add_atTop_nat k₀).eventually hev⟩
    have hU₀h := (harmonicOnNhd_of_tendstoLocallyUniformlyOn hWo hharm hconv').1
    set ε := ρ / (2 * (‖e‖ + 1)) with hε
    have hε0 : 0 < ε := by positivity
    have hxW : x ∈ W := by
      refine ⟨x - ε • e, ?_, ε • e, hU.smul_mem ε hε0 e hU.mem, sub_add_cancel _ _⟩
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hε0.le, hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg e]
    have hxa : x + a ∈ W := ⟨x, mem_ball_self hρ, a, ha, rfl⟩
    exact HarmonicOnNhd.pos_of_nonneg hWo hWc.isPreconnected hU₀h (fun z _ ↦ hnn₀ z) hxW
      hx.ne' (x + a) hxa
  · -- monotonicity along `e`
    intro x s hs
    refine le_of_tendsto_of_tendsto' (hpt x) (hpt (x + s • e)) fun k ↦ ?_
    simp only [blowup]
    have h := hU.monotone (y + r k • x) (r k * s) (mul_nonneg (hr k).le hs)
    rw [add_assoc, ← smul_smul, ← smul_add] at h
    exact div_le_div_of_nonneg_right h (hr k).le

/-- **Factorization.** A Lipschitz cone invariant along `y ≠ 0` is flat, provided Lipschitz cones
in dimension `d - 1` are. -/
theorem flat_of_invariant {y : E d} (hy : y ≠ 0) (hinv : ∀ x, ∀ t : ℝ, U (x + t • y) = U x)
    (hlow : ∀ m, m + 1 = d → LipschitzConeFlatIn m) :
    ∃ ν : E d, ‖ν‖ = 1 ∧ ∀ x, U x = max ⟪x, ν⟫ 0 := by
  set V : Submodule ℝ (E d) := ℝ ∙ y with hV
  have hinv' : ∀ x, ∀ v ∈ V, U (x + v) = U x := by
    intro x v hv
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hv
    exact hinv x t
  obtain ⟨m, b, hdim, hfac, hwmin⟩ := exists_isLocalEnergyMinimizer_factor V hU.minimizer hinv'
  rw [hV, finrank_span_singleton hy] at hdim
  set ι : E m → E d := fun z ↦ (b.repr.symm z : E d) with hι
  set P : E d →ₗ[ℝ] E m :=
    b.repr.toLinearEquiv.toLinearMap ∘ₗ (Vᗮ.orthogonalProjectionOnto).toLinearMap with hP
  set W : E m → ℝ := fun z ↦ U (ι z) with hW
  have hPapp : ∀ x, P x = b.repr (Vᗮ.orthogonalProjectionOnto x) := fun x ↦ rfl
  have hUW : ∀ x, U x = W (P x) := fun x ↦ by rw [hfac x, hPapp]
  have hPι : ∀ z, P (ι z) = z := by
    intro z
    rw [hPapp]
    have : Vᗮ.orthogonalProjectionOnto (ι z) = b.repr.symm z :=
      Vᗮ.orthogonalProjectionOnto_mem_subspace_eq_self (b.repr.symm z)
    rw [this, LinearIsometryEquiv.apply_symm_apply]
  have hιsmul : ∀ (t : ℝ) z, ι (t • z) = t • ι z := fun t z ↦ by simp [hι]
  have hPsurj : Function.Surjective P := fun z ↦ ⟨ι z, hPι z⟩
  have hWcl : IsLipschitzCone W (P e) (P '' Γ) := by
    refine ⟨hU.continuous.comp (continuous_subtype_val.comp b.repr.symm.continuous),
      fun z ↦ hU.nonneg _, hwmin, fun t ht z ↦ ?_, ?_, ?_, hU.convex.linear_image P, ?_,
      ⟨e, hU.mem, rfl⟩, ?_, ?_⟩
    · simp only [hW, hιsmul, hU.homogeneous t ht]
    · obtain ⟨x, hx⟩ := hU.exists_pos
      exact ⟨P x, by rw [← hUW]; exact hx⟩
    · exact (P.isOpenMap_of_finiteDimensional hPsurj) Γ hU.isOpen
    · rintro t ht _ ⟨a, ha, rfl⟩
      exact ⟨t • a, hU.smul_mem t ht a ha, map_smul P t a⟩
    · rintro z hz _ ⟨a, ha, rfl⟩
      have h := hU.pos_add (ι z) hz a ha
      rwa [hUW, map_add, hPι] at h
    · intro z s hs
      have h := hU.monotone (ι z) s hs
      rwa [hUW (ι z + s • e), map_add, hPι, map_smul] at h
  obtain ⟨ν', hν', hflat⟩ := (lipschitzConeFlatIn_iff.1 (hlow m hdim)) hWcl
  refine ⟨ι ν', by
    rw [hι]; dsimp only; rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map, hν'], fun x ↦ ?_⟩
  have key : ⟪P x, ν'⟫ = ⟪x, ι ν'⟫ := by
    rw [hPapp, ← LinearIsometryEquiv.inner_map_map b.repr.symm,
      LinearIsometryEquiv.symm_apply_apply]
    change ⟪(Vᗮ.orthogonalProjectionOnto x : E d), (b.repr.symm ν' : E d)⟫ = _
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (b.repr.symm ν').2]
  rw [hUW, hflat, key]

/-- **Charts off the vertex** (induction step). If Lipschitz cones in dimension `d - 1` are flat,
then every free-boundary point `y ≠ 0` of a Lipschitz cone in `ℝᵈ`, `d ≥ 2`, has a smooth
one-sided chart. -/
theorem hasOneSidedCharts (hd : 2 ≤ d) (hlow : ∀ m, m + 1 = d → LipschitzConeFlatIn m) :
    HasOneSidedCharts U := by
  intro y hy hy0
  set r : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) with hrdef
  have hr : ∀ k, 0 < r k := fun k ↦ by positivity
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, hφ, U₀, L, hlip, hconv, hmin₀, hnn₀, -, hfb₀, hhom₀⟩ :=
    exists_blowup_limit_homogeneous hd isOpen_univ hU.continuous.continuousOn
      (fun x _ ↦ hU.nonneg x) hU.minimizer hy hr hr0
  have hU₀ : IsLipschitzCone U₀ e Γ :=
    hU.of_tendstoLocallyUniformly (fun k ↦ hr (φ k)) hconv hlip.continuous hnn₀ hmin₀ hhom₀ hfb₀
  have hblow : IsBlowupLimit U y U₀ :=
    ⟨fun k ↦ r (φ k), fun k ↦ hr (φ k), hr0.comp hφ.tendsto_atTop, hconv⟩
  have hinv : ∀ x, ∀ t : ℝ, U₀ (x + t • y) = U₀ x := fun x t ↦
    blowup_translation_invariant_of_minimizer hU.continuous hU.nonneg hU.minimizer
      hU.homogeneous hy hblow x t
  obtain ⟨ν, hν, hflat⟩ := hU₀.flat_of_invariant hy0 hinv hlow
  have hblow' : IsBlowupLimit U y (fun x ↦ max (inner ℝ x ν) 0) := by
    have : U₀ = fun x ↦ max (inner ℝ x ν) 0 := funext hflat
    rwa [← this]
  obtain ⟨ρ, hρ, F, hsm, heq, -, hgrad, hlap, -⟩ :=
    chart_of_flat_blowup_univ hd hU.continuous hU.nonneg hU.minimizer hy hν hblow'
  exact ⟨F, ρ, hρ, hsm, heq, hgrad, hlap⟩

end IsLipschitzCone

end EllipticBernoulli
