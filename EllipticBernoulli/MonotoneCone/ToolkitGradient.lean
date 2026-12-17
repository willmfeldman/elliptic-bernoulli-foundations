/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Variational
public import EllipticBernoulli.Basic.Setting
public import EllipticBernoulli.Defs.Regularity
public import Mathlib.Analysis.Calculus.Gradient.Basic
import EllipticBernoulli.Singular.Component
import EllipticBernoulli.Variational.OneSided
import EllipticBernoulli.Viscosity.Harmonic
import EllipticBernoulli.Viscosity.Calculus
import EllipticBernoulli.Harmonic.StrongMax
import EllipticBernoulli.Harmonic.GradientEstimate
import EllipticBernoulli.Flatness.Barriers
import EllipticBernoulli.Flatness.TestCalculus
import EllipticBernoulli.Classical.Viscosity
import EllipticBernoulli.Classical.BlowupExtraction
import EllipticBernoulli.Singular.Compactness.Stability
import EllipticBernoulli.Singular.Compactness.Blowup
import EllipticBernoulli.Singular.Compactness.Lsc
import EllipticBernoulli.Singular.Lipschitz
import EllipticBernoulli.Harmonic.Limit
import EllipticBernoulli.Harmonic.Harnack
import EllipticBernoulli.Harmonic.Liouville
import EllipticBernoulli.Viscosity.Affine
import EllipticBernoulli.TwoPhase.ACF
import EllipticBernoulli.MonotoneCone.Toolkit

/-!
# The gradient bound `|∇u| ≤ 1` for global minimizers

Let `v ≥ 0` be a continuous global minimizer of `J(w, B) = ∫_B |∇w|² + |{w > 0} ∩ B|`, `d ≥ 2`.

* `IsLocalEnergyMinimizer.norm_gradient_le_one`: `|∇v| ≤ 1` in `{v > 0}`.
* `norm_gradient_lt_of_le_of_one_lt` (rigidity): if `|∇v| ≤ s` in `{v > 0}` for some `s > 1`,
  then `|∇v| < s` in `{v > 0}`.
* `exists_limit_of_pos_ball` (compactness): rescaled minimizers on growing balls, uniformly
  Lipschitz and positive on `B_1(0)`, have a subsequence converging locally uniformly to a global
  minimizer `v` with `v(0) > 0`; gradients converge at every point of `{v > 0}`.
* `blowup_data_of_mem_posSet`: the rescaling `y ↦ u(x + δ y)/δ` at a positive
  point `x`, `δ = dist(x, {u > 0}ᶜ)`, satisfies the hypotheses of the compactness lemma.

## Proof of the rigidity

Suppose `|∇v(y₀)| = s`, `v(y₀) > 0`, and put `n = ∇v(y₀)/s`. The harmonic function `∂_n v ≤ s`
attains its maximum `s` at `y₀`, so `∂_n v ≡ s` on the component `Ω` of `{v > 0}` containing
`y₀` (strong maximum principle), and then `∇v ≡ s n` on `Ω` because `|∇v| ≤ s`. Hence
`v = s (⟪x, n⟫ - c)` on `Ω`, and `Ω` is the whole half-space `H = {⟪x, n⟫ > c}` (`Ω` is
relatively clopen in `H`). At a point `p` of `∂H` the function
`ψ(y) = a τ + τ²`, `τ = ⟪y, n⟫ - c`, `a = (1 + s)/2`, touches `v` from below, with `Δψ = 2 > 0`
and `|∇ψ(p)| ≥ a > 1`: this contradicts the viscosity supersolution property of `v`.

## Proof of the bound

If `s = sup_{v > 0} |∇v| > 1` (finite by the universal Lipschitz bound), rescale at points `x_k`
with `|∇v(x_k)| → s` by `dist(x_k, {v = 0})`; the limit is a global minimizer attaining `s` at
an interior point of its positive phase, which the rigidity step excludes. A minimizer without
zeros is a positive harmonic function on `ℝᵈ`, hence constant.

The bound is used near the free boundary in De Silva–Jerison, *A gradient bound for free
boundary graphs*, Comm. Pure Appl. Math. 64 (2011); for the free-boundary condition in the
viscosity sense see Alt–Caffarelli (1981), §6, and Caffarelli–Salsa, *A Geometric Approach to Free
Boundary Problems*, Ch. 1.
-/

open Set Filter Topology Metric InnerProductSpace
open scoped Gradient Laplacian ContDiff RealInnerProductSpace NNReal

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- If `|w| ≤ s`, `⟪w, n⟫ = s` and `|n| = 1`, then `w = s n`. -/
private theorem eq_smul_of_norm_le_of_inner_eq {w n : E d} {s : ℝ} (hn : ‖n‖ = 1)
    (hw : ‖w‖ ≤ s) (hwn : ⟪w, n⟫ = s) : w = s • n := by
  have h0 : 0 ≤ s := (norm_nonneg w).trans hw
  have hsq : ‖w - s • n‖ ^ 2 = ‖w‖ ^ 2 - 2 * s * ⟪w, n⟫ + s ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, inner_smul_right, hn, Real.norm_of_nonneg h0]
    ring
  have hw2 : ‖w‖ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have : ‖w - s • n‖ ^ 2 ≤ 0 := by rw [hsq, hwn]; nlinarith
  have : ‖w - s • n‖ = 0 := by nlinarith [norm_nonneg (w - s • n)]
  rwa [norm_eq_zero, sub_eq_zero] at this

/-- The affine function `x ↦ s (⟪x, n⟫ - c)` has gradient `s n`. -/
private theorem hasGradientAt_affine (s c : ℝ) (n x : E d) :
    HasGradientAt (fun y : E d ↦ s * (⟪y, n⟫ - c)) (s • n) x := by
  have h := hasGradientAt_mul_inner_add_mul (W := fun _ : E d ↦ (0 : ℝ)) (G := 0) (e := n)
    (x := x) (hasGradientAt_const x 0) s (-(s * c)) 0
  have hf : (fun y : E d ↦ s * ⟪y, n⟫ + -(s * c) + 0 * (fun _ : E d ↦ (0 : ℝ)) y) =
      fun y ↦ s * (⟪y, n⟫ - c) := by funext y; ring
  rw [hf] at h
  simpa using h

/-- **Rigidity for the gradient bound.** Let `v ≥ 0` be a continuous global minimizer (`Q ≡ 1`)
and `s > 1`. If `|∇v| ≤ s` in `{v > 0}`, then `|∇v| < s` in `{v > 0}`. -/
theorem norm_gradient_lt_of_le_of_one_lt {v : E d → ℝ} (hc : Continuous v)
    (hnn : ∀ y, 0 ≤ v y) (hmin : IsLocalEnergyMinimizer univ (fun _ ↦ 1) v) {s : ℝ}
    (hs : 1 < s) (hle : ∀ y, 0 < v y → ‖∇ v y‖ ≤ s) :
    ∀ y, 0 < v y → ‖∇ v y‖ < s := by
  intro y₀ hy₀
  refine lt_of_le_of_ne (hle y₀ hy₀) fun heq ↦ ?_
  have hs0 : 0 < s := by linarith
  have hvisc : IsViscSolution univ (fun _ ↦ 1) v :=
    IsLocalEnergyMinimizer.isViscSolution isOpen_univ continuousOn_const
      (fun _ _ ↦ zero_le_one) hc.continuousOn (fun y _ ↦ hnn y) hmin
  set D := posSet v univ with hDdef
  have hDo : IsOpen D := isOpen_posSet isOpen_univ hc.continuousOn
  have hH : HarmonicOnNhd v D := IsViscSolution.harmonicOnNhd_posSet isOpen_univ hvisc
  have hmemD : ∀ y, 0 < v y → y ∈ D := fun y h ↦ ⟨mem_univ y, h⟩
  set Ω := connectedComponentIn D y₀ with hΩdef
  have hΩD : Ω ⊆ D := connectedComponentIn_subset _ _
  have hΩo : IsOpen Ω := hDo.connectedComponentIn
  have hΩc : IsPreconnected Ω := isPreconnected_connectedComponentIn
  have hy₀Ω : y₀ ∈ Ω := mem_connectedComponentIn (hmemD y₀ hy₀)
  have hdiff : ∀ x ∈ D, DifferentiableAt ℝ v x := fun x hx ↦
    ((hH x hx).1.differentiableAt (by norm_num))
  -- the direction `n`
  set n : E d := s⁻¹ • ∇ v y₀ with hndef
  have hn : ‖n‖ = 1 := by
    rw [hndef, norm_smul, heq, Real.norm_of_nonneg (inv_nonneg.2 hs0.le), inv_mul_cancel₀ hs0.ne']
  -- `∂_n v ≡ s` on `Ω`
  set w : E d → ℝ := fun x ↦ fderiv ℝ v x n with hwdef
  have hw : HarmonicOnNhd w Ω := (HarmonicOnNhd.fderiv_apply hDo hH n).mono hΩD
  have hwle : ∀ x ∈ Ω, w x ≤ s := fun x hx ↦ by
    simp only [hwdef, fderiv_apply_eq_inner_gradient]
    calc ⟪∇ v x, n⟫ ≤ ‖∇ v x‖ * ‖n‖ := real_inner_le_norm _ _
      _ ≤ s := by rw [hn, mul_one]; exact hle x (hΩD hx).2
  have hwy₀ : w y₀ = s := by
    simp only [hwdef, fderiv_apply_eq_inner_gradient, hndef, inner_smul_right,
      real_inner_self_eq_norm_sq, heq]
    field_simp
  have hwconst := HarmonicOnNhd.eqOn_of_isMaxOn hΩo hΩc hw hy₀Ω
    (fun x hx ↦ by simp only [mem_ofPred_eq, hwy₀]; exact hwle x hx)
  have hgrad : ∀ x ∈ Ω, ∇ v x = s • n := fun x hx ↦ by
    refine eq_smul_of_norm_le_of_inner_eq hn (hle x (hΩD hx).2) ?_
    have := hwconst hx
    simp only [hwdef, fderiv_apply_eq_inner_gradient] at this
    rw [this, ← fderiv_apply_eq_inner_gradient]
    exact hwy₀
  -- `v` is affine on `Ω`
  set c : ℝ := ⟪y₀, n⟫ - v y₀ / s with hcdef
  set g : E d → ℝ := fun y ↦ s * (⟪y, n⟫ - c) with hgdef
  have hg : ∀ x, HasGradientAt g (s • n) x := hasGradientAt_affine s c n
  have hgy₀ : v y₀ = g y₀ := by simp only [hgdef, hcdef]; field_simp; ring
  have hvg : EqOn v g Ω := by
    refine hΩo.eqOn_of_fderiv_eq hΩc (fun x hx ↦ (hdiff x (hΩD hx)).differentiableWithinAt)
      (fun x _ ↦ (hg x).differentiableAt.differentiableWithinAt) (fun x hx ↦ ?_) hy₀Ω hgy₀
    have h1 : ∇ v x = ∇ g x := by rw [hgrad x hx, (hg x).gradient]
    have h2 := congrArg (toDual ℝ (E d)) h1
    simpa [gradient] using h2
  -- `Ω` is the half-space `H`
  set H : Set (E d) := {x | c < ⟪x, n⟫} with hHdef
  have hgpos : ∀ x, x ∈ H ↔ 0 < g x := fun x ↦ by
    simp only [hHdef, mem_ofPred_eq, hgdef]
    constructor
    · intro h; exact mul_pos hs0 (by linarith)
    · intro h; by_contra h'; push Not at h'; nlinarith
  have hHo : IsOpen H := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hHc : IsPreconnected H := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
    simp only [hHdef, mem_ofPred_eq, inner_add_left, inner_smul_left,
      RCLike.conj_to_real] at hx hy ⊢
    rcases ha.lt_or_eq with ha' | rfl
    · have hc' : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb]
    · simp only [zero_add] at hab; subst hab; simpa using hy
  have hvgcl : EqOn v g (closure Ω) :=
    hvg.of_subset_closure hc.continuousOn (by fun_prop) subset_closure subset_rfl
  have hHΩ : H ⊆ Ω := by
    refine hHc.subset_of_closure_inter_subset hΩo ⟨y₀, ?_, hy₀Ω⟩ fun x ⟨hxcl, hxH⟩ ↦ ?_
    · rw [hgpos, ← hgy₀]; exact hy₀
    · have hvx : 0 < v x := by rw [hvgcl hxcl]; exact (hgpos x).1 hxH
      exact mem_connectedComponentIn_of_mem_closure hDo hxcl (hmemD x hvx)
  -- a boundary point `p` of `H`
  set p : E d := y₀ + (c - ⟪y₀, n⟫) • n with hpdef
  have hpn : ⟪p, n⟫ = c := by
    simp only [hpdef, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hn,
      RCLike.conj_to_real]
    ring
  have hτ : ∀ y, ⟪y, n⟫ - c = ⟪y - p, n⟫ := fun y ↦ by rw [inner_sub_left, hpn]
  have hvH : ∀ y, c < ⟪y, n⟫ → v y = s * (⟪y, n⟫ - c) := fun y hy ↦ hvg (hHΩ hy)
  have hvp : v p = 0 := by
    have h1 : Tendsto (fun t : ℝ ↦ v (p + t • n)) (𝓝[>] 0) (𝓝 (v p)) :=
      hc.continuousAt.tendsto.comp (tendsto_ray p n)
    have h2 : Tendsto (fun t : ℝ ↦ v (p + t • n)) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Tendsto (fun t : ℝ ↦ s * t) (𝓝[>] 0) (𝓝 0) := by
        exact (((continuous_const (y := s)).mul continuous_id).tendsto' 0 0
          (by simp)).mono_left nhdsWithin_le_nhds
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hpt : ⟪p + t • n, n⟫ = c + t := by
        rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hn, hpn]; simp
      rw [hvH _ (by rw [hpt]; linarith), hpt]; ring
    exact tendsto_nhds_unique h1 h2
  -- the test function
  set a : ℝ := (1 + s) / 2 with hadef
  have ha1 : 1 < a := by rw [hadef]; linarith
  set ψ : E d → ℝ := fun y ↦ (a - 2 * c) * ⟪y, n⟫ + (c ^ 2 - a * c) + 1 * ⟪y, n⟫ ^ 2
    with hψdef
  have hψτ : ∀ y, ψ y = a * (⟪y, n⟫ - c) + (⟪y, n⟫ - c) ^ 2 := fun y ↦ by
    simp only [hψdef]; ring
  have hi : ContDiff ℝ ∞ (fun y : E d ↦ ⟪y, n⟫) := contDiff_id.inner ℝ contDiff_const
  have hψs : ContDiff ℝ ∞ ψ :=
    ((contDiff_const.mul hi).add contDiff_const).add (contDiff_const.mul (hi.pow 2))
  have hΔ : Δ ψ p = 2 := by
    have hW : ContDiff ℝ 2 (fun y : E d ↦ ⟪y, n⟫ ^ 2) :=
      (contDiff_id.inner ℝ contDiff_const).pow 2
    have := laplacian_mul_inner_add_mul hW n (a - 2 * c) (c ^ 2 - a * c) 1 p
    rw [laplacian_inner_sq, hn] at this
    simpa [hψdef] using this
  have hgradψ : a ≤ ‖∇ ψ p‖ := by
    have hray := hasDerivAt_ray (hψs.differentiable (by simp) p) n
    have hfun : (fun t : ℝ ↦ ψ (p + t • n)) = fun t ↦ a * t + t ^ 2 := by
      funext t
      rw [hψτ, hτ, add_sub_cancel_left, inner_smul_left, real_inner_self_eq_norm_sq, hn]
      simp
    rw [hfun] at hray
    have hlin : HasDerivAt (fun t : ℝ ↦ a * t + t ^ 2) (a * 1 + 2 * (0 : ℝ) ^ 1 * 1) 0 :=
      ((hasDerivAt_id 0).const_mul a).add ((hasDerivAt_id 0).pow 2)
    have hval : ⟪∇ ψ p, n⟫ = a := by
      have := hray.unique hlin; simpa using this
    calc a = ⟪∇ ψ p, n⟫ := hval.symm
      _ ≤ ‖∇ ψ p‖ * ‖n‖ := real_inner_le_norm _ _
      _ = ‖∇ ψ p‖ := by rw [hn, mul_one]
  -- `ψ` touches `v` from below at `p`
  have htouch : TouchesBelow ψ v univ p := by
    refine ⟨mem_univ p, by rw [hψτ, hpn, hvp]; ring, ?_⟩
    rw [nhdsWithin_univ]
    filter_upwards [ball_mem_nhds p (show 0 < (s - 1) / 2 by linarith)] with y hy
    have hτb : |⟪y, n⟫ - c| < (s - 1) / 2 := by
      rw [hτ]
      calc |⟪y - p, n⟫| ≤ ‖y - p‖ * ‖n‖ := abs_real_inner_le_norm _ _
        _ = dist y p := by rw [hn, mul_one, dist_eq_norm]
        _ < (s - 1) / 2 := hy
    rw [hψτ]
    set τ := ⟪y, n⟫ - c with hτdef
    rcases lt_or_ge 0 τ with hpos | hneg
    · rw [hvH y (by linarith)]
      have : τ < (s - 1) / 2 := (abs_lt.1 hτb).2
      nlinarith
    · have : -((s - 1) / 2) < τ := (abs_lt.1 hτb).1
      nlinarith [hnn y]
  rcases hvisc.1.2.2 ψ hψs p (mem_univ p) htouch with h | ⟨-, h⟩
  · rw [hΔ] at h; norm_num at h
  · linarith

/-! ### Compactness at positive points -/

/-- **Compactness of rescaled minimizers at positive points.** Let `f k ≥ 0` be continuous local
minimizers (`Q ≡ 1`) in open sets `V k ⊇ B̄_{R_k}(0)`, `R_k → ∞`, uniformly `C`-Lipschitz on
`B_{R_k}(0)`, with `|f k 0| ≤ M` and `f k > 0` on `B_1(0)`. Then along a subsequence `f k → v`
locally uniformly, `v ≥ 0` is a continuous global minimizer with `v 0 > 0`, and `∇f_k(y) → ∇v(y)`
at every `y` with `v y > 0`. -/
theorem exists_limit_of_pos_ball (hd : 2 ≤ d) {f : ℕ → E d → ℝ} {V : ℕ → Set (E d)}
    {R : ℕ → ℝ} {C : ℝ≥0} {M : ℝ} (hR : Tendsto R atTop atTop) (hR0 : ∀ k, 0 < R k)
    (hV : ∀ k, IsOpen (V k)) (hBV : ∀ k, closedBall 0 (R k) ⊆ V k)
    (hc : ∀ k, ContinuousOn (f k) (V k)) (hnn : ∀ k, ∀ y ∈ V k, 0 ≤ f k y)
    (hmin : ∀ k, IsLocalEnergyMinimizer (V k) (fun _ ↦ 1) (f k))
    (hLip : ∀ k, LipschitzOnWith C (f k) (ball 0 (R k))) (hM : ∀ k, |f k 0| ≤ M)
    (hpos : ∀ k, ∀ y ∈ ball (0 : E d) 1, 0 < f k y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : E d → ℝ, Continuous v ∧ (∀ y, 0 ≤ v y) ∧
      IsLocalEnergyMinimizer univ (fun _ ↦ 1) v ∧ 0 < v 0 ∧
      (∀ y, Tendsto (fun k ↦ f (φ k) y) atTop (𝓝 (v y))) ∧
      ∀ y, 0 < v y → Tendsto (fun k ↦ ∇ (f (φ k)) y) atTop (𝓝 (∇ v y)) := by
  obtain ⟨φ, hφ, v, hvL, hconv⟩ := exists_blowup_subseq hR hR0 hLip hM
  have hRφ : Tendsto (fun k ↦ R (φ k)) atTop atTop := hR.comp hφ.tendsto_atTop
  have hsub : ∀ (y : E d) (r : ℝ), ∀ᶠ k in atTop, closedBall y r ⊆ ball 0 (R (φ k)) := by
    intro y r
    filter_upwards [hRφ.eventually_gt_atTop (‖y‖ + r)] with k hk z hz
    rw [mem_ball, dist_zero_right]
    rw [mem_closedBall, dist_eq_norm] at hz
    linarith [norm_le_norm_add_norm_sub' z y]
  have hsubV : ∀ (y : E d) (r : ℝ), ∀ᶠ k in atTop, closedBall y r ⊆ V (φ k) := fun y r ↦ by
    filter_upwards [hsub y r] with k hk
    exact hk.trans (ball_subset_closedBall.trans (hBV _))
  have hconvU : TendstoLocallyUniformlyOn (fun k ↦ f (φ k)) v atTop univ :=
    tendstoLocallyUniformlyOn_univ.2 hconv
  have hpt : ∀ y, Tendsto (fun k ↦ f (φ k) y) atTop (𝓝 (v y)) := fun y ↦
    hconvU.tendsto_at (mem_univ y)
  have hminv : IsLocalEnergyMinimizer univ (fun _ ↦ 1) v :=
    isLocalEnergyMinimizer_of_tendstoLocallyUniformlyOn isOpen_univ (fun k ↦ hV (φ k))
      (fun k ↦ hmin (φ k)) (fun y r _ ↦ hsubV y r)
      (fun y r _ ↦ ⟨C, by filter_upwards [hsub y r] with k hk; exact (hLip (φ k)).mono hk⟩)
      hconvU
  have hvnn : ∀ y, 0 ≤ v y := fun y ↦ by
    refine ge_of_tendsto (hpt y) ?_
    filter_upwards [hsubV y 0] with k hk
    exact hnn _ _ (hk (mem_closedBall_self le_rfl))
  -- `v 0 > 0` by interior non-degeneracy
  obtain ⟨c, hc0, hlow⟩ := exists_mul_le_of_ball_subset_posSet hd
  have hv0 : 0 < v 0 := by
    refine lt_of_lt_of_le hc0 (ge_of_tendsto (hpt 0) ?_)
    filter_upwards [hsubV 0 1] with k hk
    have := hlow (V (φ k)) (f (φ k)) 0 1 (hV _) (hc _) (hnn _) (hmin _) one_pos
      (fun y hy ↦ ⟨hk (ball_subset_closedBall hy), hpos _ y hy⟩) hk
    linarith
  refine ⟨φ, hφ, v, hvL.continuous, hvnn, hminv, hv0, hpt, fun y hy ↦ ?_⟩
  -- gradients converge in the positive phase
  obtain ⟨ρ, hρ, hρv⟩ := Metric.continuous_iff.1 hvL.continuous y (v y / 2) (half_pos hy)
  have hunif := (tendstoLocallyUniformly_iff_forall_isCompact.1 hconv) _
    (isCompact_closedBall y ρ)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 hunif (v y / 2)
    (half_pos hy)).and (hsubV y ρ))
  have hharm : ∀ k, HarmonicOnNhd (f (φ (k + k₀))) (ball y ρ) := by
    intro k
    obtain ⟨hk1, hk2⟩ := hk₀ (k + k₀) (Nat.le_add_left _ _)
    have hvisc : IsViscSolution (V (φ (k + k₀))) (fun _ ↦ 1) (f (φ (k + k₀))) :=
      IsLocalEnergyMinimizer.isViscSolution (hV _) continuousOn_const (fun _ _ ↦ zero_le_one)
        (hc _) (hnn _) (hmin _)
    refine (IsViscSolution.harmonicOnNhd_posSet (hV _) hvisc).mono fun z hz ↦
      ⟨hk2 (ball_subset_closedBall hz), ?_⟩
    have h1 := hk1 z (ball_subset_closedBall hz)
    have h2 := hρv z (mem_ball.1 hz)
    rw [Real.dist_eq] at h1 h2
    linarith [(abs_lt.1 h1).2, (abs_lt.1 h2).1]
  have hshift : TendstoLocallyUniformlyOn (fun k ↦ f (φ (k + k₀))) v atTop (ball y ρ) :=
    (show TendstoLocallyUniformly (fun k ↦ f (φ (k + k₀))) v atTop from fun u hu x ↦ by
      obtain ⟨t, ht, h⟩ := hconv u hu x
      exact ⟨t, ht, (tendsto_add_atTop_nat k₀).eventually h⟩).tendstoLocallyUniformlyOn
  have hder := ((harmonicOnNhd_of_tendstoLocallyUniformlyOn' isOpen_ball hharm
    hshift).2).tendsto_at (mem_ball_self hρ)
  have hgr : Tendsto (fun k ↦ ∇ (f (φ (k + k₀))) y) atTop (𝓝 (∇ v y)) :=
    ((toDual ℝ (E d)).symm.continuous.tendsto _).comp hder
  exact (tendsto_add_atTop_iff_nat k₀).1 hgr

/-! ### Rescaling at a positive point -/

/-- **Rescaling data at a positive point.** Let `u ≥ 0` be a continuous local minimizer in `U`,
`C`-Lipschitz on `B_ρ(x)`, `B̄_ρ(x) ⊆ U`, `x ∈ {u > 0}`, `δ = dist(x, {u > 0}ᶜ) < ρ`. Then
`f = blowup u x δ` is a local minimizer in `(x + δ ·)⁻¹ U ⊇ B̄_{ρ/δ}(0)`, `C`-Lipschitz on
`B_{ρ/δ}(0)`, positive on `B_1(0)`, `|f 0| ≤ C`, and `∇f(y) = ∇u(x + δ y)`. -/
theorem blowup_data_of_mem_posSet {U : Set (E d)} {u : E d → ℝ} {x : E d} {ρ : ℝ} {C : ℝ≥0}
    (hU : IsOpen U) (hc : ContinuousOn u U) (hnn : ∀ y ∈ U, 0 ≤ u y)
    (hmin : IsLocalEnergyMinimizer U (fun _ ↦ 1) u) (hx : x ∈ posSet u U)
    (hne : (posSet u U)ᶜ.Nonempty) (hδρ : infDist x (posSet u U)ᶜ < ρ)
    (hBU : closedBall x ρ ⊆ U) (hLip : LipschitzOnWith C u (ball x ρ)) :
    0 < infDist x (posSet u U)ᶜ ∧
    IsLocalEnergyMinimizer ((fun y ↦ x + infDist x (posSet u U)ᶜ • y) ⁻¹' U) (fun _ ↦ 1)
      (blowup u x (infDist x (posSet u U)ᶜ)) ∧
    closedBall 0 (ρ / infDist x (posSet u U)ᶜ) ⊆
      (fun y ↦ x + infDist x (posSet u U)ᶜ • y) ⁻¹' U ∧
    LipschitzOnWith C (blowup u x (infDist x (posSet u U)ᶜ))
      (ball 0 (ρ / infDist x (posSet u U)ᶜ)) ∧
    (∀ y ∈ ball (0 : E d) 1, 0 < blowup u x (infDist x (posSet u U)ᶜ) y) ∧
    |blowup u x (infDist x (posSet u U)ᶜ) 0| ≤ C := by
  set D := posSet u U
  set δ := infDist x Dᶜ with hδdef
  have hDo : IsOpen D := isOpen_posSet hU hc
  have hcl : IsClosed Dᶜ := hDo.isClosed_compl
  have hδ0 : 0 < δ := (hcl.notMem_iff_infDist_pos hne).1 fun h ↦ h hx
  have hmap : ∀ y : E d, ‖y‖ < ρ / δ → x + δ • y ∈ ball x ρ := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
    rwa [lt_div_iff₀ hδ0, mul_comm] at hy
  refine ⟨hδ0, blowup_isLocalEnergyMinimizer hU hmin x hδ0, fun y hy ↦ hBU ?_, ?_, ?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right, le_div_iff₀ hδ0] at hy
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hδ0.le]
    linarith
  · refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    rw [mem_ball, dist_zero_right] at ha hb
    have h := hLip.dist_le_mul _ (hmap a ha) _ (hmap b hb)
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hδ0.le] at h
    simp only [blowup, Real.dist_eq]
    rw [← sub_div, abs_div, abs_of_pos hδ0, div_le_iff₀ hδ0, ← Real.dist_eq]
    calc dist (u (x + δ • a)) (u (x + δ • b)) ≤ C * (δ * dist a b) := h
      _ = C * dist a b * δ := by ring
  · intro y hy
    have hmem : x + δ • y ∈ D := ball_infDist_compl_subset (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
      rw [mem_ball, dist_zero_right] at hy
      calc δ * ‖y‖ < δ * 1 := mul_lt_mul_of_pos_left hy hδ0
        _ = δ := mul_one δ)
    exact div_pos hmem.2 hδ0
  · obtain ⟨z, hzD, hzd⟩ := hcl.exists_infDist_eq_dist hne x
    have hzb : z ∈ ball x ρ := by rw [mem_ball, dist_comm, ← hzd]; exact hδρ
    have hzU : z ∈ U := hBU (ball_subset_closedBall hzb)
    have hz0 : u z = 0 := le_antisymm (not_lt.1 fun h ↦ hzD ⟨hzU, h⟩) (hnn z hzU)
    have h := hLip.dist_le_mul x (mem_ball_self ((infDist_nonneg).trans_lt hδρ)) z hzb
    rw [hz0, Real.dist_eq, sub_zero, ← hzd] at h
    simp only [blowup, smul_zero, add_zero]
    rw [abs_div, abs_of_pos hδ0, div_le_iff₀ hδ0]
    exact h

/-! ### The gradient bound -/

/-- **Global minimizers satisfy `|∇u| ≤ 1`.** For `2 ≤ d`, if `u ≥ 0` is a continuous global
minimizer of `J` (`Q ≡ 1`), then `|∇u| ≤ 1` in `{u > 0}`.

Proof: if `u` has no zero it is a positive harmonic function on `ℝᵈ`, hence constant. Otherwise
`u` is Lipschitz; if `s = sup_{u > 0} |∇u| > 1`, rescalings at points `x_k` with
`|∇u(x_k)| → s`, by `dist(x_k, {u = 0})`, converge to a global minimizer `v` with
`|∇v| ≤ s` in `{v > 0}` and `|∇v(0)| = s`, contradicting `norm_gradient_lt_of_le_of_one_lt`. -/
theorem IsLocalEnergyMinimizer.norm_gradient_le_one (hd : 2 ≤ d) {u : E d → ℝ}
    (hc : Continuous u) (hnn : ∀ y, 0 ≤ u y) (hmin : IsLocalEnergyMinimizer univ (fun _ ↦ 1) u) :
    ∀ x, 0 < u x → ‖∇ u x‖ ≤ 1 := by
  have hvisc : IsViscSolution univ (fun _ ↦ 1) u :=
    IsLocalEnergyMinimizer.isViscSolution isOpen_univ continuousOn_const
      (fun _ _ ↦ zero_le_one) hc.continuousOn (fun y _ ↦ hnn y) hmin
  have hH : HarmonicOnNhd u (posSet u univ) :=
    IsViscSolution.harmonicOnNhd_posSet isOpen_univ hvisc
  by_cases hzero : ∃ z, u z = 0
  swap
  · -- no zero: `u` is a positive harmonic function on `ℝᵈ`, hence constant
    push Not at hzero
    have hpos : ∀ y, 0 < u y := fun y ↦ lt_of_le_of_ne (hnn y) (hzero y).symm
    have hHu : HarmonicOnNhd u univ := fun y _ ↦ hH y ⟨mem_univ y, hpos y⟩
    have hbd : ∀ y, |u y| ≤ ((3 : ℝ) ^ d) ^ 8 * u 0 := fun y ↦ by
      rw [abs_of_nonneg (hnn y)]
      exact harnack_ball_explicit u 0 (‖y‖ + 1) (by positivity) (hHu.mono (subset_univ _))
        (fun z _ ↦ hnn z) y (by rw [mem_ball, dist_zero_right]; linarith) 0
        (mem_ball_self (by positivity))
    have hconst : u = fun _ ↦ u 0 := funext fun y ↦ HarmonicOnNhd.eq_const_of_bounded hHu hbd y 0
    intro x _
    rw [hconst, show (fun _ : E d ↦ u 0) = Function.const (E d) (u 0) from rfl, gradient_const]
    simp
  obtain ⟨C, hC⟩ := IsLocalEnergyMinimizer.lipschitzWith_of_exists_zero (d := d) (by omega)
  have hLip := hC u hc hnn hmin hzero
  have hne : (posSet u univ)ᶜ.Nonempty := by
    obtain ⟨z, hz⟩ := hzero
    exact ⟨z, fun h ↦ by have := h.2; rw [hz] at this; exact lt_irrefl _ this⟩
  have hgradC : ∀ y, ‖∇ u y‖ ≤ C := fun y ↦
    norm_gradient_le_of_lipschitzOnWith isOpen_univ (hLip.lipschitzOnWith (s := univ))
      (mem_univ y)
  by_contra hcon
  push Not at hcon
  obtain ⟨x₁, hx₁, hgx₁⟩ := hcon
  set S : Set ℝ := (fun y ↦ ‖∇ u y‖) '' {y | 0 < u y} with hSdef
  have hSne : S.Nonempty := ⟨_, x₁, hx₁, rfl⟩
  have hSbd : BddAbove S := ⟨C, by rintro _ ⟨y, -, rfl⟩; exact hgradC y⟩
  set s := sSup S with hsdef
  have hs1 : 1 < s := hgx₁.trans_le (le_csSup hSbd ⟨x₁, hx₁, rfl⟩)
  have hsle : ∀ y, 0 < u y → ‖∇ u y‖ ≤ s := fun y hy ↦ le_csSup hSbd ⟨y, hy, rfl⟩
  obtain ⟨σ, -, hσlim, hσS⟩ := exists_seq_tendsto_sSup hSne hSbd
  have hσS' : ∀ k, ∃ y, 0 < u y ∧ ‖∇ u y‖ = σ k := fun k ↦ by
    obtain ⟨y, hy, hyσ⟩ := hσS k
    exact ⟨y, hy, hyσ⟩
  choose x hxpos hxσ using hσS'
  have hDo : IsOpen (posSet u univ) := isOpen_posSet isOpen_univ hc.continuousOn
  -- rescale at `x k` by `δ_k = dist(x k, {u > 0}ᶜ)`
  set δ : ℕ → ℝ := fun k ↦ infDist (x k) (posSet u univ)ᶜ with hδdef
  have hxD : ∀ k, x k ∈ posSet u univ := fun k ↦ ⟨mem_univ _, hxpos k⟩
  have hδ0 : ∀ k, 0 < δ k := fun k ↦
    (hDo.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h ↦ h (hxD k)
  set f : ℕ → E d → ℝ := fun k ↦ blowup u (x k) (δ k) with hfdef
  have hdata := fun k : ℕ ↦ blowup_data_of_mem_posSet (ρ := ((k : ℝ) + 2) * δ k) isOpen_univ
    hc.continuousOn (fun y _ ↦ hnn y) hmin (hxD k) hne (by nlinarith [hδ0 k]) (subset_univ _)
    (hLip.lipschitzOnWith (s := ball (x k) (((k : ℝ) + 2) * δ k)))
  have hRk : ∀ k : ℕ, ((k : ℝ) + 2) * δ k / δ k = (k : ℝ) + 2 := fun k ↦ by
    field_simp [(hδ0 k).ne']
  have hcf : ∀ k, Continuous (f k) := fun k ↦ by
    change Continuous (fun y ↦ u (x k + δ k • y) / δ k)
    fun_prop
  obtain ⟨φ, hφ, v, hvc, hvnn, hvmin, hv0, hpt, hgr⟩ := exists_limit_of_pos_ball hd (f := f)
    (V := fun _ ↦ univ) (R := fun k ↦ ((k : ℝ) + 2) * δ k / δ k) (C := C) (M := C)
    (by simp only [hRk]; exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    (fun k ↦ by rw [hRk]; positivity) (fun _ ↦ isOpen_univ) (fun _ ↦ subset_univ _)
    (fun k ↦ (hcf k).continuousOn) (fun k y _ ↦ div_nonneg (hnn _) (hδ0 k).le)
    (fun k ↦ by have := (hdata k).2.1; rwa [preimage_univ] at this)
    (fun k ↦ (hdata k).2.2.2.1) (fun k ↦ (hdata k).2.2.2.2.2) (fun k ↦ (hdata k).2.2.2.2.1)
  -- gradients of the rescalings
  have hgf : ∀ k y, ∇ (f k) y = ∇ u (x k + δ k • y) := fun k y ↦
    gradient_blowup u (x k) (hδ0 k).ne' y
  have hv0s : ‖∇ v 0‖ = s := by
    have h1 : Tendsto (fun k ↦ ‖∇ (f (φ k)) 0‖) atTop (𝓝 ‖∇ v 0‖) := (hgr 0 hv0).norm
    have h2 : Tendsto (fun k ↦ ‖∇ (f (φ k)) 0‖) atTop (𝓝 s) := by
      refine (hσlim.comp hφ.tendsto_atTop).congr fun k ↦ ?_
      simp only [Function.comp_apply]
      rw [hgf, smul_zero, add_zero, hxσ]
    exact tendsto_nhds_unique h1 h2
  have hvle : ∀ y, 0 < v y → ‖∇ v y‖ ≤ s := by
    intro y hy
    refine le_of_tendsto (hgr y hy).norm ?_
    filter_upwards [(hpt y).eventually (lt_mem_nhds hy)] with k hk
    rw [hgf]
    refine hsle _ ?_
    have : 0 < u (x (φ k) + δ (φ k) • y) / δ (φ k) := hk
    exact (div_pos_iff_of_pos_right (hδ0 _)).1 this
  have := norm_gradient_lt_of_le_of_one_lt hvc hvnn hvmin hs1 hvle 0 hv0
  linarith

end EllipticBernoulli
