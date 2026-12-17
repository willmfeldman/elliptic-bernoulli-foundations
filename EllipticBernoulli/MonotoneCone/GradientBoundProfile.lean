/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.MonotoneCone.GradientBoundBasic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.Gradient.Basic
import EllipticBernoulli.Viscosity.Calculus
import EllipticBernoulli.Flatness.Barriers
import EllipticBernoulli.Flatness.TestCalculus
import EllipticBernoulli.Harmonic.MaxPrinciple
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The deformation profile `g`

`liftProfile e a κ x = F(κ (37/100 + a ⟪x, e⟫ - |x|² + ⟪x, e⟫²))`, `F(t) = exp(-1/t)` for `t > 0`
(`expNegInvGlue`). With `a = 1/(10 L)` and `0 < κ ≤ a²/(4d)`, in `{|⟪x, e⟫| ≤ L}`:
`g` vanishes for `|x'|² ≥ 49/100`, is bounded below on `|x'| ≤ 1/2`, is strictly subharmonic
where it is positive, and has bounded gradient. It plays the role of the function
`e^{A x_n} φ(|x'|)` of De Silva–Jerison (2011), Step 2 of the proof of Theorem 1.3; here the
profile is a single function of a quadratic polynomial, which makes the Laplacian a one-line
chain rule (`Δ(F ∘ ℓ) = F''(ℓ)|∇ℓ|² + F'(ℓ) Δℓ`).

## References

* D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
  (2011), no. 4, 538–555; arXiv:1009.4694.
-/

open Set Filter Topology InnerProductSpace
open scoped ContDiff Laplacian Gradient

@[expose] public noncomputable section

namespace EllipticBernoulli

variable {d : ℕ}

/-- The argument `κ (37/100 + a ⟪x, e⟫ - |x|² + ⟪x, e⟫²)` of the deformation profile. -/
def liftArg (e : E d) (a κ : ℝ) (x : E d) : ℝ :=
  κ * (37 / 100 + a * inner ℝ x e - ‖x‖ ^ 2 + inner ℝ x e ^ 2)

/-- The deformation profile `expNegInvGlue ∘ liftArg`. -/
def liftProfile (e : E d) (a κ : ℝ) (x : E d) : ℝ := expNegInvGlue (liftArg e a κ x)

end EllipticBernoulli

end

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-! ### One-variable facts about `exp(-1/t)` -/

private theorem hasDerivAt_exp_neg_inv' {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t⁻¹)) (Real.exp (-s⁻¹) * (s ^ 2)⁻¹) s := by
  have h : HasDerivAt (fun t : ℝ ↦ -t⁻¹) ((s ^ 2)⁻¹) s := by
    have h0 := (hasDerivAt_inv hs).neg
    rw [neg_neg] at h0
    exact h0
  exact h.exp

theorem expNegInvGlue_eventuallyEq_of_pos {t : ℝ} (ht : 0 < t) :
    expNegInvGlue =ᶠ[𝓝 t] fun s ↦ Real.exp (-s⁻¹) := by
  filter_upwards [Ioi_mem_nhds ht] with q hq
  simp [expNegInvGlue, not_le.2 (mem_Ioi.1 hq)]

theorem deriv_expNegInvGlue_of_pos {t : ℝ} (ht : 0 < t) :
    deriv expNegInvGlue t = Real.exp (-t⁻¹) * (t ^ 2)⁻¹ := by
  rw [(expNegInvGlue_eventuallyEq_of_pos ht).deriv_eq, (hasDerivAt_exp_neg_inv' ht.ne').deriv]

theorem deriv_deriv_expNegInvGlue_of_pos {t : ℝ} (ht : 0 < t) :
    deriv (deriv expNegInvGlue) t = Real.exp (-t⁻¹) * (1 - 2 * t) / t ^ 4 := by
  have h1 : deriv expNegInvGlue =ᶠ[𝓝 t] fun s ↦ Real.exp (-s⁻¹) * (s ^ 2)⁻¹ := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact deriv_expNegInvGlue_of_pos hr
  rw [h1.deriv_eq]
  have hd1 := hasDerivAt_exp_neg_inv' ht.ne'
  have hd2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-(2 * t) / (t ^ 2) ^ 2) t := by
    have := ((hasDerivAt_pow 2 t).inv (by positivity))
    convert this using 1; push_cast; ring
  have hd3 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s⁻¹) * (s ^ 2)⁻¹)
      (Real.exp (-t⁻¹) * (t ^ 2)⁻¹ * (t ^ 2)⁻¹ + Real.exp (-t⁻¹) * (-(2 * t) / (t ^ 2) ^ 2)) t :=
    hd1.mul hd2
  rw [hd3.deriv]; field_simp; ring

/-- `0 ≤ F' ≤ 2`. -/
theorem deriv_expNegInvGlue_mem (t : ℝ) : 0 ≤ deriv expNegInvGlue t ∧
    deriv expNegInvGlue t ≤ 2 := by
  have hcont : Continuous (deriv expNegInvGlue) :=
    expNegInvGlue.contDiff.continuous_deriv (n := 1) (by simp)
  have hneg : ∀ s < 0, deriv expNegInvGlue s = 0 := by
    intro s hs
    have h2 : expNegInvGlue =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hs] with q hq
      exact expNegInvGlue.zero_of_nonpos (le_of_lt hq)
    rw [h2.deriv_eq, deriv_const]
  have hpos : ∀ s > 0, 0 ≤ deriv expNegInvGlue s ∧ deriv expNegInvGlue s ≤ 2 := by
    intro s hs
    rw [deriv_expNegInvGlue_of_pos hs]
    refine ⟨by positivity, ?_⟩
    -- `exp(1/s) ≥ (1/s)² / 2`
    have hq := Real.quadratic_le_exp_of_nonneg (inv_nonneg.2 hs.le)
    have hE : Real.exp (-s⁻¹) * Real.exp s⁻¹ = 1 := by rw [← Real.exp_add]; simp
    have hEp : 0 < Real.exp s⁻¹ := Real.exp_pos _
    have hs2 : (s ^ 2)⁻¹ = s⁻¹ ^ 2 := by rw [inv_pow]
    rw [hs2]
    have : s⁻¹ ^ 2 ≤ 2 * Real.exp s⁻¹ := by nlinarith [inv_nonneg.2 hs.le]
    nlinarith [Real.exp_pos (-s⁻¹)]
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [hneg t h]; norm_num
  · have h0 : deriv expNegInvGlue 0 = 0 := by
      have ht := hcont.tendsto 0
      have hlim : Tendsto (deriv expNegInvGlue) (𝓝[<] 0) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (hneg s hs).symm
      exact tendsto_nhds_unique (ht.mono_left nhdsWithin_le_nhds) hlim
    rw [h0]; norm_num
  · exact hpos t h

/-! ### The quadratic argument -/

section Arg

variable {e : E d} {a κ : ℝ}

theorem liftArg_eq (he : ‖e‖ = 1) (x : E d) :
    liftArg e a κ x = κ * (37 / 100 + a * inner ℝ x e - ‖x - inner ℝ x e • e‖ ^ 2) := by
  rw [liftArg, norm_sub_inner_smul_sq he]; ring

private theorem hasFDerivAt_inner_left (e x : E d) :
    HasFDerivAt (fun y : E d ↦ inner ℝ y e) (innerSL ℝ e) x := by
  have h : (fun y : E d ↦ inner ℝ y e) = fun y ↦ innerSL ℝ e y := by
    funext y; simp [real_inner_comm]
  rw [h]; exact (innerSL ℝ e).hasFDerivAt

theorem hasFDerivAt_liftArg (x : E d) :
    HasFDerivAt (liftArg e a κ) (κ • ((a + 2 * inner ℝ x e) • innerSL ℝ e -
      (2 : ℝ) • innerSL ℝ x)) x := by
  have h1 := hasFDerivAt_inner_left e x
  have h2 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h := ((((h1.const_mul a).const_add (37 / 100)).sub h2).add (h1.mul h1)).const_mul κ
  convert h using 1
  · funext y
    simp only [liftArg]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, mul_eq_mul_left_iff, add_right_inj]
    left; ring
  · ext v
    simp only [smul_apply, sub_apply,
      add_apply, smul_eq_mul, innerSL_apply_apply, nsmul_eq_mul]
    ring

theorem fderiv_liftArg (x : E d) :
    fderiv ℝ (liftArg e a κ) x =
      κ • ((a + 2 * inner ℝ x e) • innerSL ℝ e - (2 : ℝ) • innerSL ℝ x) :=
  (hasFDerivAt_liftArg x).fderiv

theorem fderiv_liftArg_apply_self (he : ‖e‖ = 1) (x : E d) :
    fderiv ℝ (liftArg e a κ) x e = κ * a := by
  rw [fderiv_liftArg]
  simp only [smul_apply, sub_apply, smul_eq_mul,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, he]
  ring

theorem norm_fderiv_liftArg_le (hκ : 0 ≤ κ) (ha : 0 ≤ a) (he : ‖e‖ = 1) (x : E d) :
    ‖fderiv ℝ (liftArg e a κ) x‖ ≤ κ * (a + 4 * ‖x‖) := by
  rw [fderiv_liftArg, norm_smul, Real.norm_of_nonneg hκ]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, innerSL_apply_norm, innerSL_apply_norm, he, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_two]
  have h1 : |a + 2 * inner ℝ x e| ≤ a + 2 * ‖x‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg ha, abs_mul, abs_two]
    have := abs_real_inner_le_norm x e
    rw [he, mul_one] at this; linarith
  linarith

theorem laplacian_liftArg (he : ‖e‖ = 1) (x : E d) :
    Δ (liftArg e a κ) x = -(2 * κ * ((d : ℝ) - 1)) := by
  have hfun : liftArg e a κ = (fun y : E d ↦ (κ * a) * inner ℝ y e + κ * (37 / 100)) +
      ((-κ) • fun y : E d ↦ ‖y - 0‖ ^ 2) + (κ • fun y : E d ↦ inner ℝ y e ^ 2) := by
    funext y; simp only [liftArg, Pi.add_apply, Pi.smul_apply, sub_zero, smul_eq_mul]; ring
  have hc1 : ContDiffAt ℝ 2 (fun y : E d ↦ (κ * a) * inner ℝ y e + κ * (37 / 100)) x :=
    (contDiffAt_const.mul (contDiffAt_id.inner ℝ contDiffAt_const)).add contDiffAt_const
  have hc2' : ContDiffAt ℝ 2 (fun y : E d ↦ ‖y - 0‖ ^ 2) x :=
    ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)
  have hc3' : ContDiffAt ℝ 2 (fun y : E d ↦ inner ℝ y e ^ 2) x :=
    (contDiffAt_id.inner ℝ contDiffAt_const).pow 2
  have hc2 : ContDiffAt ℝ 2 ((-κ) • fun y : E d ↦ ‖y - 0‖ ^ 2) x := hc2'.const_smul (-κ)
  have hc3 : ContDiffAt ℝ 2 (κ • fun y : E d ↦ inner ℝ y e ^ 2) x := hc3'.const_smul κ
  have hc12 : ContDiffAt ℝ 2 ((fun y : E d ↦ (κ * a) * inner ℝ y e + κ * (37 / 100)) +
      ((-κ) • fun y : E d ↦ ‖y - 0‖ ^ 2)) x := hc1.add hc2
  rw [hfun, hc12.laplacian_add hc3, hc1.laplacian_add hc2, laplacian_smul _ hc2',
    laplacian_smul _ hc3', laplacian_mul_inner_add, laplacian_norm_sub_sq, laplacian_inner_sq,
    he, finrank_euclideanSpace_fin]
  simp only [smul_eq_mul]; ring

end Arg

/-! ### The profile -/

section Profile

variable {e : E d} {L a κ : ℝ}

theorem contDiff_liftProfile (e : E d) (a κ : ℝ) : ContDiff ℝ ∞ (liftProfile e a κ) := by
  have h : ContDiff ℝ ∞ (liftArg e a κ) := by
    unfold liftArg
    exact contDiff_const.mul (((contDiff_const.add (contDiff_const.mul
      (contDiff_id.inner ℝ contDiff_const))).sub (contDiff_norm_sq ℝ)).add
      ((contDiff_id.inner ℝ contDiff_const).pow 2))
  exact expNegInvGlue.contDiff.comp h

theorem liftProfile_nonneg (x : E d) : 0 ≤ liftProfile e a κ x := expNegInvGlue.nonneg _

theorem liftProfile_le_one (x : E d) : liftProfile e a κ x ≤ 1 := by
  unfold liftProfile expNegInvGlue
  split_ifs with h
  · exact zero_le_one
  · rw [Real.exp_le_one_iff, neg_nonpos]; exact inv_nonneg.2 (by linarith [not_le.1 h])

/-- Bounds on the argument in `{|⟪x, e⟫| ≤ L}` for `a = 1/(10 L)`. -/
theorem liftArg_le (he : ‖e‖ = 1) (hL : 0 < L) (hκ : 0 ≤ κ) {x : E d}
    (hx : |inner ℝ x e| ≤ L) :
    liftArg e (1 / (10 * L)) κ x ≤ κ * (47 / 100 - ‖x - inner ℝ x e • e‖ ^ 2) := by
  rw [liftArg_eq he]
  have : 1 / (10 * L) * inner ℝ x e ≤ 1 / 10 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith [(abs_le.1 hx).2]
  exact mul_le_mul_of_nonneg_left (by linarith) hκ

theorem le_liftArg (he : ‖e‖ = 1) (hL : 0 < L) (hκ : 0 ≤ κ) {x : E d}
    (hx : |inner ℝ x e| ≤ L) :
    κ * (27 / 100 - ‖x - inner ℝ x e • e‖ ^ 2) ≤ liftArg e (1 / (10 * L)) κ x := by
  rw [liftArg_eq he]
  have : -(1 / 10) ≤ 1 / (10 * L) * inner ℝ x e := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith [(abs_le.1 hx).1]
  exact mul_le_mul_of_nonneg_left (by linarith) hκ

/-- The profile vanishes for `|x'| ≥ 7/10`. -/
theorem liftProfile_eq_zero (he : ‖e‖ = 1) (hL : 0 < L) (hκ : 0 ≤ κ) {x : E d}
    (hx : |inner ℝ x e| ≤ L) (hx' : 7 / 10 ≤ ‖x - inner ℝ x e • e‖) :
    liftProfile e (1 / (10 * L)) κ x = 0 := by
  refine expNegInvGlue.zero_of_nonpos ((liftArg_le he hL hκ hx).trans ?_)
  have : (49 / 100 : ℝ) ≤ ‖x - inner ℝ x e • e‖ ^ 2 := by nlinarith
  exact mul_nonpos_of_nonneg_of_nonpos hκ (by linarith)

/-- The profile is bounded below on `|x'| ≤ 1/2`. -/
theorem le_liftProfile (he : ‖e‖ = 1) (hL : 0 < L) (hκ : 0 ≤ κ) {x : E d}
    (hx : |inner ℝ x e| ≤ L) (hx' : ‖x - inner ℝ x e • e‖ ≤ 1 / 2) :
    expNegInvGlue (κ / 50) ≤ liftProfile e (1 / (10 * L)) κ x := by
  refine expNegInvGlue.monotone (le_trans ?_ (le_liftArg he hL hκ hx))
  rw [show κ / 50 = κ * (2 / 100) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  have : ‖x - inner ℝ x e • e‖ ^ 2 ≤ 1 / 4 := by
    have h0 := norm_nonneg (x - inner ℝ x e • e)
    nlinarith
  linarith

/-- **Strict subharmonicity where the profile is positive.** -/
theorem laplacian_liftProfile_pos (hd : 1 ≤ d) (he : ‖e‖ = 1) (hL : 0 < L) (hκ : 0 < κ)
    (hκa : κ ≤ (1 / (10 * L)) ^ 2 / (4 * d)) (hL1 : 1 ≤ L) {x : E d} (hx : |inner ℝ x e| ≤ L)
    (hpos : 0 < liftProfile e (1 / (10 * L)) κ x) :
    0 < Δ (liftProfile e (1 / (10 * L)) κ) x := by
  set a : ℝ := 1 / (10 * L) with ha
  have ha0 : 0 < a := by positivity
  set ℓ := liftArg e a κ x with hℓ
  have hℓ0 : 0 < ℓ := by
    by_contra h; exact (ne_of_gt hpos) (expNegInvGlue.zero_of_nonpos (not_lt.1 h))
  have hℓ1 : ℓ ≤ κ * (47 / 100) := (liftArg_le he hL hκ.le hx).trans
    (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (x - inner ℝ x e • e)]) hκ.le)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha1 : a ≤ 1 / 10 := by
    rw [ha, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hκ1 : κ ≤ 1 / 400 := by
    have : a ^ 2 / (4 * d) ≤ (1 / 10) ^ 2 / 4 := by
      apply div_le_div₀ (by norm_num) (pow_le_pow_left₀ ha0.le ha1 2) (by positivity)
      linarith
    linarith
  have hgc : ContDiffAt ℝ 2 (liftArg e a κ) x := by
    unfold liftArg
    exact contDiffAt_const.mul (((contDiffAt_const.add (contDiffAt_const.mul
      (contDiffAt_id.inner ℝ contDiffAt_const))).sub (contDiff_norm_sq ℝ).contDiffAt).add
      ((contDiffAt_id.inner ℝ contDiffAt_const).pow 2))
  have hfun : liftProfile e a κ = fun y ↦ expNegInvGlue (liftArg e a κ y) := rfl
  rw [hfun, laplacian_comp expNegInvGlue.contDiff.contDiffAt hgc, laplacian_liftArg he,
    deriv_deriv_expNegInvGlue_of_pos hℓ0, deriv_expNegInvGlue_of_pos hℓ0]
  -- `|∇ℓ| ≥ κ a`
  have hN : κ * a ≤ ‖∇ (liftArg e a κ) x‖ := by
    rw [gradient, LinearIsometryEquiv.norm_map]
    have := (fderiv ℝ (liftArg e a κ) x).le_opNorm e
    rw [fderiv_liftArg_apply_self he, he, mul_one] at this
    exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact this)
  set N := ‖∇ (liftArg e a κ) x‖
  have hN2 : (κ * a) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by positivity) hN 2
  set F := Real.exp (-ℓ⁻¹)
  have hF : 0 < F := Real.exp_pos _
  have hd' : ((d : ℝ) - 1) ≤ d := by linarith
  -- `F/ℓ⁴ · ((1 - 2ℓ) N² - 2κ(d-1)ℓ²) > 0`
  have hkey : 2 * κ * ((d : ℝ) - 1) * ℓ ^ 2 < (1 - 2 * ℓ) * N ^ 2 := by
    have h1 : (1 / 2) * (κ * a) ^ 2 ≤ (1 - 2 * ℓ) * N ^ 2 := by
      have : (1 / 2 : ℝ) ≤ 1 - 2 * ℓ := by nlinarith
      nlinarith [sq_nonneg (κ * a)]
    have h2 : ℓ ^ 2 ≤ κ ^ 2 / 4 := by nlinarith
    have h3 : 2 * κ * ((d : ℝ) - 1) * ℓ ^ 2 ≤ 2 * κ * d * (κ ^ 2 / 4) := by
      have : 0 ≤ 2 * κ * ((d : ℝ) - 1) := by nlinarith
      calc 2 * κ * ((d : ℝ) - 1) * ℓ ^ 2 ≤ 2 * κ * ((d : ℝ) - 1) * (κ ^ 2 / 4) :=
            mul_le_mul_of_nonneg_left h2 this
        _ ≤ 2 * κ * d * (κ ^ 2 / 4) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
    have h4 : 2 * κ * d * (κ ^ 2 / 4) < (1 / 2) * (κ * a) ^ 2 := by
      have hκd : κ * (4 * d) ≤ a ^ 2 := by rwa [le_div_iff₀ (by positivity)] at hκa
      have : κ * d < a ^ 2 := by nlinarith
      nlinarith [mul_pos hκ hκ]
    linarith
  have hexp : F * (1 - 2 * ℓ) / ℓ ^ 4 * N ^ 2 + F * (ℓ ^ 2)⁻¹ * -(2 * κ * ((d : ℝ) - 1)) =
      F / ℓ ^ 4 * ((1 - 2 * ℓ) * N ^ 2 - 2 * κ * ((d : ℝ) - 1) * ℓ ^ 2) := by
    field_simp; ring
  rw [hexp]
  exact mul_pos (by positivity) (by linarith)

/-- **Gradient bound for the profile.** -/
theorem norm_fderiv_liftProfile_le (hκ : 0 ≤ κ) (ha : 0 ≤ a) (he : ‖e‖ = 1) (x : E d) :
    ‖fderiv ℝ (liftProfile e a κ) x‖ ≤ 2 * (κ * (a + 4 * ‖x‖)) := by
  have hd : HasFDerivAt (liftProfile e a κ)
      (deriv expNegInvGlue (liftArg e a κ x) • fderiv ℝ (liftArg e a κ) x) x :=
    ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
      (hasFDerivAt_liftArg x |>.congr_fderiv (fderiv_liftArg x).symm)
  rw [hd.fderiv, norm_smul, Real.norm_of_nonneg (deriv_expNegInvGlue_mem _).1]
  exact mul_le_mul (deriv_expNegInvGlue_mem _).2 (norm_fderiv_liftArg_le hκ ha he x)
    (norm_nonneg _) zero_le_two

end Profile

end EllipticBernoulli
