/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Basic.Setting
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import EllipticBernoulli.Viscosity.Calculus
import EllipticBernoulli.Flatness.Barriers
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A convex collar profile

`collarProfile e s₀ x = expNegInvGlue (⟪x, e⟫ - s₀)` is smooth, vanishes at heights `≤ s₀`, is
positive above and at most `1`, and is subharmonic at heights `< s₀ + 1/2` (where
`t ↦ exp(-1/t)` is convex). It is the height profile `ζ` of the collar gap in the constraint of
the comparison function (De Silva–Jerison (2011), Step 2 of the proof of Theorem 1.3, where the
gap is imposed as boundary data on the top of the cylinder).

## Main results

* `deriv_deriv_expNegInvGlue_nonneg`: `(exp(-1/t))'' ≥ 0` for `t < 1/2`.
* `contDiff_collarProfile`, `collarProfile_nonneg`, `collarProfile_le_one`,
  `collarProfile_eq_zero`, `collarProfile_pos`, `laplacian_collarProfile_nonneg`.

## References

* D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
  (2011), no. 4, 538–555; arXiv:1009.4694.
-/

open Set Filter Topology InnerProductSpace
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace EllipticBernoulli

variable {d : ℕ}

/-- The collar profile `x ↦ exp(-1/(⟪x, e⟫ - s₀))` above height `s₀`, `0` below. -/
def collarProfile (e : E d) (s₀ : ℝ) (x : E d) : ℝ := expNegInvGlue (inner ℝ x e - s₀)

end EllipticBernoulli

end

public section

namespace EllipticBernoulli

variable {d : ℕ}

private theorem hasDerivAt_exp_neg_inv {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t⁻¹)) (Real.exp (-s⁻¹) * (s ^ 2)⁻¹) s := by
  have h : HasDerivAt (fun t : ℝ ↦ -t⁻¹) ((s ^ 2)⁻¹) s := by
    have h0 := (hasDerivAt_inv hs).neg
    rw [neg_neg] at h0
    exact h0
  exact h.exp

/-- `(exp(-1/t))'' = exp(-1/t) (1 - 2t)/t⁴ ≥ 0` for `0 < t ≤ 1/2`, and `expNegInvGlue'' = 0` for
`t ≤ 0`. -/
theorem deriv_deriv_expNegInvGlue_nonneg {t : ℝ} (ht : t < 1 / 2) :
    0 ≤ deriv (deriv expNegInvGlue) t := by
  have hcd : ContDiff ℝ ∞ (deriv expNegInvGlue) :=
    (contDiff_infty_iff_deriv.1 expNegInvGlue.contDiff).2
  have hcont : Continuous (deriv (deriv expNegInvGlue)) := hcd.continuous_deriv (by simp)
  -- negative arguments
  have hneg : ∀ s < 0, deriv (deriv expNegInvGlue) s = 0 := by
    intro s hs
    have h1 : deriv expNegInvGlue =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hs] with r hr
      have h2 : expNegInvGlue =ᶠ[𝓝 r] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds hr] with q hq
        exact expNegInvGlue.zero_of_nonpos (by linarith [mem_Iio.1 hq, mem_Iio.1 hr])
      rw [h2.deriv_eq, deriv_const]
    rw [h1.deriv_eq, deriv_const]
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [hneg t h]
  · refine ge_of_tendsto (hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
      (x := 𝓝[<] (0 : ℝ)) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hneg s hs]
  · -- positive arguments: explicit second derivative
    have h1 : deriv expNegInvGlue =ᶠ[𝓝 t] fun s ↦ Real.exp (-s⁻¹) * (s ^ 2)⁻¹ := by
      filter_upwards [Ioi_mem_nhds h] with r hr
      have h2 : expNegInvGlue =ᶠ[𝓝 r] fun s ↦ Real.exp (-s⁻¹) := by
        filter_upwards [Ioi_mem_nhds hr] with q hq
        simp [expNegInvGlue, not_le.2 (mem_Ioi.1 hq)]
      rw [h2.deriv_eq, (hasDerivAt_exp_neg_inv (ne_of_gt hr)).deriv]
    rw [h1.deriv_eq]
    have hd1 := hasDerivAt_exp_neg_inv h.ne'
    have hd2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-(2 * t) / (t ^ 2) ^ 2) t := by
      have := ((hasDerivAt_pow 2 t).inv (by positivity))
      convert this using 1; push_cast; ring
    have hd3 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s⁻¹) * (s ^ 2)⁻¹)
        (Real.exp (-t⁻¹) * (t ^ 2)⁻¹ * (t ^ 2)⁻¹ + Real.exp (-t⁻¹) * (-(2 * t) / (t ^ 2) ^ 2)) t :=
      hd1.mul hd2
    rw [hd3.deriv]
    have hE : 0 < Real.exp (-t⁻¹) := Real.exp_pos _
    have : Real.exp (-t⁻¹) * (t ^ 2)⁻¹ * (t ^ 2)⁻¹ + Real.exp (-t⁻¹) * (-(2 * t) / (t ^ 2) ^ 2) =
        Real.exp (-t⁻¹) * (1 - 2 * t) / t ^ 4 := by field_simp; ring
    rw [this]
    exact div_nonneg (mul_nonneg hE.le (by linarith)) (by positivity)

theorem contDiff_collarProfile (e : E d) (s₀ : ℝ) : ContDiff ℝ ∞ (collarProfile e s₀) :=
  expNegInvGlue.contDiff.comp ((contDiff_id.inner ℝ contDiff_const).sub contDiff_const)

theorem collarProfile_nonneg (e : E d) (s₀ : ℝ) (x : E d) : 0 ≤ collarProfile e s₀ x :=
  expNegInvGlue.nonneg _

theorem collarProfile_le_one (e : E d) (s₀ : ℝ) (x : E d) : collarProfile e s₀ x ≤ 1 := by
  unfold collarProfile expNegInvGlue
  split_ifs with h
  · exact zero_le_one
  · rw [Real.exp_le_one_iff, neg_nonpos]; exact inv_nonneg.2 (by linarith [not_le.1 h])

theorem collarProfile_eq_zero {e : E d} {s₀ : ℝ} {x : E d} (hx : inner ℝ x e ≤ s₀) :
    collarProfile e s₀ x = 0 :=
  expNegInvGlue.zero_of_nonpos (by linarith)

theorem collarProfile_pos {e : E d} {s₀ : ℝ} {x : E d} (hx : s₀ < inner ℝ x e) :
    0 < collarProfile e s₀ x :=
  expNegInvGlue.pos_of_pos (by linarith)

/-- The collar profile is subharmonic below height `s₀ + 1/2`. -/
theorem laplacian_collarProfile_nonneg (e : E d) (s₀ : ℝ) {x : E d}
    (hx : inner ℝ x e < s₀ + 1 / 2) : 0 ≤ Δ (collarProfile e s₀) x := by
  set g : E d → ℝ := fun y ↦ 1 * inner ℝ y e + -s₀ with hg
  have hζ : collarProfile e s₀ = fun y ↦ expNegInvGlue (g y) := by
    funext y; simp [collarProfile, hg, sub_eq_add_neg]
  have hgc : ContDiff ℝ 2 g := (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)).add
    contDiff_const
  rw [hζ, laplacian_comp (expNegInvGlue.contDiff.contDiffAt) hgc.contDiffAt,
    laplacian_mul_inner_add, mul_zero, add_zero]
  refine mul_nonneg (deriv_deriv_expNegInvGlue_nonneg ?_) (by positivity)
  simp only [hg]; linarith

end EllipticBernoulli
