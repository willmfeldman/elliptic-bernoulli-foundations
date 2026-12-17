/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Singular
public import EllipticBernoulli.Defs.Regularity
import EllipticBernoulli.Viscosity.Affine

/-!
# Regular points under rescaling

For `z : E d` and `s > 0` write `A y = z + s • y` and `blowup u z s y = u (A y) / s`.

* `mem_freeBoundary_blowup_iff`: `y` is a free-boundary point of `blowup u z s` in `A⁻¹ U` iff
  `A y` is one of `u` in `U`.
* `IsRegularFreeBoundaryPoint.of_blowup`: if `y` is a regular free-boundary point of
  `blowup u z s` in `A⁻¹ U`, then `A y` is a regular free-boundary point of `u` in `U` (with the
  chart `G x = s F (s⁻¹ (x - z))`).
* `laplacian_comp_smul_of_ne_zero`: `Δ (f ∘ (c • ·)) = c² (Δ f) ∘ (c • ·)` for `c ≠ 0`, with no
  smoothness assumption (composition with a linear equivalence).
-/

open Set Filter Topology Metric InnerProductSpace
open scoped ContDiff Gradient Laplacian

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- **Laplacian under dilations**, for any function: `Δ (f ∘ (c • ·)) x = c² Δ f (c • x)` for
`c ≠ 0`. -/
theorem laplacian_comp_smul_of_ne_zero (f : E d → ℝ) {c : ℝ} (hc : c ≠ 0) (x : E d) :
    Δ (fun w ↦ f (c • w)) x = c ^ 2 * Δ f (c • x) := by
  set g : E d ≃L[ℝ] E d := (LinearEquiv.smulOfNeZero ℝ (E d) c hc).toContinuousLinearEquiv
  have hg : ∀ w, g w = c • w := fun w ↦ rfl
  have hcomp : (fun w ↦ f (c • w)) = f ∘ g := by ext w; simp [hg]
  have key : ∀ v : E d, iteratedFDeriv ℝ 2 (f ∘ g) x ![v, v] =
      c ^ 2 * iteratedFDeriv ℝ 2 f (c • x) ![v, v] := by
    intro v
    have h := g.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (g x)) 2
    rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
    rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply, hg]
    simp only [ContinuousLinearEquiv.coe_coe, hg]
    rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [hcomp, congrFun (laplacian_eq_iteratedFDeriv_stdOrthonormalBasis _) x,
    congrFun (laplacian_eq_iteratedFDeriv_stdOrthonormalBasis f) (c • x), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ key _

/-- Free boundaries of blow-ups. -/
theorem mem_freeBoundary_blowup_iff {U : Set (E d)} {u : E d → ℝ} (z : E d) {s : ℝ} (hs : 0 < s)
    (y : E d) :
    y ∈ freeBoundary (blowup u z s) ((fun w ↦ z + s • w) ⁻¹' U) ↔
      z + s • y ∈ freeBoundary u U := by
  have h := freeBoundary_rescale (U := U) (u := u) z hs one_pos
  simp only [mul_one] at h
  have h' : blowup u z s = fun y ↦ u (z + s • y) / s := rfl
  rw [h', h, mem_preimage]

/-- **Regularity of a blow-up transfers back**: if `y` is a regular free-boundary point of
`blowup u z s` in `(z + s ·)⁻¹ U`, then `z + s • y` is a regular free-boundary point of `u` in
`U`. -/
theorem IsRegularFreeBoundaryPoint.of_blowup {U : Set (E d)} {u : E d → ℝ} {z : E d} {s : ℝ}
    (hs : 0 < s) {y : E d}
    (h : IsRegularFreeBoundaryPoint ((fun w ↦ z + s • w) ⁻¹' U) (blowup u z s) y) :
    IsRegularFreeBoundaryPoint U u (z + s • y) := by
  obtain ⟨V, hV, hyV, hVU, F, hF, hFy, hu, hgrad, hlap⟩ := h
  have hs0 : s ≠ 0 := hs.ne'
  set A : E d → E d := fun x ↦ s⁻¹ • (-z + x) with hAdef
  have hAc : Continuous A := by fun_prop
  have hAz : ∀ w, A (z + s • w) = w := fun w ↦ by
    simp [hAdef, smul_smul, inv_mul_cancel₀ hs0]
  have hzA : ∀ x, z + s • A x = x := fun x ↦ by
    simp [hAdef, smul_smul, mul_inv_cancel₀ hs0]
  set G : E d → ℝ := fun x ↦ s * F (A x) with hGdef
  have hV' : IsOpen (A ⁻¹' V) := hV.preimage hAc
  have hGs : ContDiffOn ℝ ∞ G (A ⁻¹' V) :=
    contDiffOn_const.mul (hF.comp (by fun_prop : ContDiff ℝ ∞ A).contDiffOn fun x hx ↦ hx)
  -- derivatives of `G`
  have hFA : ∀ x ∈ A ⁻¹' V, ContDiffAt ℝ ∞ (fun x ↦ F (A x)) x := fun x hx ↦
    ((hF.comp (by fun_prop : ContDiff ℝ ∞ A).contDiffOn fun x hx ↦ hx).contDiffAt
      (hV'.mem_nhds hx))
  have hgradG : ∀ x ∈ A ⁻¹' V, ∇ G x = ∇ F (A x) := by
    intro x hx
    have hdiff : DifferentiableAt ℝ (fun x ↦ F (A x)) x :=
      (hFA x hx).differentiableAt (by simp)
    rw [hGdef, gradient_const_mul hdiff s]
    have h1 : (fun x ↦ F (A x)) = fun x ↦ F (s⁻¹ • (-z + x)) := rfl
    rw [h1, gradient_comp_add_left (fun w ↦ F (s⁻¹ • w)) (-z) x, gradient_comp_smul, smul_smul,
      mul_inv_cancel₀ hs0, one_smul]
  have hlapG : ∀ x ∈ A ⁻¹' V, Δ G x = s⁻¹ * Δ F (A x) := by
    intro x hx
    have hG' : G = s • fun x ↦ F (A x) := by ext x; simp [hGdef]
    rw [hG', laplacian_smul s ((hFA x hx).of_le (by simp)), smul_eq_mul]
    have h1 : (fun x ↦ F (A x)) = fun x ↦ F (s⁻¹ • (-z + x)) := rfl
    rw [h1, laplacian_comp_add_left (fun w ↦ F (s⁻¹ • w)) (-z) x,
      laplacian_comp_smul_of_ne_zero F (inv_ne_zero hs0)]
    have hss : s * s⁻¹ ^ 2 = s⁻¹ := by field_simp
    rw [← mul_assoc, hss]
  refine ⟨A ⁻¹' V, hV', by simpa [mem_preimage, hAz] using hyV, ?_, G, hGs, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have := hVU hx
    rwa [mem_preimage, hzA] at this
  · simp [hGdef, hAz, hFy]
  · intro x hx
    have := hu (A x) hx
    simp only [blowup, hzA] at this
    simp only [hGdef]
    rw [show (0 : ℝ) = s * 0 by ring, ← mul_max_of_nonneg _ _ hs.le, ← this,
      mul_div_cancel₀ _ hs0]
  · intro x hx hGx
    rw [hgradG x hx]
    exact hgrad (A x) hx (by
      simpa [hGdef, hs0] using hGx)
  · intro x hx hGx
    rw [hlapG x hx, hlap (A x) hx (by simpa [hGdef, hs] using hGx), mul_zero]

end EllipticBernoulli
