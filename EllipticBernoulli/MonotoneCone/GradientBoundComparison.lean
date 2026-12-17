/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.MonotoneCone.GradientBoundSeparation
public import EllipticBernoulli.MonotoneCone.GradientBoundCollar
import EllipticBernoulli.MonotoneCone.ComparisonObstacle
import EllipticBernoulli.QuantChart.Scaling
import EllipticBernoulli.QuantChart.Restrict

/-!
# The comparison function `w`

In the normalized setting (`u` a monotone local minimizer in `C_L = cylinder e 1 L` with a
supergraph positive phase, `|φ| ≤ L - 1`), let `v = u(· - ε e)`. With the collar profile
`ζ = collarProfile e (L - 3/4)` and `a = c₁ ε`, there is `w`, continuous on
`B = cylinder e (9/10) (L - 1/2)` and harmonic in `B ∩ {u > 0}`, with
`v + a ζ ≤ w ≤ u - a ζ` on `U = cylinder e (19/20) (L - 1/4)` and `w = v + a ζ` on `U \ B`
(De Silva–Jerison (2011), Step 2 of the proof of Theorem 1.3; there `w` solves a Dirichlet
problem in `B ∩ {u > 0}` with a gap of order `ε` on the top, here it is a constrained Dirichlet
minimizer with the gap built into the constraint).

## Main results

* `exists_comparison_function`.

## References

* D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
  (2011), no. 4, 538–555; arXiv:1009.4694.
-/

open Set Metric InnerProductSpace
open scoped ContDiff Laplacian

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- **The comparison function** (De Silva–Jerison (2011), Step 2a of the proof of Theorem 1.3).
See the module docstring. -/
theorem exists_comparison_function (hd : 2 ≤ d) {L : ℝ} (hL : 2 ≤ L) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ {u : E d → ℝ} {e : E d} {φ : E d → ℝ}, ‖e‖ = 1 →
      ContinuousOn u (cylinder e 1 L) → (∀ x ∈ cylinder e 1 L, 0 ≤ u x) →
      IsLocalEnergyMinimizer (cylinder e 1 L) (fun _ ↦ 1) u →
      (∀ x ∈ cylinder e 1 L, ∀ s : ℝ, 0 ≤ s → x + s • e ∈ cylinder e 1 L →
        u x ≤ u (x + s • e)) →
      (∀ x (s : ℝ), φ (x + s • e) = φ x) → (∀ x ∈ cylinder e 1 L, |φ x| ≤ L - 1) →
      (∀ x ∈ cylinder e 1 L, 0 < u x ↔ φ x < inner ℝ x e) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 →
      ∃ w : E d → ℝ, ContinuousOn w (cylinder e (9 / 10) (L - 1 / 2)) ∧
        HarmonicOnNhd w {x ∈ cylinder e (9 / 10) (L - 1 / 2) | 0 < u x} ∧
        (∀ x ∈ cylinder e (19 / 20) (L - 1 / 4),
          u (x - ε • e) + c₁ * ε * collarProfile e (L - 3 / 4) x ≤ w x ∧
          w x ≤ u x - c₁ * ε * collarProfile e (L - 3 / 4) x) ∧
        (∀ x ∈ cylinder e (19 / 20) (L - 1 / 4) \ cylinder e (9 / 10) (L - 1 / 2),
          w x = u (x - ε • e) + c₁ * ε * collarProfile e (L - 3 / 4) x) := by
  obtain ⟨cs, hcs, hsep⟩ := exists_separation hd (L := L) (τ := 1 / 20) hL (by norm_num)
    (by norm_num)
  refine ⟨cs / 2, by positivity, ?_⟩
  intro u e φ he hcu hu0 hmin hmono hφe hφL hpos ε hε hε8
  set C := cylinder e 1 L with hC
  set U := cylinder e (19 / 20) (L - 1 / 4) with hU
  set B := cylinder e (9 / 10) (L - 1 / 2) with hB
  set ζ := collarProfile e (L - 3 / 4) with hζ
  set a : ℝ := cs / 2 * ε with ha
  set v : E d → ℝ := fun x ↦ u (x - ε • e) with hv
  have hCo : IsOpen C := isOpen_cylinder e 1 L
  have hUo : IsOpen U := isOpen_cylinder e _ _
  have hBo : IsOpen B := isOpen_cylinder e _ _
  have hUC : U ⊆ C := fun x hx ↦ ⟨hx.1.trans (by norm_num), hx.2.trans (by linarith)⟩
  -- the shifted point stays in `C`
  have hshift : ∀ x ∈ U, x - ε • e ∈ C := by
    intro x hx
    rw [sub_eq_add_neg, ← neg_smul]
    refine add_smul_mem_cylinder he (hUC hx) ?_
    have := abs_lt.1 hx.2
    rw [abs_lt]; constructor <;> linarith
  -- `u` and `v` are local minimizers in `U`
  have huU : IsLocalEnergyMinimizer U (fun _ ↦ 1) u := hmin.mono hCo hUo hUC
  have hvU : IsLocalEnergyMinimizer U (fun _ ↦ 1) v := by
    have h1 := IsLocalEnergyMinimizer.rescale hCo hmin (-(ε • e)) one_pos
    have h2 : (fun x ↦ u (-(ε • e) + (1 : ℝ) • x) / 1) = v := by
      funext x; simp [hv, neg_add_eq_sub]
    rw [h2] at h1
    refine h1.mono (hCo.preimage (by fun_prop)) hUo fun x hx ↦ ?_
    simp only [mem_preimage, one_smul, neg_add_eq_sub]
    exact hshift x hx
  have hcv : ContinuousOn v U :=
    hcu.comp (by fun_prop) fun x hx ↦ hshift x hx
  have hv0 : ∀ y ∈ U, 0 ≤ v y := fun y hy ↦ hu0 _ (hshift y hy)
  -- the profile
  have hζs : ContDiff ℝ ∞ ζ := contDiff_collarProfile e _
  have hζ0 : ∀ y ∈ U, 0 ≤ ζ y := fun y _ ↦ collarProfile_nonneg e _ y
  have hΔ : ∀ y ∈ U, 0 ≤ Δ ζ y := by
    intro y hy
    refine laplacian_collarProfile_nonneg e _ ?_
    have := (abs_lt.1 hy.2).2; linarith
  -- separation: `v + 2 a ζ ≤ u` on `U`
  have hgap : ∀ y ∈ U, v y + 2 * a * ζ y ≤ u y := by
    intro y hy
    have hmon : v y ≤ u y := by
      have := hmono (y - ε • e) (hshift y hy) ε hε.le (by rw [sub_add_cancel]; exact hUC hy)
      rwa [sub_add_cancel] at this
    by_cases hh : inner ℝ y e ≤ L - 3 / 4
    · rw [hζ, collarProfile_eq_zero hh]; linarith
    · push Not at hh
      have hy2 := abs_lt.1 hy.2
      have h := hsep he hcu hu0 hmin hmono hφe hφL hpos y (by linarith [hy.1]) (by linarith)
        (by linarith) ε hε.le (by linarith)
      have hζ1 : ζ y ≤ 1 := collarProfile_le_one e _ y
      have : 2 * a * ζ y ≤ cs * ε := by
        rw [ha]
        calc 2 * (cs / 2 * ε) * ζ y = cs * ε * ζ y := by ring
          _ ≤ cs * ε * 1 := mul_le_mul_of_nonneg_left hζ1 (by positivity)
          _ = cs * ε := mul_one _
      linarith
  -- the boundary data `g = v + a ζ`
  obtain ⟨Gv, hGv, -⟩ := id hvU
  have hg := MemH1Loc.add_smul_smooth hUo hGv (hζs.of_le (by simp)) a
  have hBcl : closure B ⊆ U := closure_cylinder_subset (by norm_num) (by linarith)
  obtain ⟨w, Gw, hobs, hwc, hwh⟩ := exists_comparison_of_minimizers (d := d)
    (Qu := fun _ ↦ 1) (Qv := fun _ ↦ 1) (by omega) hUo hBo (isBounded_cylinder he _ _) hBcl
    ⟨1, fun _ _ ↦ by norm_num⟩ ⟨1, fun _ _ ↦ by norm_num⟩ huU
    hvU (hcu.mono hUC) hcv hv0 hζs hζ0 hΔ (a := a) (by positivity) hg (fun y _ ↦ le_rfl)
    (fun y hy ↦ by have := hgap y hy; linarith)
  refine ⟨w, hwc, hwh, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have := hobs.2.2.1 x hx
    simp only [mem_Icc] at this
    exact this
  · exact hobs.2.1 x hx

end EllipticBernoulli
