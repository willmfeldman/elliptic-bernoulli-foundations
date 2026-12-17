/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.MonotoneCone.GradientBoundRatio
public import EllipticBernoulli.MonotoneCone.GradientBoundCollar
import EllipticBernoulli.MonotoneCone.Toolkit
import EllipticBernoulli.Harmonic.Harnack
import EllipticBernoulli.Harmonic.GradientEstimate
import EllipticBernoulli.Viscosity.Basic
import EllipticBernoulli.Viscosity.Harmonic
import EllipticBernoulli.Variational.OneSided
import Mathlib.Analysis.Calculus.MeanValue

/-!
# `h = u - w` is comparable to `ε u`

In the normalized setting, let `w` be a comparison function as produced by
`exists_comparison_function`: continuous on `B = cylinder e (9/10) (L - 1/2)`, harmonic in
`B ∩ {u > 0}`, with `u(· - ε e) + c₁ ε ζ ≤ w ≤ u - c₁ ε ζ` on `cylinder e (19/20) (L - 1/4)`.
Then `h = u - w` satisfies `c₂ ε u ≤ h ≤ C₂ ε u` on `cylinder e (3/4) (L - 3/4) ∩ {u > 0}`
(De Silva–Jerison (2011), Step 2c of the proof of Theorem 1.3).

## Main results

* `exists_le_ref`: `u(x₁) ≤ C(d, L)` at the reference point `x₁ = (L - 5/8) e`.
* `exists_sub_shift_le_ref`: `u(x₁) - u(x₁ - ε e) ≤ C ε u(x₁)` for `0 ≤ ε ≤ 1/32`.
* `exists_two_sided`.

## References

* D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
  (2011), no. 4, 538–555; arXiv:1009.4694.
-/

open Set Metric InnerProductSpace

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- The ball `B_{1/4}((L - 5/8) e)` lies in the positive phase. -/
theorem ball_ref_subset {e : E d} (he : ‖e‖ = 1) {L : ℝ} (hL : 2 ≤ L) {u φ : E d → ℝ}
    (hφL : ∀ x ∈ cylinder e 1 L, |φ x| ≤ L - 1)
    (hpos : ∀ x ∈ cylinder e 1 L, 0 < u x ↔ φ x < inner ℝ x e) :
    ball ((L - 5 / 8) • e) (1 / 4) ⊆ posSet u (cylinder e 1 L) := by
  intro z hz
  rw [mem_ball] at hz
  have hl := norm_sub_inner_smul_le_add he ((L - 5 / 8) • e) z
  rw [smul_sub_inner_smul_self he, norm_zero] at hl
  have hi := abs_le.1 (abs_inner_sub_le he z ((L - 5 / 8) • e))
  rw [inner_smul_self_left he] at hi
  have hzC : z ∈ cylinder e 1 L := ⟨by linarith, by rw [abs_lt]; constructor <;> linarith⟩
  refine ⟨hzC, (hpos z hzC).2 ?_⟩
  linarith [(abs_le.1 (hφL z hzC)).2]

/-- **An upper bound at the reference point.** `u((L - 5/8) e) ≤ C(d, L)`. -/
theorem exists_le_ref (hd : 2 ≤ d) {L : ℝ} (hL : 2 ≤ L) :
    ∃ Cu : ℝ, 0 < Cu ∧ ∀ {u : E d → ℝ} {e : E d} {φ : E d → ℝ}, ‖e‖ = 1 →
      ContinuousOn u (cylinder e 1 L) → (∀ x ∈ cylinder e 1 L, 0 ≤ u x) →
      IsLocalEnergyMinimizer (cylinder e 1 L) (fun _ ↦ 1) u →
      ContinuousOn φ (cylinder e 1 L) →
      (∀ x (s : ℝ), φ (x + s • e) = φ x) → (∀ x ∈ cylinder e 1 L, |φ x| ≤ L - 1) →
      (∀ x ∈ cylinder e 1 L, 0 < u x ↔ φ x < inner ℝ x e) →
      u ((L - 5 / 8) • e) ≤ Cu := by
  obtain ⟨c₀, hc₀, hcork⟩ := exists_corkscrew hd
  obtain ⟨K, hK, hlip⟩ := exists_le_mul_dist_of_eq_zero (d := d) (by omega)
  set c : ℝ := min c₀ 1 with hc
  have hc0 : 0 < c := lt_min hc₀ one_pos
  obtain ⟨Ch, hCh, hch⟩ := exists_harnack_cylinder (d := d) hL (r := c * (1 / 20))
    (by positivity) (by nlinarith [min_le_right c₀ 1])
  refine ⟨Ch * (K * (1 / 20)) + 1, by positivity, ?_⟩
  intro u e φ he hcu hu0 hmin hφc hφe hφL hpos
  set C := cylinder e 1 L with hC
  have hCo : IsOpen C := isOpen_cylinder e 1 L
  have hvisc : IsViscSolution C (fun _ ↦ 1) u :=
    IsLocalEnergyMinimizer.isViscSolution hCo continuousOn_const (fun _ _ ↦ zero_le_one) hcu hu0
      hmin
  have hHarm : HarmonicOnNhd u (posSet u C) := IsViscSolution.harmonicOnNhd_posSet hCo hvisc
  -- the free-boundary point on the axis
  set P : E d := φ 0 • e with hP
  have hP0 : φ P = φ 0 := by rw [hP, ← zero_add (φ 0 • e), hφe]
  have h0C : (0 : E d) ∈ C := ⟨by simp, by simp; linarith⟩
  have hφ0 := abs_le.1 (hφL 0 h0C)
  have hPh : inner ℝ P e = φ 0 := inner_smul_self_left he _
  have hPl : P - inner ℝ P e • e = 0 := smul_sub_inner_smul_self he _
  have hPball : ∀ ρ, 0 ≤ ρ → ρ < 1 → closedBall P ρ ⊆ C := fun ρ hρ0 hρ ↦
    closedBall_subset_cylinder he (by rw [hPl, norm_zero]; linarith)
      (by rw [hPh]; have := abs_le.2 ⟨hφ0.1, hφ0.2⟩; linarith)
  have hPC : P ∈ C := hPball 0 le_rfl one_pos (mem_closedBall_self le_rfl)
  have hPu : u P = 0 := by
    have : ¬ 0 < u P := by rw [hpos P hPC, hP0, hPh]; exact lt_irrefl _
    exact le_antisymm (not_lt.1 this) (hu0 P hPC)
  have hPcl : P ∈ closure (posSet u C) := by
    have hfb : P ∈ freeBoundary u C := by
      rw [freeBoundary_cylinder_eq_graph he hφc hφe hpos]
      exact ⟨hPC, by rw [hPh, hP0]⟩
    exact frontier_subset_closure hfb.1
  obtain ⟨y, hyb, -⟩ := hcork C u P (1 / 20) hCo hcu hu0 hmin hPcl (by norm_num)
    (hPball _ (by norm_num) (by norm_num))
  have hyB : ball y (c * (1 / 20)) ⊆ posSet u C ∩ ball P (1 / 20) :=
    (ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) (by norm_num))).trans hyb
  have hyP : dist y P < 1 / 20 := mem_ball.1 (hyB (mem_ball_self (by positivity))).2
  have hyD : y ∈ posSet u C := (hyB (mem_ball_self (by positivity))).1
  -- `u y ≤ K / 20`
  have huy : u y ≤ K * (1 / 20) := by
    have h := hlip C u y P hCo hcu hu0 hmin hPu (hPball _ (by positivity) (by linarith))
    calc u y ≤ K * dist y P := h
      _ ≤ K * (1 / 20) := mul_le_mul_of_nonneg_left hyP.le hK
  -- chain from `y` to the reference point
  have hBC : cylinder e (9 / 10) (L - 1 / 2) ⊆ C := fun z hz ↦
    ⟨hz.1.trans (by norm_num), hz.2.trans (by linarith)⟩
  have hDP : {x ∈ cylinder e (9 / 10) (L - 1 / 2) | φ x < inner ℝ x e} ⊆ posSet u C :=
    fun z hz ↦ ⟨hBC hz.1, (hpos z (hBC hz.1)).2 hz.2⟩
  have hy' : ‖y - inner ℝ y e • e‖ ≤ 8 / 10 := by
    have := norm_sub_inner_smul_le_add he P y
    rw [hPl, norm_zero] at this; linarith
  have hyh : inner ℝ y e ≤ L - 5 / 8 := by
    have := (abs_le.1 (abs_inner_sub_le he y P)).2
    rw [hPh] at this; linarith
  have hysup : ∀ z ∈ ball y (c * (1 / 20)), φ z < inner ℝ z e := fun z hz ↦
    (hpos z (hyB hz).1.1).1 (hyB hz).1.2
  have h := (hch he hφe hφL (hHarm.mono hDP) (fun z hz ↦ hu0 z (hBC hz.1)) y hy' hyh hysup).2
  nlinarith

/-- **Lipschitz bound at the reference point.** `u(x₁) - u(x₁ - ε e) ≤ C ε u(x₁)`,
`x₁ = (L - 5/8) e`, for `0 ≤ ε ≤ 1/32`. -/
theorem exists_sub_shift_le_ref (hd : 2 ≤ d) {L : ℝ} (hL : 2 ≤ L) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ {u : E d → ℝ} {e : E d} {φ : E d → ℝ}, ‖e‖ = 1 →
      ContinuousOn u (cylinder e 1 L) → (∀ x ∈ cylinder e 1 L, 0 ≤ u x) →
      IsLocalEnergyMinimizer (cylinder e 1 L) (fun _ ↦ 1) u →
      (∀ x ∈ cylinder e 1 L, |φ x| ≤ L - 1) →
      (∀ x ∈ cylinder e 1 L, 0 < u x ↔ φ x < inner ℝ x e) →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 32 →
      u ((L - 5 / 8) • e) - u ((L - 5 / 8) • e - ε • e) ≤ Cg * ε * u ((L - 5 / 8) • e) := by
  obtain ⟨Cgr, hCgr, hgrad⟩ := exists_norm_fderiv_le_div_of_harmonic (d := d) (by omega)
  set H : ℝ := ((3 : ℝ) ^ d) ^ 8
  refine ⟨Cgr * H * 16, by positivity, ?_⟩
  intro u e φ he hcu hu0 hmin hφL hpos ε hε0 hε
  set C := cylinder e 1 L with hC
  set x₁ : E d := (L - 5 / 8) • e with hx₁
  have hCo : IsOpen C := isOpen_cylinder e 1 L
  have hvisc : IsViscSolution C (fun _ ↦ 1) u :=
    IsLocalEnergyMinimizer.isViscSolution hCo continuousOn_const (fun _ _ ↦ zero_le_one) hcu hu0
      hmin
  have hHarm : HarmonicOnNhd u (posSet u C) := IsViscSolution.harmonicOnNhd_posSet hCo hvisc
  have hball := ball_ref_subset he hL hφL hpos
  have h2 : ball x₁ (2 * (1 / 8)) = ball x₁ (1 / 4) := by norm_num
  have hharn := harnack_ball_explicit u x₁ (1 / 8) (by norm_num) (h2 ▸ hHarm.mono hball)
    (fun z hz ↦ hu0 z (hball (h2 ▸ hz)).1)
  have hbound : ∀ z ∈ ball x₁ (1 / 16), ‖fderiv ℝ u z‖ ≤ Cgr * H * 16 * u x₁ := by
    intro z hz
    have hsub : closedBall z (1 / 16) ⊆ ball x₁ (1 / 8) := by
      intro y hy
      rw [mem_ball] at hz ⊢; rw [mem_closedBall] at hy
      linarith [dist_triangle y z x₁]
    have := hgrad u z (1 / 16) (H * u x₁) (by norm_num)
      (hHarm.mono (hsub.trans ((ball_subset_ball (by norm_num)).trans hball)))
      (fun y hy ↦ by
        rw [abs_of_nonneg (hu0 y (hball (ball_subset_ball (by norm_num) (hsub hy))).1)]
        exact hharn y (hsub hy) x₁ (mem_ball_self (by norm_num)))
    calc ‖fderiv ℝ u z‖ ≤ Cgr * (H * u x₁) / (1 / 16) := this
      _ = Cgr * H * 16 * u x₁ := by ring
  have hdiff : ∀ z ∈ ball x₁ (1 / 16), DifferentiableAt ℝ u z := fun z hz ↦
    (hHarm z (hball (ball_subset_ball (by norm_num) hz))).1.differentiableAt (by norm_num)
  have hmem : x₁ - ε • e ∈ ball x₁ (1 / 16) := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hε0]; linarith
  have h := (convex_ball x₁ (1 / 16)).norm_image_sub_le_of_norm_fderiv_le hdiff hbound hmem
    (mem_ball_self (by norm_num))
  rw [sub_sub_cancel, norm_smul, he, mul_one, Real.norm_of_nonneg hε0] at h
  have := le_abs_self (u x₁ - u (x₁ - ε • e))
  rw [← Real.norm_eq_abs] at this
  nlinarith

/-- **`h = u - w` is comparable to `ε u`** (De Silva–Jerison (2011), Step 2c of the proof of
Theorem 1.3). For `d ≥ 2`, `L ≥ 2` and `c₁ > 0` there are `c₂, C₂ > 0` such that, if `w` is
continuous on `B = cylinder e (9/10) (L - 1/2)`, harmonic in `B ∩ {u > 0}` and
`u(· - ε e) + c₁ ε ζ ≤ w ≤ u - c₁ ε ζ` on `cylinder e (19/20) (L - 1/4)` (`ζ` the collar profile
at height `L - 3/4`, `0 < ε ≤ 1/32`), then `c₂ ε u ≤ u - w ≤ C₂ ε u` on
`cylinder e (3/4) (L - 3/4) ∩ {u > 0}`. -/
theorem exists_two_sided (hd : 2 ≤ d) {L : ℝ} (hL : 2 ≤ L) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ c₂ C₂ : ℝ, 0 < c₂ ∧ 0 < C₂ ∧ ∀ {u : E d → ℝ} {e : E d} {φ : E d → ℝ}, ‖e‖ = 1 →
      ContinuousOn u (cylinder e 1 L) → (∀ x ∈ cylinder e 1 L, 0 ≤ u x) →
      IsLocalEnergyMinimizer (cylinder e 1 L) (fun _ ↦ 1) u →
      ContinuousOn φ (cylinder e 1 L) →
      (∀ x (s : ℝ), φ (x + s • e) = φ x) → (∀ x ∈ cylinder e 1 L, |φ x| ≤ L - 1) →
      (∀ x ∈ cylinder e 1 L, 0 < u x ↔ φ x < inner ℝ x e) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 32 → ∀ w : E d → ℝ,
      ContinuousOn w (cylinder e (9 / 10) (L - 1 / 2)) →
      HarmonicOnNhd w {x ∈ cylinder e (9 / 10) (L - 1 / 2) | 0 < u x} →
      (∀ x ∈ cylinder e (19 / 20) (L - 1 / 4),
        u (x - ε • e) + c₁ * ε * collarProfile e (L - 3 / 4) x ≤ w x ∧
        w x ≤ u x - c₁ * ε * collarProfile e (L - 3 / 4) x) →
      ∀ x ∈ cylinder e (3 / 4) (L - 3 / 4), 0 < u x →
        c₂ * ε * u x ≤ u x - w x ∧ u x - w x ≤ C₂ * ε * u x := by
  obtain ⟨A, hA, hratio⟩ := exists_ratio_cylinder hd hL
  obtain ⟨Cu, hCu, hup⟩ := exists_le_ref hd hL
  obtain ⟨Cg, hCg, hshift⟩ := exists_sub_shift_le_ref hd hL
  set g₀ : ℝ := expNegInvGlue (1 / 8) with hg₀
  have hg₀0 : 0 < g₀ := expNegInvGlue.pos_of_pos (by norm_num)
  refine ⟨c₁ * g₀ / (A * Cu), A * (Cg + 1), by positivity, by positivity, ?_⟩
  intro u e φ he hcu hu0 hmin hφc hφe hφL hpos ε hε hε32 w hwc hwh hw x hx hux
  set C := cylinder e 1 L with hC
  set B := cylinder e (9 / 10) (L - 1 / 2) with hB
  set U := cylinder e (19 / 20) (L - 1 / 4) with hU
  set x₁ : E d := (L - 5 / 8) • e with hx₁
  have hCo : IsOpen C := isOpen_cylinder e 1 L
  have hvisc : IsViscSolution C (fun _ ↦ 1) u :=
    IsLocalEnergyMinimizer.isViscSolution hCo continuousOn_const (fun _ _ ↦ zero_le_one) hcu hu0
      hmin
  have hHarm : HarmonicOnNhd u (posSet u C) := IsViscSolution.harmonicOnNhd_posSet hCo hvisc
  have hBC : B ⊆ C := fun z hz ↦ ⟨hz.1.trans (by norm_num), hz.2.trans (by linarith)⟩
  have hBU : B ⊆ U := fun z hz ↦ ⟨hz.1.trans (by norm_num), hz.2.trans (by linarith)⟩
  have hUC : U ⊆ C := fun z hz ↦ ⟨hz.1.trans (by norm_num), hz.2.trans (by linarith)⟩
  have hshiftC : ∀ z ∈ U, z - ε • e ∈ C := by
    intro z hz
    rw [sub_eq_add_neg, ← neg_smul]
    refine add_smul_mem_cylinder he (hUC hz) ?_
    have := abs_lt.1 hz.2
    rw [abs_lt]; constructor <;> linarith
  -- `h = u - w`
  have hhc : ContinuousOn (fun z ↦ u z - w z) B := (hcu.mono hBC).sub hwc
  have hhh : HarmonicOnNhd (fun z ↦ u z - w z) {z ∈ B | φ z < inner ℝ z e} := by
    have h1 : HarmonicOnNhd u {z ∈ B | φ z < inner ℝ z e} :=
      hHarm.mono fun z hz ↦ ⟨hBC hz.1, (hpos z (hBC hz.1)).2 hz.2⟩
    have h2 : HarmonicOnNhd w {z ∈ B | φ z < inner ℝ z e} :=
      hwh.mono fun z hz ↦ ⟨hz.1, (hpos z (hBC hz.1)).2 hz.2⟩
    exact h1.sub h2
  have hζ0 : ∀ z, 0 ≤ collarProfile e (L - 3 / 4) z := collarProfile_nonneg e _
  have hh0 : ∀ z ∈ B, 0 ≤ u z - w z := by
    intro z hz
    have := (hw z (hBU hz)).2
    have := mul_nonneg (mul_nonneg hc₁.le hε.le) (hζ0 z)
    linarith
  have hhz : ∀ z ∈ B, inner ℝ z e ≤ φ z → u z - w z = 0 := by
    intro z hz hzφ
    have huz : u z = 0 := le_antisymm (not_lt.1 fun h ↦ (not_lt.2 hzφ) ((hpos z (hBC hz)).1 h))
      (hu0 z (hBC hz))
    have h1 := hw z (hBU hz)
    have h2 := hu0 _ (hshiftC z (hBU hz))
    have h3 : 0 ≤ c₁ * ε * collarProfile e (L - 3 / 4) z := by
      have := hζ0 z; positivity
    have : w z = 0 := by linarith [h1.1, h1.2]
    rw [huz, this, sub_zero]
  have hxC : x ∈ C := ⟨hx.1.trans (by norm_num), hx.2.trans (by linarith)⟩
  obtain ⟨hr1, hr2⟩ := hratio he hcu hu0 hmin hφe hφL hpos hhc hhh hh0 hhz x hx
    ((hpos x hxC).1 hux)
  rw [← hx₁] at hr1 hr2
  -- the reference values
  have hx₁B : x₁ ∈ B := ⟨by rw [hx₁, smul_sub_inner_smul_self he]; norm_num,
    by rw [hx₁, inner_smul_self_left he, abs_of_pos (by linarith)]; linarith⟩
  have hux₁ : 0 < u x₁ := (ball_ref_subset he hL hφL hpos (mem_ball_self (by norm_num))).2
  have hζx₁ : collarProfile e (L - 3 / 4) x₁ = g₀ := by
    rw [collarProfile, hx₁, inner_smul_self_left he, hg₀]; norm_num
  have hw₁ := hw x₁ (hBU hx₁B)
  rw [hζx₁] at hw₁
  have hlow₁ : c₁ * ε * g₀ ≤ u x₁ - w x₁ := by linarith [hw₁.2]
  have hsh := hshift he hcu hu0 hmin hφL hpos ε hε.le hε32
  rw [← hx₁] at hsh
  have hup₁ : u x₁ - w x₁ ≤ Cg * ε * u x₁ := by
    have : 0 ≤ c₁ * ε * g₀ := by positivity
    linarith [hw₁.1]
  have hCu₁ : u x₁ ≤ Cu := hup he hcu hu0 hmin hφc hφe hφL hpos
  have hxB : x ∈ B := ⟨hx.1.trans (by norm_num), hx.2.trans (by linarith)⟩
  have hh0x := hh0 x hxB
  constructor
  · have h1 : u x * (c₁ * ε * g₀) ≤ A * ((u x - w x) * u x₁) :=
      (mul_le_mul_of_nonneg_left hlow₁ hux.le).trans hr2
    have h2 : A * ((u x - w x) * u x₁) ≤ A * ((u x - w x) * Cu) := by gcongr
    have h3 : A * ((u x - w x) * Cu) = (u x - w x) * (A * Cu) := by ring
    rw [show c₁ * g₀ / (A * Cu) * ε * u x = u x * (c₁ * ε * g₀) / (A * Cu) by
      field_simp, div_le_iff₀ (by positivity)]
    linarith
  · have h1 : (u x - w x) * u x₁ ≤ A * (u x * (Cg * ε * u x₁)) :=
      hr1.trans (by gcongr)
    have h2 : (u x - w x) * u x₁ ≤ (A * Cg * ε * u x) * u x₁ := by linarith [h1]
    have h3 := le_of_mul_le_mul_right h2 hux₁
    have h4 : A * Cg * ε * u x ≤ A * (Cg + 1) * ε * u x := by
      have : 0 ≤ A * ε * u x := by positivity
      nlinarith
    linarith

end EllipticBernoulli
