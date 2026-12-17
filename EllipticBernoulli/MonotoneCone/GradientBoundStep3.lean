/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.MonotoneCone.GradientBoundProfile
public import EllipticBernoulli.MonotoneCone.GradientBoundCollar
public import EllipticBernoulli.Defs.Variational
import EllipticBernoulli.MonotoneCone.GradientBoundComparison
import EllipticBernoulli.MonotoneCone.GradientBoundTwoSided
import EllipticBernoulli.MonotoneCone.GradientBoundGradW
import EllipticBernoulli.MonotoneCone.GradientBoundPositive
import EllipticBernoulli.MonotoneCone.GradientBoundDeform
import EllipticBernoulli.MonotoneCone.Toolkit
import EllipticBernoulli.Harmonic.Basic
import EllipticBernoulli.Harmonic.MaxPrinciple
import EllipticBernoulli.Harmonic.BoundaryHarnackBasic
import EllipticBernoulli.QuantChart.Scaling
import EllipticBernoulli.QuantChart.Restrict
import EllipticBernoulli.Viscosity.Basic
import EllipticBernoulli.Viscosity.Harmonic
import EllipticBernoulli.Variational.OneSided

/-!
# The deformation (Step 3 of De Silva–Jerison)

In the normalized setting, for `0 < ε ≤ ε₀`: with `v = u(· - ε e)`, the comparison function `w` and
the profile `g = liftProfile e a κ`, `v ≤ (w - c₄ ε g)⁺` on `B = cylinder e (9/10) (L - 1/2)`
(De Silva–Jerison (2011), Step 3 of the proof of Theorem 1.3). The touching point of the
continuity method is excluded by the strong maximum principle and a second-derivative test in the
positive phase of `v`, and by the viscosity subsolution property of `v` on its free boundary, with
the test function `w - t₀ g` localized to a globally smooth function.

## Main results

* `exists_deformation`.

## References

* D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
  (2011), no. 4, 538–555; arXiv:1009.4694.
-/

open Set Metric Filter Topology InnerProductSpace
open scoped ContDiff Laplacian

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- The profile parameters `a = 1/(10 L)`, `κ = a²/(4 d)`. -/
theorem liftProfile_params (hd : 1 ≤ d) {L : ℝ} (hL : 1 ≤ L) :
    0 < 1 / (10 * L) ∧ 0 < (1 / (10 * L)) ^ 2 / (4 * d) := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  exact ⟨by positivity, by positivity⟩

set_option maxHeartbeats 800000 in
-- one long proof: the continuity method with all constants of Steps 1–2 in context
/-- **The deformation** (De Silva–Jerison (2011), Step 3 of the proof of Theorem 1.3). -/
theorem exists_deformation (hd : 2 ≤ d) {L : ℝ} (hL : 2 ≤ L) :
    ∃ ε₀ c₄ : ℝ, 0 < ε₀ ∧ 0 < c₄ ∧ ∀ {u : E d → ℝ} {e : E d} {φ : E d → ℝ}, ‖e‖ = 1 →
      ContinuousOn u (cylinder e 1 L) → (∀ x ∈ cylinder e 1 L, 0 ≤ u x) →
      IsLocalEnergyMinimizer (cylinder e 1 L) (fun _ ↦ 1) u →
      (∀ x ∈ cylinder e 1 L, ∀ s : ℝ, 0 ≤ s → x + s • e ∈ cylinder e 1 L →
        u x ≤ u (x + s • e)) →
      ContinuousOn φ (cylinder e 1 L) →
      (∀ x (s : ℝ), φ (x + s • e) = φ x) → (∀ x ∈ cylinder e 1 L, |φ x| ≤ L - 1) →
      (∀ x ∈ cylinder e 1 L, 0 < u x ↔ φ x < inner ℝ x e) →
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ w : E d → ℝ,
        (∀ x ∈ cylinder e (9 / 10) (L - 1 / 2), w x ≤ u x) ∧
        ∀ x ∈ cylinder e (9 / 10) (L - 1 / 2), u (x - ε • e) ≤
          max (w x - c₄ * ε * liftProfile e (1 / (10 * L)) ((1 / (10 * L)) ^ 2 / (4 * d)) x) 0 := by
  obtain ⟨c₁, hc₁, hcomp⟩ := exists_comparison_function hd hL
  obtain ⟨c₂, C₂, hc₂, hC₂, htwo⟩ := exists_two_sided hd hL hc₁
  obtain ⟨εg, δ₁, c, C₃, hεg, hδ₁, hc, hC₃, hgradw⟩ := exists_norm_fderiv_comparison_le hd hL hc₁
  obtain ⟨cn, hcn, hnd⟩ := exists_mul_le_of_ball_subset_posSet hd
  have hd1 : 1 ≤ d := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hL0 : 0 < L := by linarith
  set a : ℝ := 1 / (10 * L) with ha
  set κ : ℝ := a ^ 2 / (4 * d) with hκ
  obtain ⟨ha0, hκ0⟩ := liftProfile_params hd1 (L := L) (by linarith)
  set Mg : ℝ := 2 * (κ * (a + 4 * (1 + L))) with hMg
  have hMg0 : 0 ≤ Mg := by positivity
  set g₁ : ℝ := expNegInvGlue (1 / 8) with hg₁
  have hg₁0 : 0 < g₁ := expNegInvGlue.pos_of_pos (by norm_num)
  set c₄ : ℝ := min (c₁ * g₁ / 2) (c / (2 * (2 * C₃ + Mg + 1))) with hc₄
  have hc₄0 : 0 < c₄ := lt_min (by positivity) (by positivity)
  set ρ₀ : ℝ := min δ₁ (1 / 40) with hρ₀
  have hρ₀0 : 0 < ρ₀ := lt_min hδ₁ (by norm_num)
  set ε₀ : ℝ := min (min (1 / 32) εg) (min (1 / (2 * (C₂ + 1))) (cn * ρ₀ / (4 * c₄))) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (lt_min (by norm_num) hεg) (lt_min (by positivity) (by positivity))
  refine ⟨ε₀, c₄, hε₀0, hc₄0, ?_⟩
  intro u e φ he hcu hu0 hmin hmono hφc hφe hφL hpos ε hε hεε
  have hε32 : ε ≤ 1 / 32 := hεε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεg' : ε ≤ εg := hεε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεC₂ : C₂ * ε ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * (C₂ + 1)) := hεε.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1; nlinarith
  have hεn : 2 * (c₄ * ε) < cn * ρ₀ := by
    have h1 : ε ≤ cn * ρ₀ / (4 * c₄) := hεε.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    have : 0 < cn * ρ₀ := by positivity
    nlinarith
  obtain ⟨w, hwc, hwh, hw, -⟩ := hcomp he hcu hu0 hmin hmono hφe hφL hpos ε hε (by linarith)
  set g := liftProfile e a κ with hg
  set T : ℝ := c₄ * ε with hT
  have hT0 : 0 < T := by positivity
  set C := cylinder e 1 L with hC
  set B := cylinder e (9 / 10) (L - 1 / 2) with hB
  set Uv := cylinder e (19 / 20) (L - 1 / 4) with hUv
  set v : E d → ℝ := fun x ↦ u (x - ε • e) with hv
  set ζ := collarProfile e (L - 3 / 4) with hζ
  have hCo : IsOpen C := isOpen_cylinder e 1 L
  have hBo : IsOpen B := isOpen_cylinder e _ _
  have hUvo : IsOpen Uv := isOpen_cylinder e _ _
  have hBC : B ⊆ C := fun z hz ↦ ⟨hz.1.trans (by norm_num), hz.2.trans (by linarith)⟩
  have hBU : B ⊆ Uv := fun z hz ↦ ⟨hz.1.trans (by norm_num), hz.2.trans (by linarith)⟩
  have hUC : Uv ⊆ C := fun z hz ↦ ⟨hz.1.trans (by norm_num), hz.2.trans (by linarith)⟩
  have hshift : ∀ z ∈ Uv, z - ε • e ∈ C := by
    intro z hz
    rw [sub_eq_add_neg, ← neg_smul]
    refine add_smul_mem_cylinder he (hUC hz) ?_
    have := abs_lt.1 hz.2
    rw [abs_lt]; constructor <;> linarith
  have hvisc : IsViscSolution C (fun _ ↦ 1) u :=
    IsLocalEnergyMinimizer.isViscSolution hCo continuousOn_const (fun _ _ ↦ zero_le_one) hcu hu0
      hmin
  have hHarm : HarmonicOnNhd u (posSet u C) := IsViscSolution.harmonicOnNhd_posSet hCo hvisc
  -- `v` on `Uv`
  have hvc : ContinuousOn v Uv := hcu.comp (by fun_prop) fun x hx ↦ hshift x hx
  have hv0 : ∀ y ∈ Uv, 0 ≤ v y := fun y hy ↦ hu0 _ (hshift y hy)
  have hvmin : IsLocalEnergyMinimizer Uv (fun _ ↦ 1) v := by
    have h1 := IsLocalEnergyMinimizer.rescale hCo hmin (-(ε • e)) one_pos
    have h2 : (fun x ↦ u (-(ε • e) + (1 : ℝ) • x) / 1) = v := by
      funext x; simp [hv, neg_add_eq_sub]
    rw [h2] at h1
    refine h1.mono (hCo.preimage (by fun_prop)) hUvo fun x hx ↦ ?_
    simp only [mem_preimage, one_smul, neg_add_eq_sub]
    exact hshift x hx
  have hvsub : IsViscSub Uv (fun _ ↦ 1) v :=
    (IsLocalEnergyMinimizer.isViscSolution hUvo continuousOn_const (fun _ _ ↦ zero_le_one) hvc
      hv0 hvmin).2
  have hvpos : ∀ x ∈ Uv, 0 < v x ↔ φ x + ε < inner ℝ x e := by
    intro x hx
    rw [hv, hpos _ (hshift x hx), sub_eq_add_neg, ← neg_smul, hφe, inner_add_smul_self he]
    constructor <;> intro h <;> linarith
  have hvharm : ∀ x ∈ Uv, 0 < v x → HarmonicAt v x := by
    intro x hx hvx
    have hmem : -(ε • e) + (1 : ℝ) • x ∈ posSet u C := by
      rw [one_smul, neg_add_eq_sub]; exact ⟨hshift x hx, hvx⟩
    have h2 := HarmonicAt.comp_add_smul (hHarm _ hmem)
    have hfun : (fun y ↦ u (-(ε • e) + (1 : ℝ) • y)) = v := by
      funext y; rw [one_smul, neg_add_eq_sub]
    rwa [hfun] at h2
  -- the profile
  have hgs : ContDiff ℝ ∞ g := contDiff_liftProfile e a κ
  have hgc : Continuous g := hgs.continuous
  have hg0 : ∀ x, 0 ≤ g x := liftProfile_nonneg
  have hg1 : ∀ x, g x ≤ 1 := liftProfile_le_one
  have hκa : κ ≤ (1 / (10 * L)) ^ 2 / (4 * d) := le_rfl
  have hhB : ∀ x ∈ B, |inner ℝ x e| ≤ L := fun x hx ↦ by linarith [hx.2]
  have hΔg : ∀ x ∈ B, 0 < g x → 0 < Δ g x := fun x hx hgx ↦
    laplacian_liftProfile_pos hd1 he hL0 hκ0 hκa (by linarith) (hhB x hx) hgx
  have hDg : ∀ x ∈ B, ‖fderiv ℝ g x‖ ≤ Mg := by
    intro x hx
    refine (norm_fderiv_liftProfile_le hκ0.le ha0.le he x).trans ?_
    have hxn : ‖x‖ < 1 + L := by
      have := cylinder_subset_ball he 1 L (hBC hx)
      rwa [mem_ball_zero_iff] at this
    rw [hMg]; gcongr
  -- the strict inequalities
  obtain ⟨hpos1, hpos2⟩ := comparison_pos hL hc₁ he hcu hu0 hmin hφc hφe hφL hpos hε
    (by linarith) hwh hw
  have hφB : ∀ z ∈ B, |φ z| ≤ L - 1 := fun z hz ↦ hφL z (hBC hz)
  -- the compact set
  set K : Set (E d) := {x | ‖x - inner ℝ x e • e‖ ≤ 7 / 10 ∧ |inner ℝ x e| ≤ L - 5 / 8} with hK
  have hKB : K ⊆ B := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ((isBounded_cylinder he _ _).subset hKB)
    have h1 : Continuous fun x : E d ↦ ‖x - inner ℝ x e • e‖ := by fun_prop
    have h2 : Continuous fun x : E d ↦ |inner ℝ x e| := by fun_prop
    exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)
  have hvle : ∀ x ∈ B, v x + c₁ * ε * ζ x ≤ w x := fun x hx ↦ (hw x (hBU hx)).1
  have hζ0 : ∀ x, 0 ≤ ζ x := collarProfile_nonneg e _
  have hcζ0 : ∀ x, 0 ≤ c₁ * ε * ζ x := fun x ↦ mul_nonneg (by positivity) (hζ0 x)
  refine ⟨w, fun x hx ↦ ?_, ?_⟩
  · have := (hw x (hBU hx)).2; linarith [hcζ0 x]
  refine deformation hKc hKB (hvc.mono hBU) hwc hgc.continuousOn (fun x _ ↦ hg0 x)
    (fun x _ ↦ hg1 x) hT0 (fun x hx ↦ by linarith [hvle x hx, hcζ0 x]) ?_ ?_
  · -- no failure outside `K`
    intro t ht x hx hxK hvx
    have hxv := (hvpos x (hBU hx)).1 hvx
    by_cases hx7 : 7 / 10 ≤ ‖x - inner ℝ x e • e‖
    · rw [show g x = 0 from liftProfile_eq_zero he hL0 hκ0.le (hhB x hx) hx7, mul_zero, sub_zero]
      linarith [hvle x hx, hcζ0 x]
    · -- then `x` is above height `L - 5/8`
      have hh : L - 5 / 8 < inner ℝ x e := by
        by_contra hcon
        refine hxK ⟨(not_le.1 hx7).le, abs_le.2 ⟨?_, not_lt.1 hcon⟩⟩
        linarith [(abs_le.1 (hφB x hx)).1]
      have hζx : g₁ ≤ ζ x := by
        rw [hζ, collarProfile]
        exact expNegInvGlue.monotone (by linarith)
      have h1 : t * g x ≤ c₁ * ε * ζ x := by
        calc t * g x ≤ T * 1 := mul_le_mul ht.2 (hg1 x) (hg0 x) hT0.le
          _ ≤ c₁ * g₁ / 2 * ε := by rw [mul_one, hT]; gcongr; exact min_le_left _ _
          _ ≤ c₁ * ε * ζ x := by
              have : c₁ * ε * g₁ ≤ c₁ * ε * ζ x := mul_le_mul_of_nonneg_left hζx (by positivity)
              nlinarith [mul_pos (mul_pos hc₁ hε) hg₁0]
      linarith [hvle x hx]
  · -- the strict inequality on `K ∩ closure {v > 0}`
    intro t₀ ht₀ hP x₀ hx₀
    obtain ⟨hx₀K, hx₀cl⟩ := hx₀
    have hx₀B := hKB hx₀K
    have hcl' : x₀ ∈ closure (posSet v Uv) :=
      closure_mono (fun y (hy : y ∈ {x ∈ B | 0 < v x}) ↦ (⟨hBU hy.1, hy.2⟩ : y ∈ posSet v Uv)) hx₀cl
    set W : E d → ℝ := fun y ↦ w y - t₀ * g y with hW
    -- height of `x₀` above `φ`: from the closure
    have hx₀φ : φ x₀ + ε ≤ inner ℝ x₀ e := by
      have hcont : ContinuousOn (fun y ↦ inner ℝ y e - (φ y + ε)) B :=
        (continuous_id.inner continuous_const).continuousOn.sub
          ((hφc.mono hBC).add continuousOn_const)
      have hsub : {x ∈ B | 0 < v x} ⊆ {y ∈ B | 0 ≤ inner ℝ y e - (φ y + ε)} := fun y hy ↦
        ⟨hy.1, by linarith [(hvpos y (hBU hy.1)).1 hy.2]⟩
      have hcl2 : closure {y ∈ B | 0 ≤ inner ℝ y e - (φ y + ε)} ∩ B ⊆
          {y ∈ B | 0 ≤ inner ℝ y e - (φ y + ε)} := by
        intro y ⟨hy, hyB⟩
        refine ⟨hyB, ?_⟩
        by_contra hneg
        push Not at hneg
        have hO : IsOpen (B ∩ (fun y ↦ inner ℝ y e - (φ y + ε)) ⁻¹' Iio 0) :=
          hcont.isOpen_inter_preimage hBo isOpen_Iio
        obtain ⟨z, hzO, hzS⟩ := mem_closure_iff.1 hy _ hO ⟨hyB, hneg⟩
        exact absurd hzS.2 (not_le.2 hzO.2)
      have := (hcl2 ⟨closure_mono hsub hx₀cl, hx₀B⟩).2
      linarith
    have hx₀u : 0 < u x₀ := (hpos x₀ (hBC hx₀B)).2 (by linarith)
    have hv₀ : 0 ≤ v x₀ := hv0 x₀ (hBU hx₀B)
    have hPx₀ := hP x₀ hx₀B
    -- smoothness of `W` in `{u > 0} ∩ B`
    set O : Set (E d) := {y ∈ B | 0 < u y} with hO
    have hOo : IsOpen O := by
      exact (hcu.mono hBC).isOpen_inter_preimage (t := Ioi (0 : ℝ)) hBo isOpen_Ioi
    have hx₀O : x₀ ∈ O := ⟨hx₀B, hx₀u⟩
    have hWs : ContDiffOn ℝ ∞ W O :=
      (HarmonicOnNhd.contDiffOn_top hOo hwh).sub (contDiffOn_const.mul hgs.contDiffOn)
    have hWc2 : ContDiffAt ℝ 2 W x₀ := ((hWs.contDiffAt (hOo.mem_nhds hx₀O)).of_le (by simp))
    have hΔW : Δ W x₀ = -(t₀ * Δ g x₀) := by
      have hw2 : ContDiffAt ℝ 2 w x₀ := (hwh x₀ hx₀O).1
      have hg2 : ContDiffAt ℝ 2 (fun y ↦ -t₀ * g y) x₀ :=
        contDiffAt_const.mul (hgs.contDiffAt.of_le (by simp))
      have hfun : W = w + fun y ↦ -t₀ * g y := by funext y; simp [hW]; ring
      rw [hfun, hw2.laplacian_add hg2, (hwh x₀ hx₀O).2.eq_of_nhds, Pi.zero_apply, zero_add]
      have : (fun y ↦ -t₀ * g y) = (-t₀) • g := by funext y; simp
      rw [this, laplacian_smul _ (hgs.contDiffAt.of_le (by simp))]
      simp
    rcases hv₀.lt_or_eq with hvp | hvz
    · -- Case A: `v x₀ > 0`
      have hWv : v x₀ ≤ W x₀ := by
        rcases le_total (W x₀) 0 with h | h
        · rw [max_eq_right h] at hPx₀; linarith
        · rwa [max_eq_left h] at hPx₀
      by_contra hF
      push Not at hF
      have hFeq : W x₀ = v x₀ := by simp only [hW] at hF ⊢; linarith
      by_cases htg : t₀ * g x₀ = 0
      · have := hpos1 x₀ hx₀B ((hvpos x₀ (hBU hx₀B)).1 hvp)
        simp only [hW, htg, sub_zero] at hFeq
        simp only [hv] at hFeq; linarith
      · have hg₀ : 0 < g x₀ := (hg0 x₀).lt_of_ne fun h ↦ htg (by rw [← h, mul_zero])
        have ht₀p : 0 < t₀ := ht₀.1.lt_of_ne fun h ↦ htg (by rw [← h, zero_mul])
        -- `W - v` has a local minimum `0` at `x₀`
        set Ov : Set (E d) := {y ∈ B | 0 < v y} with hOv
        have hOvo : IsOpen Ov := by
          exact (hvc.mono hBU).isOpen_inter_preimage (t := Ioi (0 : ℝ)) hBo isOpen_Ioi
        have hmin' : IsLocalMin (fun y ↦ W y - v y) x₀ := by
          filter_upwards [hOvo.mem_nhds ⟨hx₀B, hvp⟩] with y hy
          have h1 := hP y hy.1
          have h2 : v y ≤ W y := by
            rcases le_total (W y) 0 with h | h
            · rw [max_eq_right h] at h1; linarith [hy.2]
            · rwa [max_eq_left h] at h1
          rw [hFeq, sub_self]; simp only [hW] at h2 ⊢; linarith
        have hvh := hvharm x₀ (hBU hx₀B) hvp
        have hΔ := laplacian_nonneg_of_isLocalMin_of_contDiffAt hmin' (hWc2.sub hvh.1)
        have hfun : (fun y ↦ W y - v y) = W + fun y ↦ -v y := by funext y; simp; ring
        rw [hfun, hWc2.laplacian_add hvh.1.neg] at hΔ
        have : Δ (fun y ↦ -v y) x₀ = 0 := by
          have h1 : (fun y ↦ -v y) = (-1 : ℝ) • v := by funext y; simp
          rw [h1, laplacian_smul _ hvh.1, hvh.2.eq_of_nhds]; simp
        rw [this, add_zero, hΔW] at hΔ
        have := hΔg x₀ hx₀B hg₀
        nlinarith
    · -- Case B: `v x₀ = 0`
      rw [← hvz, sub_zero]
      have hWnn : 0 ≤ W x₀ := by
        by_contra hneg
        push Not at hneg
        have hWcont : ContinuousAt W x₀ := hWc2.continuousAt
        have hev : ∀ᶠ y in 𝓝 x₀, W y < 0 := hWcont.eventually (gt_mem_nhds hneg)
        obtain ⟨y, hyW, hyS⟩ := mem_closure_iff_nhds.1 hx₀cl _ hev
        have h1 := hP y hyS.1
        rw [max_eq_right hyW.le] at h1
        linarith [hyS.2]
      rcases hWnn.lt_or_eq with hWp | hW0
      · exact hWp
      · exfalso
        by_cases htg : t₀ * g x₀ = 0
        · have := hpos2 x₀ hx₀B (by linarith)
          have h2 : W x₀ = w x₀ := by simp only [hW, htg, sub_zero]
          linarith
        · have hg₀ : 0 < g x₀ := (hg0 x₀).lt_of_ne fun h ↦ htg (by rw [← h, mul_zero])
          have ht₀p : 0 < t₀ := ht₀.1.lt_of_ne fun h ↦ htg (by rw [← h, zero_mul])
          -- bounds at `x₀`
          have hx₀h : inner ℝ x₀ e ≤ φ x₀ + ε := by
            by_contra h; push Not at h
            have := (hvpos x₀ (hBU hx₀B)).2 h; linarith
          have hφx₀ := abs_le.1 (hφB x₀ hx₀B)
          have hx₀C₂ : x₀ ∈ cylinder e (3 / 4) (L - 3 / 4) :=
            ⟨by linarith [hx₀K.1], abs_lt.2 ⟨by linarith, by linarith⟩⟩
          have htw := htwo he hcu hu0 hmin hφc hφe hφL hpos ε hε hε32 w hwc hwh hw x₀ hx₀C₂
            hx₀u
          have hwx₀ : w x₀ = t₀ * g x₀ := by simp only [hW] at hW0; linarith
          have hux₀ : u x₀ ≤ 2 * T := by
            have h1 : t₀ * g x₀ ≤ T * 1 := mul_le_mul ht₀.2.le (hg1 x₀) (hg0 x₀) hT0.le
            have h2 : (1 - C₂ * ε) * u x₀ ≤ w x₀ := by nlinarith [htw.2]
            have h3 : (1 / 2) * u x₀ ≤ (1 - C₂ * ε) * u x₀ :=
              mul_le_mul_of_nonneg_right (by linarith) hx₀u.le
            linarith
          -- `x₀` is close to the free boundary of `u`
          have hδ : infDist x₀ (posSet u C)ᶜ < δ₁ := by
            by_contra hδ
            push Not at hδ
            have hr : ρ₀ ≤ infDist x₀ (posSet u C)ᶜ := (min_le_left _ _).trans hδ
            have hball : ball x₀ ρ₀ ⊆ posSet u C :=
              (ball_subset_ball hr).trans (ball_infDist_compl_subset _ _)
            have hcb : closedBall x₀ ρ₀ ⊆ C := closedBall_subset_cylinder he
              (by linarith [hx₀K.1, min_le_right δ₁ (1 / 40)])
              (by linarith [hx₀K.2, min_le_right δ₁ (1 / 40)])
            have := hnd C u x₀ ρ₀ hCo hcu hu0 hmin hρ₀0 hball hcb
            linarith
          have hDw := hgradw he hcu hu0 hmin hφc hφe hφL hpos ε hε hεg' w hwc hwh hw x₀ hx₀K.1
            (by linarith) ⟨hBC hx₀B, hx₀u⟩ hδ
          -- the gradient of `W`
          have hdw : DifferentiableAt ℝ w x₀ := (hwh x₀ hx₀O).1.differentiableAt (by norm_num)
          have hdg : DifferentiableAt ℝ g x₀ := hgs.differentiable (by simp) x₀
          have hDW : fderiv ℝ W x₀ = fderiv ℝ w x₀ - t₀ • fderiv ℝ g x₀ := by
            have : W = fun y ↦ w y - t₀ * g y := rfl
            rw [this]
            exact (hdw.hasFDerivAt.sub (hdg.hasFDerivAt.const_mul t₀)).fderiv
          have hnW : ‖fderiv ℝ W x₀‖ < 1 := by
            rw [hDW]
            have h1 : ‖t₀ • fderiv ℝ g x₀‖ ≤ T * Mg := by
              rw [norm_smul, Real.norm_of_nonneg ht₀.1]
              exact mul_le_mul ht₀.2.le (hDg x₀ hx₀B) (norm_nonneg _) hT0.le
            have h2 : C₃ * u x₀ ≤ C₃ * (2 * T) := mul_le_mul_of_nonneg_left hux₀ hC₃
            have h3 : T * (2 * C₃ + Mg) < c * ε := by
              have : c₄ ≤ c / (2 * (2 * C₃ + Mg + 1)) := min_le_right _ _
              rw [le_div_iff₀ (by positivity)] at this
              rw [hT]; nlinarith
            calc ‖fderiv ℝ w x₀ - t₀ • fderiv ℝ g x₀‖
                ≤ ‖fderiv ℝ w x₀‖ + ‖t₀ • fderiv ℝ g x₀‖ := norm_sub_le _ _
              _ < 1 := by nlinarith
          exact false_of_touch hvsub (hBU hx₀B) hcl' hOo hx₀O hWs
            (fun y hy ↦ hP y hy.1) hvz.symm hW0.symm (by rw [hΔW]; nlinarith [hΔg x₀ hx₀B hg₀])
            hnW

end EllipticBernoulli
