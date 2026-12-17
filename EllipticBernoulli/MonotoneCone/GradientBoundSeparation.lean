/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.MonotoneCone.GradientBoundBasic
public import EllipticBernoulli.Defs.Variational
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import EllipticBernoulli.MonotoneCone.Toolkit
import EllipticBernoulli.MonotoneCone.ToolkitMonotone
import EllipticBernoulli.Harmonic.BoundaryHarnackChain
import EllipticBernoulli.Harmonic.GradientEstimate
import EllipticBernoulli.Viscosity.Basic
import EllipticBernoulli.Viscosity.Harmonic
import EllipticBernoulli.Variational.OneSided
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Separation of the level sets near the top of the cylinder

Let `u` be a monotone local minimizer in the cylinder `C_L = cylinder e 1 L` whose positive phase
is the strict supergraph of `φ`, `|φ| ≤ L - 1`. With `v = u(· - ε e)`, this file proves
`v ≤ u - c₁ ε` in the top part of the cylinder (De Silva–Jerison (2011), Step 1 of the proof of
Theorem 1.3).

## Main results

* `HarmonicOnNhd.le_pow_mul_of_segment`: Harnack's inequality along a segment for a nonnegative
  harmonic function, with `n` steps of length `≤ ρ` and balls of radius `5 ρ`.
* `exists_separation`: for `0 < τ ≤ 1/4` there is `c₁ = c₁(d, L, τ) > 0` with
  `u(x - ε e) + c₁ ε ≤ u(x)` for `0 ≤ ε ≤ 1` and every `x` with `|x'| < 1 - τ` and height in
  `[L - 1 + τ, L - τ]`.

## Implementation notes

The proof follows the source: non-degeneracy gives `u ≥ b` at the top; on the vertical line below
`x` the level point `u = b/2` exists by the intermediate value theorem; above it the distance to
the zero phase is `≳ b` by the Lipschitz bound; Harnack's inequality for the harmonic function
`∂_e u ≥ 0` along the segment, and the mean value theorem, give `∂_e u ≥ c₁` on it.

## References

* D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
  (2011), no. 4, 538–555; arXiv:1009.4694.
-/

open Set Metric InnerProductSpace

public section

namespace EllipticBernoulli

variable {d : ℕ}

theorem dist_add_smul_add_smul {e : E d} (he : ‖e‖ = 1) (y : E d) (a b : ℝ) :
    dist (y + a • e) (y + b • e) = |a - b| := by
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, he, mul_one,
    Real.norm_eq_abs]

/-- **Harnack's inequality along a segment.** If `f ≥ 0` is harmonic in `V`, the closed balls of
radius `5 ρ` centred on the segment `{y + s e : 0 ≤ s ≤ ℓ}` lie in `V` and `ℓ ≤ n ρ`, then
`f(y + s₁ e) ≤ (6ᵈ)ⁿ f(y + s₂ e)` for `s₁, s₂ ∈ [0, ℓ]`. -/
theorem HarmonicOnNhd.le_pow_mul_of_segment {V : Set (E d)} {f : E d → ℝ}
    (hf : HarmonicOnNhd f V) (hf0 : ∀ z ∈ V, 0 ≤ f z) {e y : E d} (he : ‖e‖ = 1) {ℓ ρ : ℝ}
    (hρ : 0 < ρ) (hV : ∀ s ∈ Icc 0 ℓ, closedBall (y + s • e) (5 * ρ) ⊆ V) {n : ℕ}
    (hn : ℓ ≤ n * ρ) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc 0 ℓ) (hs₂ : s₂ ∈ Icc 0 ℓ) :
    f (y + s₁ • e) ≤ (6 ^ d) ^ n * f (y + s₂ • e) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · have hℓ : ℓ ≤ 0 := by simpa using hn
    have : s₁ = s₂ := by linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
    subst this; simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  set p : ℕ → E d := fun i ↦ y + (s₁ + ((i : ℝ) / n) * (s₂ - s₁)) • e with hp
  have hmem : ∀ i ≤ n, s₁ + ((i : ℝ) / n) * (s₂ - s₁) ∈ Icc 0 ℓ := by
    intro i hi
    set t : ℝ := (i : ℝ) / n
    have h0 : 0 ≤ t := by positivity
    have h1 : t ≤ 1 := by rw [div_le_one hnR]; exact_mod_cast hi
    have e1 := mul_nonneg h0 hs₂.1
    have e2 := mul_nonneg (sub_nonneg.2 h1) hs₁.1
    have e3 := mul_le_mul_of_nonneg_left hs₂.2 h0
    have e4 := mul_le_mul_of_nonneg_left hs₁.2 (sub_nonneg.2 h1)
    constructor <;> nlinarith
  have hstep : ∀ i < n, dist (p i) (p (i + 1)) < 4 * ρ := by
    intro i _
    simp only [hp]
    rw [dist_add_smul_add_smul he]
    have hcalc : s₁ + (i : ℝ) / n * (s₂ - s₁) - (s₁ + ((i + 1 : ℕ) : ℝ) / n * (s₂ - s₁)) =
        -((s₂ - s₁) / n) := by push_cast; field_simp; ring
    rw [hcalc, abs_neg, abs_div, abs_of_pos hnR, div_lt_iff₀ hnR]
    have : |s₂ - s₁| ≤ ℓ :=
      abs_sub_le_iff.2 ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩
    nlinarith
  have hball : ∀ i ≤ n, closedBall (p i) (5 * ρ) ⊆ V := fun i hi ↦ hV _ (hmem i hi)
  have h := (HarmonicOnNhd.le_pow_mul_of_chain hf hf0 hρ hstep hball).1
  have hp0 : p 0 = y + s₁ • e := by simp [hp]
  have hpn : p n = y + s₂ • e := by
    simp only [hp]; rw [div_self hnR.ne', one_mul, add_sub_cancel]
  rwa [hp0, hpn] at h

set_option maxHeartbeats 400000 in
-- one long elementary proof (many `linarith` calls in a large context)
/-- **Separation near the top** (De Silva–Jerison (2011), Step 1 of the proof of Theorem 1.3, in
the normalized setting with a supergraph positive phase). Let `d ≥ 2`, `L ≥ 2` and `0 < τ ≤ 1/4`.
There is `c₁ > 0` such that: if `u ≥ 0` is a continuous local minimizer in `C_L = cylinder e 1 L`,
non-decreasing along the unit vector `e`, and `{u > 0} ∩ C_L = {⟪x, e⟫ > φ x}` with `φ` constant
along `e` and `|φ| ≤ L - 1`, then `u(x - ε e) + c₁ ε ≤ u(x)` for `0 ≤ ε ≤ 1` and every `x` with
`|x - ⟪x, e⟫ e| < 1 - τ` and `L - 1 + τ ≤ ⟪x, e⟫ ≤ L - τ`. -/
theorem exists_separation (hd : 2 ≤ d) {L τ : ℝ} (hL : 2 ≤ L) (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ {u : E d → ℝ} {e : E d} {φ : E d → ℝ}, ‖e‖ = 1 →
      ContinuousOn u (cylinder e 1 L) → (∀ x ∈ cylinder e 1 L, 0 ≤ u x) →
      IsLocalEnergyMinimizer (cylinder e 1 L) (fun _ ↦ 1) u →
      (∀ x ∈ cylinder e 1 L, ∀ s : ℝ, 0 ≤ s → x + s • e ∈ cylinder e 1 L →
        u x ≤ u (x + s • e)) →
      (∀ x (s : ℝ), φ (x + s • e) = φ x) → (∀ x ∈ cylinder e 1 L, |φ x| ≤ L - 1) →
      (∀ x ∈ cylinder e 1 L, 0 < u x ↔ φ x < inner ℝ x e) →
      ∀ x : E d, ‖x - inner ℝ x e • e‖ < 1 - τ → L - 1 + τ ≤ inner ℝ x e →
        inner ℝ x e ≤ L - τ → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → u (x - ε • e) + c₁ * ε ≤ u x := by
  obtain ⟨cn, hcn, hnd⟩ := exists_mul_le_of_ball_subset_posSet hd
  obtain ⟨K, hK, hlip⟩ := exists_le_mul_dist_of_eq_zero (d := d) (by omega)
  set b : ℝ := cn * (τ / 2) with hb
  have hb0 : 0 < b := by positivity
  set r₀ : ℝ := min (τ / 20) (b / (2 * (K + 1))) with hr₀
  have hr₀0 : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hr₀τ : r₀ ≤ τ / 20 := min_le_left _ _
  have hr₀b : r₀ ≤ b / (2 * (K + 1)) := min_le_right _ _
  set ρ : ℝ := r₀ / 6 with hρ
  have hρ0 : 0 < ρ := by positivity
  set N : ℕ := ⌈2 * L / ρ⌉₊ with hN
  set H : ℝ := ((6 : ℝ) ^ d) ^ N with hH
  have hH1 : 1 ≤ H := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hL0 : 0 < L := by linarith
  refine ⟨b / (4 * L) / H, by positivity, ?_⟩
  intro u e φ he hcu hu0 hmin hmono hφe hφL hpos x hx' hxl hxu ε hε0 hε1
  set C := cylinder e 1 L with hCdef
  have hCo : IsOpen C := isOpen_cylinder e 1 L
  have hvisc : IsViscSolution C (fun _ ↦ 1) u :=
    IsLocalEnergyMinimizer.isViscSolution hCo continuousOn_const (fun _ _ ↦ zero_le_one) hcu hu0
      hmin
  have hHarm : HarmonicOnNhd u (posSet u C) := IsViscSolution.harmonicOnNhd_posSet hCo hvisc
  have hPo : IsOpen (posSet u C) := isOpen_posSet hCo hcu
  set h := inner ℝ x e with hh
  have hhabs : |h| = h := abs_of_pos (by linarith)
  -- Step 1: non-degeneracy at `x`
  have hballx : closedBall x (τ / 2) ⊆ C :=
    closedBall_subset_cylinder he (by linarith) (by rw [hhabs]; linarith)
  have hxC : x ∈ C := hballx (mem_closedBall_self (by positivity))
  have hposball : ball x (τ / 2) ⊆ posSet u C := by
    intro y hy
    have hyC : y ∈ C := hballx (ball_subset_closedBall hy)
    refine ⟨hyC, (hpos y hyC).2 ?_⟩
    have h1 := abs_inner_sub_le he y x
    have h2 := (abs_le.1 (hφL y hyC)).2
    rw [mem_ball] at hy
    have h3 := (abs_le.1 h1).1
    linarith
  have hub : b ≤ u x := hnd C u x (τ / 2) hCo hcu hu0 hmin (by positivity) hposball hballx
  -- Step 2: the level point `u = b / 2` below `x`
  set T : ℝ := h - φ x with hT
  have hφx := abs_le.1 (hφL x hxC)
  have hT0 : 0 < T := by linarith
  have hTL : T ≤ 2 * L := by linarith
  have hline : ∀ t : ℝ, h - t ∈ Icc (φ x) h → x + (-t) • e ∈ C := by
    intro t ht
    refine add_smul_mem_cylinder he hxC ?_
    rw [← sub_eq_add_neg, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have hzero : u (x + (-T) • e) = 0 := by
    have hmemC := hline T ⟨by linarith, by linarith⟩
    have hnot : ¬ 0 < u (x + (-T) • e) := by
      rw [hpos _ hmemC, hφe, inner_add_smul_self he, not_lt]
      linarith [hT]
    exact le_antisymm (not_lt.1 hnot) (hu0 _ hmemC)
  have hcont : ContinuousOn (fun t : ℝ ↦ u (x + (-t) • e)) (Icc 0 T) :=
    hcu.comp (by fun_prop) fun t ht ↦ hline t ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨t₀, ht₀, hut₀⟩ := intermediate_value_Icc' hT0.le hcont
    (show b / 2 ∈ Icc (u (x + (-T) • e)) (u (x + (-0) • e)) by
      rw [hzero, neg_zero, zero_smul, add_zero]; constructor <;> linarith)
  simp only at hut₀
  set y₀ : E d := x + (-t₀) • e with hy₀
  have hxy : ∀ s : ℝ, y₀ + s • e = x + (-(t₀ - s)) • e := by
    intro s; rw [hy₀, add_assoc, ← add_smul]; congr 2; ring
  -- the segment `[y₀, x]`
  have hsegC : ∀ s ∈ Icc 0 t₀, y₀ + s • e ∈ C := fun s hs ↦ by
    rw [hxy]; exact hline _ ⟨by linarith [hs.1, ht₀.2], by linarith [hs.2]⟩
  have hy₀C : y₀ ∈ C := by simpa using hsegC 0 ⟨le_rfl, ht₀.1⟩
  have hsegu : ∀ s ∈ Icc 0 t₀, b / 2 ≤ u (y₀ + s • e) := fun s hs ↦
    hut₀ ▸ hmono y₀ hy₀C s hs.1 (hsegC s hs)
  have hseg' : ∀ s ∈ Icc 0 t₀, ‖y₀ + s • e - inner ℝ (y₀ + s • e) e • e‖ < 1 - τ := by
    intro s _; rw [hxy, sub_inner_smul_add_smul he]; exact hx'
  have hsegh : ∀ s ∈ Icc 0 t₀, |inner ℝ (y₀ + s • e) e| ≤ L - τ := by
    intro s hs; rw [hxy, inner_add_smul_self he, abs_le]
    constructor <;> linarith [hs.1, hs.2, ht₀.2]
  -- balls of radius `r₀` around the segment lie in the positive phase
  have hball : ∀ s ∈ Icc 0 t₀, ball (y₀ + s • e) r₀ ⊆ posSet u C := by
    intro s hs z hz
    set y := y₀ + s • e
    rw [mem_ball] at hz
    have hzC : z ∈ C :=
      closedBall_subset_cylinder he (ρ := r₀) (by linarith [hseg' s hs])
        (by linarith [hsegh s hs]) (mem_closedBall.2 hz.le)
    refine ⟨hzC, ?_⟩
    by_contra hz0
    have hz0' : u z = 0 := le_antisymm (not_lt.1 hz0) (hu0 z hzC)
    have hyz : dist y z < r₀ := by rwa [dist_comm]
    have hzl := norm_sub_inner_smul_le_add he y z
    have hzh := abs_inner_sub_le he z y
    have hzh' : |inner ℝ z e| ≤ |inner ℝ y e| + dist z y := by
      have := abs_add_le (inner ℝ y e) (inner ℝ z e - inner ℝ y e)
      rw [add_sub_cancel] at this; linarith
    have hB : closedBall z (8 * dist y z) ⊆ C :=
      closedBall_subset_cylinder he (by rw [dist_comm] at hyz ⊢; linarith [hseg' s hs])
        (by rw [dist_comm] at hyz ⊢; linarith [hsegh s hs])
    have hle := hlip C u y z hCo hcu hu0 hmin hz0' hB
    have h1 : K * dist y z ≤ (K + 1) * dist y z := by nlinarith [dist_nonneg (x := y) (y := z)]
    have h2 : (K + 1) * dist y z < (K + 1) * r₀ := mul_lt_mul_of_pos_left hyz (by linarith)
    have h3 : (K + 1) * r₀ ≤ b / 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K + 1))] at hr₀b
      nlinarith
    linarith [hsegu s hs]
  -- `∂_e u` is harmonic and nonnegative in the positive phase
  have hdiff : ∀ z ∈ posSet u C, DifferentiableAt ℝ u z := fun z hz ↦
    (hHarm z hz).1.differentiableAt (by norm_num)
  have hf : HarmonicOnNhd (fun z ↦ fderiv ℝ u z e) (posSet u C) :=
    HarmonicOnNhd.fderiv_apply hPo hHarm e
  have hf0 : ∀ z ∈ posSet u C, 0 ≤ fderiv ℝ u z e := fun z hz ↦
    fderiv_apply_nonneg_of_monotone hCo hmono hz.1 (hdiff z hz)
  have hclosed : ∀ s ∈ Icc 0 t₀, closedBall (y₀ + s • e) (5 * ρ) ⊆ posSet u C := fun s hs ↦
    (closedBall_subset_ball (by rw [hρ]; linarith)).trans (hball s hs)
  have hNρ : t₀ ≤ N * ρ := by
    have h1 : 2 * L / ρ ≤ N := Nat.le_ceil _
    rw [div_le_iff₀ hρ0] at h1; linarith [ht₀.2]
  have hharn : ∀ s₁ ∈ Icc 0 t₀, ∀ s₂ ∈ Icc 0 t₀,
      fderiv ℝ u (y₀ + s₁ • e) e ≤ H * fderiv ℝ u (y₀ + s₂ • e) e := fun s₁ hs₁ s₂ hs₂ ↦
    HarmonicOnNhd.le_pow_mul_of_segment hf hf0 he hρ0 hclosed hNρ hs₁ hs₂
  have hderiv : ∀ s ∈ Icc 0 t₀,
      HasDerivAt (fun t : ℝ ↦ u (y₀ + t • e)) (fderiv ℝ u (y₀ + s • e) e) s := fun s hs ↦
    hasDerivAt_fderiv_apply_line (hdiff _ (hball s hs (mem_ball_self hr₀0)))
  have hxeq : y₀ + t₀ • e = x := by rw [hxy]; simp
  -- `t₀ > 0` and the mean value theorem on the whole segment
  have ht₀0 : 0 < t₀ := by
    rcases ht₀.1.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have hyx : y₀ = x := by rw [hy₀, ← h']; simp
      rw [hyx] at hut₀; linarith
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ u (y₀ + t • e))
    (fun s ↦ fderiv ℝ u (y₀ + s • e) e) ht₀0
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hderiv s (Ioo_subset_Icc_self hs))
  simp only [zero_smul, add_zero, sub_zero, hxeq] at hξeq
  have hy₀u : u y₀ = b / 2 := hut₀
  have hξlow : b / (4 * L) ≤ fderiv ℝ u (y₀ + ξ • e) e := by
    rw [hξeq, hy₀u, le_div_iff₀ ht₀0]
    have : b / (4 * L) * t₀ ≤ b / (4 * L) * (2 * L) :=
      mul_le_mul_of_nonneg_left (by linarith [ht₀.2]) (by positivity)
    have e2 : b / (4 * L) * (2 * L) = b / 2 := by field_simp; ring
    linarith
  have hlow : ∀ s ∈ Icc 0 t₀, b / (4 * L) / H ≤ fderiv ℝ u (y₀ + s • e) e := by
    intro s hs
    rw [div_le_iff₀ (by positivity)]
    exact (hξlow.trans (hharn ξ (Ioo_subset_Icc_self hξ) s hs)).trans_eq (mul_comm _ _)
  -- conclusion
  have hc₁ : b / (4 * L) / H ≤ b / 8 := by
    rw [div_le_iff₀ (by positivity)]
    have : b / (4 * L) ≤ b / 8 := div_le_div_of_nonneg_left hb0.le (by norm_num) (by linarith)
    nlinarith [div_nonneg hb0.le (by positivity : (0 : ℝ) ≤ 4 * L)]
  have hxε : x - ε • e = y₀ + (t₀ - ε) • e := by
    rw [hxy, sub_eq_add_neg, ← neg_smul]; congr 2; ring
  rcases le_or_gt ε t₀ with hεt | hεt
  · rcases hε0.lt_or_eq with hεpos | rfl
    · obtain ⟨η, hη, hηeq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ u (y₀ + t • e))
        (fun s ↦ fderiv ℝ u (y₀ + s • e) e) (show t₀ - ε < t₀ by linarith)
        (fun s hs ↦ (hderiv s ⟨by linarith [hs.1], hs.2⟩).continuousAt.continuousWithinAt)
        (fun s hs ↦ hderiv s ⟨by linarith [hs.1], hs.2.le⟩)
      simp only [hxeq, sub_sub_cancel] at hηeq
      have hη' := hlow η ⟨by linarith [hη.1], hη.2.le⟩
      rw [hηeq, le_div_iff₀ hεpos] at hη'
      rw [hxε]; linarith
    · simp
  · have hxεC : x - ε • e ∈ C := by
      rw [sub_eq_add_neg, ← neg_smul]
      refine add_smul_mem_cylinder he hxC ?_
      rw [← sub_eq_add_neg, abs_lt]; constructor <;> linarith
    have hy₀eq : x - ε • e + (ε - t₀) • e = y₀ := by
      rw [hxε, add_assoc, ← add_smul, show t₀ - ε + (ε - t₀) = 0 by ring, zero_smul, add_zero]
    have hmon := hmono (x - ε • e) hxεC (ε - t₀) (by linarith) (hy₀eq ▸ hy₀C)
    rw [hy₀eq, hy₀u] at hmon
    have : b / (4 * L) / H * ε ≤ b / 8 := by
      calc b / (4 * L) / H * ε ≤ b / (4 * L) / H * 1 :=
            mul_le_mul_of_nonneg_left hε1 (by positivity)
        _ ≤ b / 8 := by rw [mul_one]; exact hc₁
    linarith

end EllipticBernoulli
