/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.MonotoneCone.GradientBoundCollar
public import EllipticBernoulli.MonotoneCone.GradientBoundBasic
public import EllipticBernoulli.Defs.Variational
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import EllipticBernoulli.Defs.Viscosity
import EllipticBernoulli.Harmonic.Basic
import EllipticBernoulli.Harmonic.StrongMax
import EllipticBernoulli.MonotoneCone.GradientBoundChain
import EllipticBernoulli.Viscosity.Basic
import EllipticBernoulli.Viscosity.Harmonic
import EllipticBernoulli.Variational.OneSided
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convex.Segment

/-!
# Strict inequalities for the comparison function, and localization of test functions

* `isPreconnected_supergraph`: the part of a cylinder above the graph of a function constant
  along the axis and bounded by `H₀ < H` is preconnected (go up vertically, then across).
* `comparison_pos`: in the normalized setting, `w > u(· - ε e)` above the graph of `φ + ε` and
  `w > 0` above the graph of `φ`, in `B = cylinder e (9/10) (L - 1/2)` (strong maximum principle;
  De Silva–Jerison (2011), Step 2a of the proof of Theorem 1.3).
* `exists_contDiff_eventuallyEq`: a function smooth near a point agrees near it with a globally
  smooth function (viscosity tests in EBF use globally smooth test functions).

## References

* D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
  (2011), no. 4, 538–555; arXiv:1009.4694.
-/

open Set Metric Filter Topology InnerProductSpace
open scoped ContDiff Laplacian Gradient

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- **Localization of test functions.** A function that is `C^∞` on an open neighbourhood of `x₀`
agrees near `x₀` with a globally `C^∞` function. -/
theorem exists_contDiff_eventuallyEq {O : Set (E d)} (hO : IsOpen O) {x₀ : E d} (hx₀ : x₀ ∈ O)
    {W : E d → ℝ} (hW : ContDiffOn ℝ ∞ W O) :
    ∃ ψ : E d → ℝ, ContDiff ℝ ∞ ψ ∧ ψ =ᶠ[𝓝 x₀] W := by
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO x₀ hx₀
  let χ : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun y ↦ χ y * W y, ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
    by_cases hy : y ∈ ball x₀ r
    · exact χ.contDiff.contDiffAt.mul (hW.contDiffAt (hO.mem_nhds (hrO hy)))
    · have hfar : ∀ᶠ z in 𝓝 y, χ z * W z = 0 := by
        have hcl : (closedBall x₀ (r / 2))ᶜ ∈ 𝓝 y :=
          isClosed_closedBall.isOpen_compl.mem_nhds fun h ↦ hy
            (closedBall_subset_ball (by linarith) h)
        filter_upwards [hcl] with z hz
        rw [show χ z = 0 from χ.zero_of_le_dist (by
          rw [mem_compl_iff, mem_closedBall, not_le] at hz; exact hz.le), zero_mul]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hfar
  · filter_upwards [ball_mem_nhds x₀ (show 0 < r / 4 by positivity)] with z hz
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz), one_mul]

private theorem convex_comb_lt {s a b c : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha : a < b)
    (hc : c < b) : a + s * (c - a) < b := by
  have h1 : (1 - s) * a ≤ (1 - s) * b := mul_le_mul_of_nonneg_left ha.le (by linarith)
  rcases hs0.lt_or_eq with h | h
  · have h2 : s * c < s * b := mul_lt_mul_of_pos_left hc h
    nlinarith
  · subst h; linarith

/-- **Supergraph domains in a cylinder are preconnected.** -/
theorem isPreconnected_supergraph {e : E d} (he : ‖e‖ = 1) {r H H₀ : ℝ} (hH : H₀ < H)
    {ψ : E d → ℝ} (hψe : ∀ x (s : ℝ), ψ (x + s • e) = ψ x)
    (hψ : ∀ x ∈ cylinder e r H, ψ x < H₀) (hH₀ : -H < H₀) :
    IsPreconnected {x ∈ cylinder e r H | ψ x < inner ℝ x e} := by
  set S := {x ∈ cylinder e r H | ψ x < inner ℝ x e}
  set H₁ : ℝ := (H₀ + H) / 2 with hH₁
  set xs : E d := H₁ • e with hxs
  have hxs' : xs - inner ℝ xs e • e = 0 := smul_sub_inner_smul_self he _
  have hxsh : inner ℝ xs e = H₁ := inner_smul_self_left he _
  refine isPreconnected_of_forall xs fun y hy ↦ ?_
  set yt : E d := y + (H₁ - inner ℝ y e) • e with hyt
  have hyt' : yt - inner ℝ yt e • e = y - inner ℝ y e • e := sub_inner_smul_add_smul he _ _
  have hyth : inner ℝ yt e = H₁ := by rw [hyt, inner_add_smul_self he]; ring
  have hyl := hy.1.1
  have hyh := abs_lt.1 hy.1.2
  have hψy := hψ y hy.1
  refine ⟨segment ℝ y yt ∪ segment ℝ yt xs, ?_, ?_, ?_, ?_⟩
  · rintro z (hz | hz)
    · obtain ⟨s, hs, rfl⟩ := (segment_eq_image' ℝ y yt).symm ▸ hz |> fun h ↦ h
      have hz' : y + s • (yt - y) = y + (s * (H₁ - inner ℝ y e)) • e := by
        rw [hyt, add_sub_cancel_left, smul_smul]
      change y + s • (yt - y) ∈ S
      rw [hz']
      have hzh : inner ℝ (y + (s * (H₁ - inner ℝ y e)) • e) e =
          inner ℝ y e + s * (H₁ - inner ℝ y e) := inner_add_smul_self he _ _
      set a := inner ℝ y e
      have hs0 := hs.1
      have hs1 := hs.2
      have hψH : ψ y < H₁ := by linarith
      have hm : 0 < min (a - ψ y) (H₁ - ψ y) := lt_min (by linarith [hy.2]) (by linarith)
      have hlow : min (a - ψ y) (H₁ - ψ y) ≤ a + s * (H₁ - a) - ψ y := by
        have h1 : (1 - s) * min (a - ψ y) (H₁ - ψ y) ≤ (1 - s) * (a - ψ y) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
        have h2 : s * min (a - ψ y) (H₁ - ψ y) ≤ s * (H₁ - ψ y) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hs0
        nlinarith
      have hup : a + s * (H₁ - a) < H :=
        convex_comb_lt hs0 hs1 hyh.2 (by linarith)
      have hdn : -H < a + s * (H₁ - a) := by
        have := convex_comb_lt hs0 hs1 (a := -a) (c := -H₁) (b := H) (by linarith [hyh.1])
          (by linarith)
        linarith
      refine ⟨⟨by rw [sub_inner_smul_add_smul he]; exact hyl, ?_⟩, ?_⟩
      · rw [hzh, abs_lt]; exact ⟨hdn, hup⟩
      · rw [hψe, hzh]; linarith
    · obtain ⟨s, hs, rfl⟩ := (segment_eq_image' ℝ yt xs).symm ▸ hz |> fun h ↦ h
      have hzh : inner ℝ (yt + s • (xs - yt)) e = H₁ := by
        rw [inner_add_left, inner_smul_left, inner_sub_left, hyth, hxsh]; simp
      have hzl : yt + s • (xs - yt) - inner ℝ (yt + s • (xs - yt)) e • e =
          (1 - s) • (y - inner ℝ y e • e) := by
        rw [hzh]
        have h1 : yt - H₁ • e = y - inner ℝ y e • e := by rw [← hyth]; exact hyt'
        have h2 : xs - H₁ • e = 0 := by rw [hxs, sub_self]
        calc yt + s • (xs - yt) - H₁ • e = (1 - s) • (yt - H₁ • e) + s • (xs - H₁ • e) := by
              module
          _ = (1 - s) • (y - inner ℝ y e • e) := by rw [h1, h2, smul_zero, add_zero]
      have hzC : yt + s • (xs - yt) ∈ cylinder e r H := by
        refine ⟨?_, by rw [hzh, abs_lt]; constructor <;> linarith⟩
        rw [hzl, norm_smul, Real.norm_of_nonneg (by linarith [hs.2])]
        calc (1 - s) * ‖y - inner ℝ y e • e‖ ≤ 1 * ‖y - inner ℝ y e • e‖ :=
              mul_le_mul_of_nonneg_right (by linarith [hs.1]) (norm_nonneg _)
          _ < r := by rw [one_mul]; exact hyl
      change yt + s • (xs - yt) ∈ S
      exact ⟨hzC, by rw [hzh]; linarith [hψ _ hzC]⟩
  · exact Or.inr (right_mem_segment ℝ yt xs)
  · exact Or.inl (left_mem_segment ℝ y yt)
  · exact IsPreconnected.union yt (right_mem_segment ℝ y yt) (left_mem_segment ℝ yt xs)
      (convex_segment y yt).isPreconnected (convex_segment yt xs).isPreconnected

theorem isOpen_supergraph {e : E d} {B : Set (E d)} (hB : IsOpen B) {ψ : E d → ℝ}
    (hψ : ContinuousOn ψ B) : IsOpen {x ∈ B | ψ x < inner ℝ x e} := by
  have hc : ContinuousOn (fun x ↦ inner ℝ x e - ψ x) B :=
    (continuous_id.inner continuous_const).continuousOn.sub hψ
  have := hc.isOpen_inter_preimage (t := Ioi (0 : ℝ)) hB isOpen_Ioi
  convert this using 1
  ext x; simp [sub_pos]

/-- **Strict inequalities for the comparison function** (strong maximum principle). In the
normalized setting, with `w` as produced by `exists_comparison_function`: `u(x - ε e) < w(x)` at
points of `B = cylinder e (9/10) (L - 1/2)` above the graph of `φ + ε`, and `0 < w` above the
graph of `φ`. -/
theorem comparison_pos {L : ℝ} (hL : 2 ≤ L) {c₁ : ℝ} (hc₁ : 0 < c₁) {u : E d → ℝ} {e : E d}
    {φ : E d → ℝ} (he : ‖e‖ = 1) (hcu : ContinuousOn u (cylinder e 1 L))
    (hu0 : ∀ x ∈ cylinder e 1 L, 0 ≤ u x)
    (hmin : IsLocalEnergyMinimizer (cylinder e 1 L) (fun _ ↦ 1) u)
    (hφc : ContinuousOn φ (cylinder e 1 L)) (hφe : ∀ x (s : ℝ), φ (x + s • e) = φ x)
    (hφL : ∀ x ∈ cylinder e 1 L, |φ x| ≤ L - 1)
    (hpos : ∀ x ∈ cylinder e 1 L, 0 < u x ↔ φ x < inner ℝ x e) {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 8) {w : E d → ℝ}
    (hwh : HarmonicOnNhd w {x ∈ cylinder e (9 / 10) (L - 1 / 2) | 0 < u x})
    (hw : ∀ x ∈ cylinder e (19 / 20) (L - 1 / 4),
      u (x - ε • e) + c₁ * ε * collarProfile e (L - 3 / 4) x ≤ w x ∧
      w x ≤ u x - c₁ * ε * collarProfile e (L - 3 / 4) x) :
    (∀ x ∈ cylinder e (9 / 10) (L - 1 / 2), φ x + ε < inner ℝ x e → u (x - ε • e) < w x) ∧
      ∀ x ∈ cylinder e (9 / 10) (L - 1 / 2), φ x < inner ℝ x e → 0 < w x := by
  set C := cylinder e 1 L with hC
  set B := cylinder e (9 / 10) (L - 1 / 2) with hB
  have hCo : IsOpen C := isOpen_cylinder e 1 L
  have hBo : IsOpen B := isOpen_cylinder e _ _
  have hvisc : IsViscSolution C (fun _ ↦ 1) u :=
    IsLocalEnergyMinimizer.isViscSolution hCo continuousOn_const (fun _ _ ↦ zero_le_one) hcu hu0
      hmin
  have hHarm : HarmonicOnNhd u (posSet u C) := IsViscSolution.harmonicOnNhd_posSet hCo hvisc
  have hBC : B ⊆ C := fun z hz ↦ ⟨hz.1.trans (by norm_num), hz.2.trans (by linarith)⟩
  have hBU : B ⊆ cylinder e (19 / 20) (L - 1 / 4) := fun z hz ↦
    ⟨hz.1.trans (by norm_num), hz.2.trans (by linarith)⟩
  have hshift : ∀ z ∈ B, z - ε • e ∈ C := by
    intro z hz
    rw [sub_eq_add_neg, ← neg_smul]
    refine add_smul_mem_cylinder he (hBC hz) ?_
    have := abs_lt.1 hz.2
    rw [abs_lt]; constructor <;> linarith
  -- the reference point
  set x₁ : E d := (L - 5 / 8) • e with hx₁
  have hx₁h : inner ℝ x₁ e = L - 5 / 8 := inner_smul_self_left he _
  have hx₁B : x₁ ∈ B := ⟨by rw [hx₁, smul_sub_inner_smul_self he]; norm_num,
    by rw [hx₁h, abs_of_pos (by linarith)]; linarith⟩
  have hφx₁ := (abs_le.1 (hφL x₁ (hBC hx₁B))).2
  have hζ₁ : 0 < collarProfile e (L - 3 / 4) x₁ := collarProfile_pos (by rw [hx₁h]; linarith)
  have hgap : ∀ z ∈ B, c₁ * ε * collarProfile e (L - 3 / 4) z ≤ w z - u (z - ε • e) := fun z hz ↦
    by linarith [(hw z (hBU hz)).1]
  have hgap0 : ∀ z, 0 ≤ c₁ * ε * collarProfile e (L - 3 / 4) z := fun z ↦
    mul_nonneg (by positivity) (collarProfile_nonneg e _ z)
  have hφB : ∀ z ∈ B, |φ z| ≤ L - 1 := fun z hz ↦ hφL z (hBC hz)
  constructor
  · set Ω := {x ∈ B | (fun y ↦ φ y + ε) x < inner ℝ x e} with hΩ
    have hΩo : IsOpen Ω := isOpen_supergraph hBo ((hφc.mono hBC).add continuousOn_const)
    have hΩc : IsPreconnected Ω := isPreconnected_supergraph he (H₀ := L - 1 + ε + 1 / 100)
      (by linarith) (fun x s ↦ by rw [hφe]) (fun x hx ↦ by
        linarith [(abs_le.1 (hφB x hx)).2]) (by linarith)
    have hf : HarmonicOnNhd (fun z ↦ w z - u (z - ε • e)) Ω := by
      intro z hz
      have hzu : 0 < u z := (hpos z (hBC hz.1)).2 (by linarith [hz.2])
      have h1 : HarmonicAt w z := hwh z ⟨hz.1, hzu⟩
      have hmem : -(ε • e) + (1 : ℝ) • z ∈ posSet u C := by
        rw [one_smul, neg_add_eq_sub]
        refine ⟨hshift z hz.1, (hpos _ (hshift z hz.1)).2 ?_⟩
        rw [sub_eq_add_neg, ← neg_smul, hφe, inner_add_smul_self he]
        linarith [hz.2]
      have h2 := HarmonicAt.comp_add_smul (hHarm _ hmem)
      have hfun : (fun y ↦ u (-(ε • e) + (1 : ℝ) • y)) = fun y ↦ u (y - ε • e) := by
        funext y; rw [one_smul, neg_add_eq_sub]
      rw [hfun] at h2
      exact h1.sub h2
    have hx₁Ω : x₁ ∈ Ω := ⟨hx₁B, by rw [hx₁h]; linarith⟩
    have hpos' := HarmonicOnNhd.pos_of_nonneg hΩo hΩc hf
      (fun z hz ↦ (hgap0 z).trans (hgap z hz.1)) hx₁Ω
      (ne_of_gt (lt_of_lt_of_le (by positivity) (hgap x₁ hx₁B)))
    intro x hx hxφ
    have := hpos' x ⟨hx, hxφ⟩
    linarith
  · set Ω := {x ∈ B | φ x < inner ℝ x e} with hΩ
    have hΩo : IsOpen Ω := isOpen_supergraph hBo (hφc.mono hBC)
    have hΩc : IsPreconnected Ω := isPreconnected_supergraph he (H₀ := L - 1 + 1 / 100)
      (by linarith) hφe (fun x hx ↦ by linarith [(abs_le.1 (hφB x hx)).2]) (by linarith)
    have hf : HarmonicOnNhd w Ω := fun z hz ↦ hwh z ⟨hz.1, (hpos z (hBC hz.1)).2 hz.2⟩
    have hw0 : ∀ z ∈ Ω, 0 ≤ w z := fun z hz ↦ by
      have := hgap z hz.1
      linarith [hu0 _ (hshift z hz.1), hgap0 z]
    have hx₁Ω : x₁ ∈ Ω := ⟨hx₁B, by rw [hx₁h]; linarith⟩
    have hwx₁ : 0 < w x₁ := by
      have := hgap x₁ hx₁B
      have := hu0 _ (hshift x₁ hx₁B)
      nlinarith [mul_pos (mul_pos hc₁ hε) hζ₁]
    exact fun x hx hxφ ↦ HarmonicOnNhd.pos_of_nonneg hΩo hΩc hf hw0 hx₁Ω hwx₁.ne' x ⟨hx, hxφ⟩

end EllipticBernoulli

namespace EllipticBernoulli

variable {d : ℕ}

/-- **A strict supersolution cannot touch a viscosity subsolution from above at a free-boundary
point.** If `v` is a viscosity subsolution (`Q ≡ 1`) in `U`, `x₀ ∈ U ∩ closure {v > 0}`,
`v(x₀) = 0`, and `W` is `C^∞` near `x₀` with `v ≤ W⁺` near `x₀`, `W(x₀) = 0`, `ΔW(x₀) < 0` and
`|DW(x₀)| < 1`, we have a contradiction. -/
theorem false_of_touch {U : Set (E d)} {v W : E d → ℝ} (hv : IsViscSub U (fun _ ↦ 1) v)
    {x₀ : E d} (hx₀U : x₀ ∈ U) (hx₀cl : x₀ ∈ closure (posSet v U)) {O : Set (E d)}
    (hO : IsOpen O) (hx₀O : x₀ ∈ O) (hWs : ContDiffOn ℝ ∞ W O)
    (hle : ∀ x ∈ O, v x ≤ max (W x) 0) (hv0 : v x₀ = 0) (hW0 : W x₀ = 0)
    (hΔ : Δ W x₀ < 0) (hgrad : ‖fderiv ℝ W x₀‖ < 1) : False := by
  obtain ⟨ψ, hψs, hψW⟩ := exists_contDiff_eventuallyEq hO hx₀O hWs
  have htouch : TouchesAbove (fun y ↦ max (ψ y) 0) v (closure (posSet v U) ∩ U) x₀ := by
    refine ⟨⟨hx₀cl, hx₀U⟩, by simp [hψW.eq_of_nhds, hW0, hv0], ?_⟩
    refine nhdsWithin_le_nhds ?_
    filter_upwards [hψW, hO.mem_nhds hx₀O] with y hy hyO
    rw [hy]; exact hle y hyO
  rcases hv.2.2 ψ hψs x₀ htouch with h | ⟨-, h⟩
  · rw [(laplacian_congr_nhds hψW).eq_of_nhds] at h; linarith
  · rw [gradient, LinearIsometryEquiv.norm_map, hψW.fderiv_eq] at h; linarith

end EllipticBernoulli
