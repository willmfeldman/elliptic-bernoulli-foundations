/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Basic.Setting
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import EllipticBernoulli.Viscosity.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Robin identity at points of a level set where `|∇F| = 1`

Let `F` be `C²` near `p`, `F(p) = 0`, and `|∇F| = 1` on `{F = 0}` near `p`. Put `n = ∇F(p)` and
`κ = D²F(p)(n, n)`. Then `D²F(p) n = κ n`, i.e. `∂_n ∂_a F(p) = κ ∂_a F(p)` for every `a`
(`fderiv_fderiv_gradient_apply`). This is the classical identity `∂_ν |∇u| = H |∇u|`-type
computation on a free boundary with constant gradient; the proof here avoids the implicit-function
theorem: the points `p + t τ + s(t) n` of `{F = 0}` are produced by the intermediate value
theorem, with `s(t) = o(t)`, and `∂_n F` attains its maximum `1` on `{F = 0}` at `p`
(`fderiv_apply_eq_zero_of_le_on_levelSet`).

`exists_ball_subset_pos` gives interior tangent balls `B_s(p + s n) ⊆ {F > 0}` (Taylor's formula),
as needed for the Hopf lemma.
-/

open Set Filter Topology Metric InnerProductSpace
open scoped Gradient ContDiff RealInnerProductSpace

public section

namespace EllipticBernoulli

variable {d : ℕ}

private theorem apply_le_zero_of_le_on_levelSet {F φ : E d → ℝ} {p n τ : E d} {r : ℝ}
    {φ' : E d →L[ℝ] ℝ} (hr : 0 < r) (hn : ‖n‖ = 1) (hτ : ⟪n, τ⟫ = 0)
    (hFc : ContinuousOn F (ball p r)) (hF : HasFDerivAt F (innerSL ℝ n) p) (hFp : F p = 0)
    (hφ : HasFDerivAt φ φ' p) (hmax : ∀ z ∈ ball p r, F z = 0 → φ z ≤ φ p) : φ' τ ≤ 0 := by
  by_contra hc
  push Not at hc
  set c := φ' τ with hcdef
  set K := ‖τ‖ + 1 with hKdef
  have hK : 0 < K := by positivity
  set η := min 1 (c / (4 * (‖φ'‖ + 1))) with hηdef
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηφ : η * ‖φ'‖ ≤ c / 4 := by
    have h1 : η ≤ c / (4 * (‖φ'‖ + 1)) := min_le_right _ _
    have h2 : η * ‖φ'‖ ≤ η * (‖φ'‖ + 1) := by nlinarith [norm_nonneg φ']
    calc η * ‖φ'‖ ≤ η * (‖φ'‖ + 1) := h2
      _ ≤ c / (4 * (‖φ'‖ + 1)) * (‖φ'‖ + 1) := by gcongr
      _ = c / 4 := by field_simp
  have hF' := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hF).def (show 0 < η / (2 * K) by positivity)
  have hφ'' := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hφ).def (show 0 < c / (4 * K) by positivity)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.1 hF'
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.1 hφ''
  set δ := min r (min δ₁ δ₂) with hδdef
  have hδ : 0 < δ := lt_min hr (lt_min hδ₁ hδ₂)
  set t := δ / (2 * K) with htdef
  have ht : 0 < t := by positivity
  have htK : t * K = δ / 2 := by rw [htdef]; field_simp
  have hnormle : ∀ s : ℝ, |s| ≤ η * t → ‖t • τ + s • n‖ ≤ t * K := by
    intro s hs
    calc ‖t • τ + s • n‖ ≤ ‖t • τ‖ + ‖s • n‖ := norm_add_le _ _
      _ = t * ‖τ‖ + |s| := by
          rw [norm_smul, norm_smul, hn, Real.norm_of_nonneg ht.le, Real.norm_eq_abs, mul_one]
      _ ≤ t * ‖τ‖ + η * t := by linarith
      _ ≤ t * K := by rw [hKdef]; nlinarith
  have hnorm : ∀ s : ℝ, |s| ≤ η * t → ‖t • τ + s • n‖ < δ := fun s hs ↦
    (hnormle s hs).trans_lt (by rw [htK]; linarith)
  have hinner : ∀ s : ℝ, ⟪n, t • τ + s • n⟫ = s := by
    intro s
    rw [inner_add_right, inner_smul_right, inner_smul_right, hτ, real_inner_self_eq_norm_sq, hn]
    ring
  have hball : ∀ s : ℝ, |s| ≤ η * t → p + (t • τ + s • n) ∈ ball p r := by
    intro s hs
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (hnorm s hs).trans_le (min_le_left _ _)
  have hFs : ∀ s : ℝ, |s| ≤ η * t → |F (p + (t • τ + s • n)) - s| ≤ η * t / 2 := by
    intro s hs
    have hd : dist (t • τ + s • n) 0 < δ₁ := by
      rw [dist_zero_right]
      exact (hnorm s hs).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have := h1 hd
    rw [hFp, sub_zero, innerSL_apply_apply, hinner, Real.norm_eq_abs] at this
    calc |F (p + (t • τ + s • n)) - s| ≤ η / (2 * K) * ‖t • τ + s • n‖ := this
      _ ≤ η / (2 * K) * (t * K) := by gcongr; exact hnormle s hs
      _ = η * t / 2 := by field_simp
  have hηt : 0 ≤ η * t := by positivity
  have habs1 : |η * t| ≤ η * t := (abs_of_nonneg hηt).le
  have habs2 : |-(η * t)| ≤ η * t := by rw [abs_neg]; exact habs1
  have hg : ContinuousOn (fun s : ℝ ↦ F (p + (t • τ + s • n))) (Icc (-(η * t)) (η * t)) := by
    refine hFc.comp (by fun_prop) fun s hs ↦ hball s (abs_le.2 ⟨hs.1, hs.2⟩)
  have h0 : (0 : ℝ) ∈ Icc (F (p + (t • τ + (-(η * t)) • n))) (F (p + (t • τ + (η * t) • n))) := by
    have a1 := abs_le.1 (hFs _ habs2)
    have a2 := abs_le.1 (hFs _ habs1)
    constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2]
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (by linarith) hg h0
  have hsabs : |s| ≤ η * t := abs_le.2 ⟨hs.1, hs.2⟩
  have hle := hmax _ (hball s hsabs) hs0
  have hd2 : dist (t • τ + s • n) 0 < δ₂ := by
    rw [dist_zero_right]
    exact (hnorm s hsabs).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have h3 := h2 hd2
  rw [Real.norm_eq_abs] at h3
  have h4 : |φ (p + (t • τ + s • n)) - φ p - φ' (t • τ + s • n)| ≤ c * t / 4 := by
    calc _ ≤ c / (4 * K) * ‖t • τ + s • n‖ := h3
      _ ≤ c / (4 * K) * (t * K) := by gcongr; exact hnormle s hsabs
      _ = c * t / 4 := by field_simp
  have h5 : φ' (t • τ + s • n) = t * c + s * φ' n := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h6 : |φ' n| ≤ ‖φ'‖ := by
    have := φ'.le_opNorm n
    rwa [hn, mul_one, Real.norm_eq_abs] at this
  have h7 : |s * φ' n| ≤ η * t * ‖φ'‖ := by
    rw [abs_mul]; exact mul_le_mul hsabs h6 (abs_nonneg _) hηt
  have h8 : η * t * ‖φ'‖ ≤ c * t / 4 := by nlinarith
  have := (abs_le.1 h4).1
  have := (abs_le.1 h7).1
  nlinarith

/-- **Tangential critical point on a level set.** Let `F` be continuous on `B_r(p)`,
differentiable at `p` with `∇F(p) = n`, `|n| = 1`, `F(p) = 0`, and let `φ` be differentiable at
`p` with `φ ≤ φ(p)` on `{F = 0} ∩ B_r(p)`. Then `φ'(p) τ = 0` for every `τ ⊥ n`. -/
theorem fderiv_apply_eq_zero_of_le_on_levelSet {F φ : E d → ℝ} {p n τ : E d} {r : ℝ}
    {φ' : E d →L[ℝ] ℝ} (hr : 0 < r) (hn : ‖n‖ = 1) (hτ : ⟪n, τ⟫ = 0)
    (hFc : ContinuousOn F (ball p r)) (hF : HasFDerivAt F (innerSL ℝ n) p) (hFp : F p = 0)
    (hφ : HasFDerivAt φ φ' p) (hmax : ∀ z ∈ ball p r, F z = 0 → φ z ≤ φ p) : φ' τ = 0 := by
  have h1 := apply_le_zero_of_le_on_levelSet hr hn hτ hFc hF hFp hφ hmax
  have h2 := apply_le_zero_of_le_on_levelSet (τ := -τ) hr hn (by rw [inner_neg_right, hτ, neg_zero])
    hFc hF hFp hφ hmax
  rw [map_neg] at h2
  linarith

theorem norm_fderiv_eq_norm_gradient (F : E d → ℝ) (x : E d) : ‖fderiv ℝ F x‖ = ‖∇ F x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

/-- **Robin identity** (Lemma 4.2 of the approach). Let `F` be `C²` on `B_r(p)`, `F(p) = 0`, and
`|∇F| = 1` on `{F = 0} ∩ B_r(p)`. Then `D²F(p)(∇F(p), a) = κ ∂_a F(p)` for every `a`, with
`κ = D²F(p)(∇F(p), ∇F(p))`. -/
theorem fderiv_fderiv_gradient_apply {F : E d → ℝ} {p : E d} {r : ℝ} (hr : 0 < r)
    (hF : ContDiffOn ℝ 2 F (ball p r)) (hFp : F p = 0)
    (hgrad : ∀ x ∈ ball p r, F x = 0 → ‖∇ F x‖ = 1) (a : E d) :
    fderiv ℝ (fderiv ℝ F) p (∇ F p) a =
      fderiv ℝ (fderiv ℝ F) p (∇ F p) (∇ F p) * fderiv ℝ F p a := by
  set n := ∇ F p with hndef
  have hn : ‖n‖ = 1 := hgrad p (mem_ball_self hr) hFp
  have hCD : ContDiffAt ℝ 2 F p := hF.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hfd : ∀ v, fderiv ℝ F p v = ⟪n, v⟫ := fun v ↦ fderiv_apply_eq_inner_gradient F p v
  have hF1 : HasFDerivAt F (innerSL ℝ n) p := by
    have := (hCD.differentiableAt (by norm_num)).hasFDerivAt
    convert this using 1
    ext v
    rw [innerSL_apply_apply, hfd]
  have hD : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p) p :=
    ((hCD.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hφ := hD.clm_apply (hasFDerivAt_const n p)
  have htan : ∀ τ, ⟪n, τ⟫ = 0 → fderiv ℝ (fderiv ℝ F) p τ n = 0 := by
    intro τ hτ
    have := fderiv_apply_eq_zero_of_le_on_levelSet hr hn hτ hF.continuousOn hF1 hFp hφ
      (fun z hz hz0 ↦ by
        change fderiv ℝ F z n ≤ fderiv ℝ F p n
        rw [hfd n, real_inner_self_eq_norm_sq, hn]
        calc fderiv ℝ F z n ≤ ‖fderiv ℝ F z n‖ := Real.le_norm_self _
          _ ≤ ‖fderiv ℝ F z‖ * ‖n‖ := (fderiv ℝ F z).le_opNorm n
          _ = 1 ^ 2 := by rw [hn, mul_one, norm_fderiv_eq_norm_gradient, hgrad z hz hz0]; norm_num)
    simpa using this
  have hsymm := hCD.isSymmSndFDerivAt (by simp)
  have hτ : ⟪n, a - ⟪n, a⟫ • n⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring
  have h0 : fderiv ℝ (fderiv ℝ F) p n (a - ⟪n, a⟫ • n) = 0 := by
    rw [hsymm]; exact htan _ hτ
  have ha : a = ⟪n, a⟫ • n + (a - ⟪n, a⟫ • n) := by abel
  rw [hfd a]
  conv_lhs => rw [ha]
  rw [map_add, map_smul, h0, add_zero, smul_eq_mul, mul_comm]

/-- **Interior tangent balls.** Let `F` be `C²` on `B_r(p)` with `F(p) = 0` and `|∇F(p)| = 1`.
Then for all small `s > 0`, `B_s(p + s ∇F(p)) ⊆ {F > 0} ∩ B_r(p)`. -/
theorem exists_ball_subset_pos {F : E d → ℝ} {p : E d} {r : ℝ} (hr : 0 < r)
    (hF : ContDiffOn ℝ 2 F (ball p r)) (hFp : F p = 0) (hn : ‖∇ F p‖ = 1) :
    ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → ball (p + s • ∇ F p) s ⊆ {x | 0 < F x} ∩ ball p r := by
  set n := ∇ F p with hndef
  have hD1 : ContDiffOn ℝ 1 (fderiv ℝ F) (ball p r) :=
    hF.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hD2c : ContinuousOn (fderiv ℝ (fderiv ℝ F)) (ball p r) :=
    hD1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hsub : closedBall p (r / 2) ⊆ ball p r := closedBall_subset_ball (by linarith)
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall p (r / 2)).exists_bound_of_continuousOn
    (hD2c.mono hsub)
  set C := max C₀ 1 with hCdef
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hdiffF : ∀ y ∈ ball p r, HasFDerivAt F (fderiv ℝ F y) y := fun y hy ↦
    ((hF.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
  -- `|∇F(y) - ∇F(p)| ≤ C |y - p|`
  have hgradlip : ∀ y ∈ ball p (r / 2), ‖fderiv ℝ F y - fderiv ℝ F p‖ ≤ C * ‖y - p‖ := by
    intro y hy
    refine (convex_ball p (r / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fderiv ℝ F) (f' := fderiv ℝ (fderiv ℝ F)) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
      (mem_ball_self (by linarith)) hy
    · exact ((hD1.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz))
        ).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
    · exact (hC₀ z (ball_subset_closedBall hz)).trans (le_max_left _ _)
  -- Taylor: `|F x - ⟪n, x - p⟫| ≤ C |x - p|²`
  have htaylor : ∀ x ∈ ball p (r / 2), |F x - ⟪n, x - p⟫| ≤ C * ‖x - p‖ ^ 2 := by
    intro x hx
    set ρ := ‖x - p‖
    have hρ : ρ < r / 2 := by have := hx; rwa [mem_ball, dist_eq_norm] at this
    have hS : closedBall p ρ ⊆ ball p (r / 2) := closedBall_subset_ball hρ
    have := (convex_closedBall p ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun y ↦ F y - fderiv ℝ F p y) (f' := fun y ↦ fderiv ℝ F y - fderiv ℝ F p) (C := C * ρ)
      (fun z hz ↦ ((hdiffF z (ball_subset_ball (by linarith) (hS hz))).sub
        (fderiv ℝ F p).hasFDerivAt).hasFDerivWithinAt)
      (fun z hz ↦ (hgradlip z (hS hz)).trans (by
        gcongr; rw [← dist_eq_norm]; exact hz))
      (mem_closedBall_self (norm_nonneg _)) (show x ∈ closedBall p ρ by
        rw [mem_closedBall, dist_eq_norm])
    rw [hFp, zero_sub, sub_neg_eq_add, Real.norm_eq_abs] at this
    have he : F x - fderiv ℝ F p x + fderiv ℝ F p p = F x - ⟪n, x - p⟫ := by
      rw [← fderiv_apply_eq_inner_gradient, map_sub]; ring
    rw [he] at this
    calc _ ≤ C * ρ * ρ := this
      _ = C * ρ ^ 2 := by ring
  refine ⟨min (r / 4) (1 / (2 * C)), lt_min (by linarith) (by positivity), fun s hs hs₀ x hx ↦ ?_⟩
  have hs1 : s ≤ r / 4 := hs₀.trans (min_le_left _ _)
  have hs2 : s ≤ 1 / (2 * C) := hs₀.trans (min_le_right _ _)
  have hsC : 2 * C * s ≤ 1 := by rwa [le_div_iff₀ (by positivity), mul_comm] at hs2
  set w := x - p with hw
  have hx' : ‖w - s • n‖ < s := by
    rw [mem_ball, dist_eq_norm] at hx; rwa [hw, sub_sub]
  have hsq : ‖w - s • n‖ ^ 2 = ‖w‖ ^ 2 - 2 * s * ⟪n, w⟫ + s ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, hn, Real.norm_of_nonneg hs.le,
      real_inner_comm]; ring
  have hlt : ‖w‖ ^ 2 < 2 * s * ⟪n, w⟫ := by
    have : ‖w - s • n‖ ^ 2 < s ^ 2 := by gcongr
    linarith
  have hwn : ‖w‖ < 2 * s := by
    calc ‖w‖ = ‖(w - s • n) + s • n‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - s • n‖ + ‖s • n‖ := norm_add_le _ _
      _ < s + s := by rw [norm_smul, hn, Real.norm_of_nonneg hs.le, mul_one]; linarith
      _ = 2 * s := by ring
  have hxball : x ∈ ball p (r / 2) := by
    rw [mem_ball, dist_eq_norm]; linarith
  refine ⟨?_, ball_subset_ball (by linarith) hxball⟩
  have ht := (abs_le.1 (htaylor x hxball)).1
  rw [← hw] at ht
  change 0 < F x
  have hw2 : 0 ≤ ‖w‖ ^ 2 := by positivity
  nlinarith

end EllipticBernoulli
