/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Variational
public import EllipticBernoulli.Basic.Setting
public import Mathlib.Analysis.Calculus.Gradient.Basic
import EllipticBernoulli.MonotoneCone.ToolkitMonotone
import EllipticBernoulli.MonotoneCone.ToolkitGradient
import EllipticBernoulli.Nondegeneracy.Barriers
import EllipticBernoulli.Variational.OneSided
import EllipticBernoulli.Viscosity.Harmonic
import EllipticBernoulli.Viscosity.Calculus
import EllipticBernoulli.Viscosity.Affine
import EllipticBernoulli.Viscosity.Local
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# `sup |∇u| ≥ 1` at free-boundary points with an exterior tangent ball

Let `u ≥ 0` be a continuous local minimizer of `J(v, B) = ∫_B |∇v|² + |{v > 0} ∩ B|` in an open
set `U`, and let `B_ρ(y)` be a ball on which `u = 0`, touching `closure {u > 0}` at `p ∈ U`.

* `exists_lt_norm_gradient_of_exteriorBall`: for every `s < 1` and `r > 0` there is
  `x ∈ B_r(p)` with `u(x) > 0` and `|∇u(x)| > s`; that is, `limsup_{x → p, u > 0} |∇u| ≥ 1`.
* `exists_exteriorBall`: a function `v ≥ 0` that is positive somewhere and vanishes on a ball has
  such an exterior tangent ball.
* `eq_one_of_eq_mul`: if `U = c V` with `c > 0` and `U, V` global minimizers, `V` positive
  somewhere and vanishing on some ball, then `c = 1`.

## Proof

If `|∇u| ≤ s < 1` in `{u > 0} ∩ B_r(p)`, integrating along radial segments from `∂B_ρ(y)` gives
`u(x) ≤ s (|x - y| - ρ)` near `p`. The radial profile `H = A (1 - exp(-λ(|x - y|² - ρ²)))`, with
`λ = d / ρ²` and `A λ = (1 + s) / (4 ρ)`, lies above `u` near `p`, vanishes at `p`, and has
`ΔH(p) < 0` and `|∇H(p)| = (1 + s)/2 < 1`: `H₊` touches `u` from above at `p`, contradicting the
viscosity subsolution property (Alt–Caffarelli 1981, §6; Caffarelli–Salsa, *A Geometric Approach
to Free Boundary Problems*, Ch. 1). For the corollary, if `c > 1` then `|∇V| ≤ 1/c < 1` by
`IsLocalEnergyMinimizer.norm_gradient_le_one`, which contradicts the first result for `V`
(and symmetrically for `c < 1`).
-/

open Set Filter Topology Metric InnerProductSpace
open scoped Gradient Laplacian ContDiff RealInnerProductSpace

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- **A one-sided Lipschitz bound from the positive set.** Let `g ≥ 0` be continuous on
`[0, 1]` with `g(0) = 0`, and `g'(t) ≤ L` (`L ≥ 0`) at every `t ∈ (0, 1)` where `g(t) > 0`. Then
`g(1) ≤ L`. -/
theorem le_of_hasDerivAt_le_of_pos {g g' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hc : ContinuousOn g (Icc 0 1)) (hnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t) (h0 : g 0 = 0)
    (hder : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < g t → HasDerivAt g (g' t) t ∧ g' t ≤ L) : g 1 ≤ L := by
  set S := {t ∈ Icc (0 : ℝ) 1 | g t = 0} with hSdef
  have hSc : IsClosed S := by
    have : S = Icc 0 1 ∩ g ⁻¹' {0} := rfl
    rw [this]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, h0⟩
  have hSb : BddAbove S := ⟨1, fun t ht ↦ ht.1.2⟩
  set τ := sSup S
  have hτ : τ ∈ S := hSc.csSup_mem ⟨0, h0S⟩ hSb
  have hgt : ∀ t ∈ Ioc τ 1, 0 < g t := by
    intro t ht
    refine lt_of_le_of_ne (hnn t ⟨hτ.1.1.trans ht.1.le, ht.2⟩) fun h ↦ ?_
    have : t ≤ τ := le_csSup hSb ⟨⟨hτ.1.1.trans ht.1.le, ht.2⟩, h.symm⟩
    linarith [ht.1]
  have hmono : MonotoneOn (fun t ↦ L * t - g t) (Icc τ 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ L - g' t) (convex_Icc τ 1)
      ((continuousOn_const.mul continuousOn_id).sub (hc.mono (Icc_subset_Icc hτ.1.1 le_rfl)))
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      have hpos := hgt t ⟨ht.1, ht.2.le⟩
      have hd := (hder t ⟨hτ.1.1.trans_lt ht.1, ht.2⟩ hpos).1
      have := ((hasDerivAt_id t).const_mul L).sub hd
      simp only [mul_one] at this
      exact this.hasDerivWithinAt
    · rw [interior_Icc] at ht
      have hpos := hgt t ⟨ht.1, ht.2.le⟩
      have := (hder t ⟨hτ.1.1.trans_lt ht.1, ht.2⟩ hpos).2
      change 0 ≤ L - g' t
      linarith
  have := hmono ⟨le_rfl, hτ.1.2⟩ ⟨hτ.1.2, le_rfl⟩ hτ.1.2
  simp only [hτ.2, sub_zero, mul_one] at this
  nlinarith [hτ.1.1]

/-- A zero set containing an open ball contains its closure, inside the open set of continuity. -/
private theorem eq_zero_of_mem_closedBall {U : Set (E d)} {u : E d → ℝ} (hU : IsOpen U)
    (hc : ContinuousOn u U) (hnn : ∀ z ∈ U, 0 ≤ u z) {y : E d} {ρ : ℝ} (hρ : 0 < ρ)
    (hzero : ∀ z ∈ ball y ρ ∩ U, u z = 0) {z : E d} (hz : z ∈ closedBall y ρ) (hzU : z ∈ U) :
    u z = 0 := by
  refine le_antisymm (not_lt.1 fun hpos ↦ ?_) (hnn z hzU)
  have hnhds : U ∩ {w | 0 < u w} ∈ 𝓝 z :=
    inter_mem (hU.mem_nhds hzU) ((hc.continuousAt (hU.mem_nhds hzU)).eventually (lt_mem_nhds hpos))
  rw [← closure_ball y hρ.ne'] at hz
  obtain ⟨w, ⟨hwU, hwpos⟩, hwb⟩ := mem_closure_iff_nhds.1 hz _ hnhds
  have := hzero w ⟨hwb, hwU⟩
  rw [mem_ofPred_eq, this] at hwpos
  exact lt_irrefl _ hwpos

/-- **Radial growth bound.** Let `u ≥ 0` be continuous on the open set `U`, differentiable with
`|∇u| ≤ t` (`t ≥ 0`) at the points of `B_r(p) ∩ {u > 0}`, `B_r(p) ⊆ U`, and `u = 0` on
`B_ρ(y) ∩ U`, `|p - y| = ρ`. Then `u(x) ≤ t (|x - y| - ρ)` for `x ∈ B_{r/2}(p)` outside
`B_ρ(y)`. -/
private theorem le_mul_dist_sub_of_norm_gradient_le {U : Set (E d)} {u : E d → ℝ}
    (hU : IsOpen U) (hc : ContinuousOn u U) (hnn : ∀ z ∈ U, 0 ≤ u z) {y p : E d} {ρ r t : ℝ}
    (hρ : 0 < ρ) (hp : dist p y = ρ) (hrU : ball p r ⊆ U) (ht : 0 ≤ t)
    (hzero : ∀ z ∈ ball y ρ ∩ U, u z = 0)
    (hgrad : ∀ z ∈ ball p r, 0 < u z → DifferentiableAt ℝ u z ∧ ‖∇ u z‖ ≤ t)
    {x : E d} (hx : x ∈ ball p (r / 2)) (hxy : ρ ≤ dist x y) :
    u x ≤ t * (dist x y - ρ) := by
  have hxy0 : 0 < dist x y := hρ.trans_le hxy
  set q₀ : E d := y + (ρ / dist x y) • (x - y) with hq₀
  have hxq : x - q₀ = (1 - ρ / dist x y) • (x - y) := by
    rw [hq₀, sub_smul, one_smul]; abel
  have hnxq : ‖x - q₀‖ = dist x y - ρ := by
    rw [hxq, norm_smul, Real.norm_of_nonneg (by
      rw [sub_nonneg, div_le_one hxy0]; exact hxy), ← dist_eq_norm]
    field_simp
  have hq₀y : dist q₀ y = ρ := by
    rw [hq₀, dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm,
      Real.norm_of_nonneg (by positivity)]
    field_simp
  have hxp : dist x p < r / 2 := mem_ball.1 hx
  have hq₀p : dist q₀ p < r := by
    have h1 : dist q₀ x = dist x y - ρ := by rw [dist_comm, dist_eq_norm, hnxq]
    have h2 : dist x y ≤ dist x p + ρ := by linarith [dist_triangle x p y]
    linarith [dist_triangle q₀ x p]
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, q₀ + τ • (x - q₀) ∈ ball p r := fun τ hτ ↦ by
    have : q₀ + τ • (x - q₀) = (1 - τ) • q₀ + τ • x := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [this]
    exact (convex_ball p r) (mem_ball.2 hq₀p)
      (ball_subset_ball (by linarith [hxp, dist_nonneg (x := x) (y := p)]) hx)
      (by linarith [hτ.2]) hτ.1 (by ring)
  have hq₀0 : u q₀ = 0 := eq_zero_of_mem_closedBall hU hc hnn hρ hzero
    (by rw [mem_closedBall, hq₀y]) (hrU (mem_ball.2 hq₀p))
  have h := le_of_hasDerivAt_le_of_pos (g := fun τ : ℝ ↦ u (q₀ + τ • (x - q₀)))
    (g' := fun τ ↦ fderiv ℝ u (q₀ + τ • (x - q₀)) (x - q₀)) (L := t * ‖x - q₀‖)
    (by positivity) (hc.comp (by fun_prop) fun τ hτ ↦ hrU (hseg τ hτ))
    (fun τ hτ ↦ hnn _ (hrU (hseg τ hτ))) (by simpa using hq₀0) (fun τ hτ hpos ↦ by
      obtain ⟨hdiff, hle⟩ := hgrad _ (hseg τ (Ioo_subset_Icc_self hτ)) hpos
      refine ⟨hasDerivAt_fderiv_apply_line hdiff, ?_⟩
      rw [fderiv_apply_eq_inner_gradient]
      calc ⟪∇ u (q₀ + τ • (x - q₀)), x - q₀⟫ ≤ ‖∇ u (q₀ + τ • (x - q₀))‖ * ‖x - q₀‖ :=
            real_inner_le_norm _ _
        _ ≤ t * ‖x - q₀‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  simp only [one_smul, add_sub_cancel] at h
  rwa [hnxq] at h

/-- The arithmetic behind the barrier: with `q = R² - ρ²`, `ρ ≤ R ≤ ρ + δ`, `δ ≤ ρ`,
`6 λ ρ δ ≤ 1 - t` and `A λ = (1 + t) / (4 ρ)`, `t (R - ρ) ≤ A (1 - exp(-λ q))`. -/
private theorem barrier_ineq {t ρ lam A R δ : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hρ : 0 < ρ)
    (hlam0 : 0 < lam) (hA0 : 0 < A) (hAlam : A * lam = (1 + t) / (4 * ρ)) (hRρ : ρ ≤ R)
    (hR : R ≤ ρ + δ) (hδρ : δ ≤ ρ) (hδq : δ ≤ (1 - t) / (6 * lam * ρ)) :
    t * (R - ρ) ≤ A - A * Real.exp (-(lam * (R ^ 2 - ρ ^ 2))) := by
  set q := R ^ 2 - ρ ^ 2 with hqdef
  have hRρ' : 0 ≤ R - ρ := by linarith
  have hqf : q = (R - ρ) * (R + ρ) := by rw [hqdef]; ring
  have hq0 : 0 ≤ q := by rw [hqf]; exact mul_nonneg hRρ' (by linarith)
  have hqδ : q ≤ δ * (3 * ρ) := by
    rw [hqf]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hlq : lam * q ≤ (1 - t) / 2 := by
    have h1 : lam * q ≤ lam * (δ * (3 * ρ)) := mul_le_mul_of_nonneg_left hqδ hlam0.le
    have h2 : lam * (δ * (3 * ρ)) ≤ (1 - t) / 2 := by
      have := mul_le_mul_of_nonneg_left hδq (show 0 ≤ lam * (3 * ρ) by positivity)
      calc lam * (δ * (3 * ρ)) = lam * (3 * ρ) * δ := by ring
        _ ≤ lam * (3 * ρ) * ((1 - t) / (6 * lam * ρ)) := this
        _ = (1 - t) / 2 := by field_simp; ring
    linarith
  have hlq0 : 0 ≤ lam * q := mul_nonneg hlam0.le hq0
  have hexp : Real.exp (-(lam * q)) ≤ 1 / (1 + lam * q) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (lam * q)])
  have hlow : A * lam * q / (1 + lam * q) ≤ A - A * Real.exp (-(lam * q)) := by
    have h1 : A * lam * q / (1 + lam * q) = A - A * (1 / (1 + lam * q)) := by
      field_simp; ring
    rw [h1]
    linarith [mul_le_mul_of_nonneg_left hexp hA0.le]
  refine le_trans ?_ hlow
  rw [hAlam, le_div_iff₀ (by positivity)]
  have hkey : t * (1 + lam * q) ≤ (1 + t) / 2 := by
    have : t * (lam * q) ≤ t * ((1 - t) / 2) := mul_le_mul_of_nonneg_left hlq ht0
    nlinarith
  have h2 : t * (R - ρ) * (1 + lam * q) ≤ (1 + t) / 2 * (R - ρ) := by
    calc t * (R - ρ) * (1 + lam * q) = t * (1 + lam * q) * (R - ρ) := by ring
      _ ≤ (1 + t) / 2 * (R - ρ) := mul_le_mul_of_nonneg_right hkey hRρ'
  have hq2 : 2 * ρ * (R - ρ) ≤ q := by
    rw [hqf]; nlinarith
  have h3 : (1 + t) / 2 * (R - ρ) ≤ (1 + t) / (4 * ρ) * q := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  linarith

/-- **`limsup |∇u| ≥ 1` at an exterior-ball point.** Let `1 ≤ d`, `u ≥ 0` a continuous local
minimizer (`Q ≡ 1`) in the open set `U`, `u = 0` on `B_ρ(y) ∩ U`, and `p ∈ U ∩ closure {u > 0}`
with `|p - y| = ρ`. Then for every `s < 1` and `r > 0` there is `x ∈ B_r(p)` with `u(x) > 0` and
`|∇u(x)| > s`. -/
theorem exists_lt_norm_gradient_of_exteriorBall (hd : 1 ≤ d) {U : Set (E d)} {u : E d → ℝ}
    (hU : IsOpen U) (hc : ContinuousOn u U) (hnn : ∀ z ∈ U, 0 ≤ u z)
    (hmin : IsLocalEnergyMinimizer U (fun _ ↦ 1) u) {y p : E d} {ρ : ℝ} (hρ : 0 < ρ)
    (hp : dist p y = ρ) (hpU : p ∈ U) (hpcl : p ∈ closure (posSet u U))
    (hzero : ∀ z ∈ ball y ρ ∩ U, u z = 0) {s : ℝ} (hs : s < 1) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ ball p r, 0 < u x ∧ s < ‖∇ u x‖ := by
  have hvisc : IsViscSolution U (fun _ ↦ 1) u :=
    IsLocalEnergyMinimizer.isViscSolution hU continuousOn_const (fun _ _ ↦ zero_le_one) hc hnn
      hmin
  have hH : HarmonicOnNhd u (posSet u U) := IsViscSolution.harmonicOnNhd_posSet hU hvisc
  by_contra hcon
  push Not at hcon
  set t := max s 0 with htdef
  have ht0 : 0 ≤ t := le_max_right _ _
  have ht1 : t < 1 := max_lt hs one_pos
  -- shrink `r` so that `B_r(p) ⊆ U`
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.1 hU p hpU
  set r' := min r r₁ with hr'def
  have hr' : 0 < r' := lt_min hr hr₁
  have hgrad : ∀ z ∈ ball p r', 0 < u z → DifferentiableAt ℝ u z ∧ ‖∇ u z‖ ≤ t := by
    intro z hz hpos
    have hzU : z ∈ U := hr₁U (ball_subset_ball (min_le_right _ _) hz)
    exact ⟨(hH z ⟨hzU, hpos⟩).1.differentiableAt (by norm_num),
      (hcon z (ball_subset_ball (min_le_left _ _) hz) hpos).trans (le_max_left _ _)⟩
  have hrU : ball p r' ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hr₁U
  -- the barrier
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set lam : ℝ := d / ρ ^ 2 with hlam
  have hlam0 : 0 < lam := by positivity
  set A : ℝ := (1 + t) / (4 * ρ * lam) with hA
  have hA0 : 0 < A := by positivity
  have hAlam : A * lam = (1 + t) / (4 * ρ) := by rw [hA]; field_simp
  set H : E d → ℝ := expProfile y ρ lam A with hHdef
  have hHs : ContDiff ℝ ∞ H := contDiff_expProfile
  have hpy : ‖p - y‖ = ρ := by rw [← dist_eq_norm, hp]
  have hHp : H p = 0 := expProfile_eq_zero hpy
  have hΔ : Δ H p < 0 := by
    rw [hHdef, laplacian_expProfile, hpy]
    have : 2 * (d : ℝ) - 4 * lam * ρ ^ 2 < 0 := by
      have h4 : 4 * lam * ρ ^ 2 = 4 * d := by rw [hlam]; field_simp
      linarith
    exact mul_neg_of_pos_of_neg (by positivity) this
  have hgH : ‖∇ H p‖ < 1 := by
    rw [hHdef, norm_gradient_expProfile, hpy]
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
    rw [abs_of_pos (by positivity), hAlam]
    field_simp
    linarith
  -- `H ≥ u` near `p`
  set δ : ℝ := min (r' / 2) (min ρ ((1 - t) / (6 * lam * ρ))) with hδdef
  have hδ0 : 0 < δ := lt_min (half_pos hr') (lt_min hρ (by
    have : 0 < 1 - t := by linarith
    positivity))
  have hδr : δ ≤ r' / 2 := min_le_left _ _
  have hδρ : δ ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hδq : δ ≤ (1 - t) / (6 * lam * ρ) := (min_le_right _ _).trans (min_le_right _ _)
  have hle : ∀ x ∈ ball p δ, x ∈ U → u x ≤ max (H x) 0 := by
    intro x hx hxU
    by_cases hxy : dist x y < ρ
    · rw [hzero x ⟨mem_ball.2 hxy, hxU⟩]; exact le_max_right _ _
    push Not at hxy
    have hxb : x ∈ ball p (r' / 2) := ball_subset_ball hδr hx
    have hux := le_mul_dist_sub_of_norm_gradient_le hU hc hnn hρ hp hrU ht0 hzero hgrad hxb hxy
    refine hux.trans (le_trans ?_ (le_max_left _ _))
    have hR : dist x y ≤ ρ + δ := by linarith [dist_triangle x p y, mem_ball.1 hx]
    have hHx : H x = A - A * Real.exp (-(lam * (dist x y ^ 2 - ρ ^ 2))) := by
      simp only [hHdef, expProfile, ← dist_eq_norm]
    rw [hHx]
    exact barrier_ineq ht0 ht1 hρ hlam0 hA0 hAlam hxy hR hδρ hδq
  -- touching at `p`
  have hup : u p = 0 := eq_zero_of_mem_closedBall hU hc hnn hρ hzero
    (by rw [mem_closedBall, hp]) hpU
  have htouch : TouchesAbove (fun x ↦ max (H x) 0) u (closure (posSet u U) ∩ U) p := by
    refine ⟨⟨hpcl, hpU⟩, by simp only [hHp, max_self, hup], ?_⟩
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [ball_mem_nhds p hδ0, hU.mem_nhds hpU] with x hx hxU
    exact hle x hx hxU
  rcases hvisc.2.2.2 H hHs p htouch with h | ⟨-, h⟩
  · linarith
  · linarith

/-- **Existence of an exterior tangent ball.** If `v ≥ 0` is continuous, positive somewhere and
vanishes on `B_ε(w)`, then with `ρ = dist(w, {v > 0}) ≥ ε` there is `p ∈ closure {v > 0}` with
`|p - w| = ρ`, and `v = 0` on `B_ρ(w)`. -/
theorem exists_exteriorBall {v : E d → ℝ} (hnn : ∀ x, 0 ≤ v x) {xp : E d} (hxp : 0 < v xp)
    {w : E d} {ε : ℝ} (hε : 0 < ε) (hw : ∀ z ∈ ball w ε, v z = 0) :
    ∃ ρ > 0, ∃ p : E d, dist p w = ρ ∧ p ∈ closure {x | 0 < v x} ∧ ∀ z ∈ ball w ρ, v z = 0 := by
  set P := {x | 0 < v x} with hPdef
  have hPne : P.Nonempty := ⟨xp, hxp⟩
  have hερ : ε ≤ infDist w P := (le_infDist hPne).2 fun y hy ↦ by
    by_contra h
    push Not at h
    have := hw y (by rw [mem_ball, dist_comm]; exact h)
    rw [mem_ofPred_eq, this] at hy
    exact lt_irrefl _ hy
  obtain ⟨p, hp, hpd⟩ := isClosed_closure.exists_infDist_eq_dist hPne.closure w
  rw [infDist_closure] at hpd
  refine ⟨infDist w P, hε.trans_le hερ, p, by rw [dist_comm, ← hpd], hp, fun z hz ↦ ?_⟩
  refine le_antisymm (not_lt.1 fun hpos ↦ ?_) (hnn z)
  have := infDist_le_dist_of_mem (x := w) (show z ∈ P from hpos)
  rw [mem_ball, dist_comm] at hz
  linarith

/-- For a continuous global minimizer `W ≥ 0`, positive somewhere and vanishing on a ball, and
every `s < 1`, there is `x` with `W(x) > 0` and `|∇W(x)| > s`. -/
private theorem exists_lt_norm_gradient_of_vanishing_ball (hd : 1 ≤ d) {W : E d → ℝ}
    (hc : Continuous W) (hnn : ∀ x, 0 ≤ W x) (hmin : IsLocalEnergyMinimizer univ (fun _ ↦ 1) W)
    (hpos : ∃ x, 0 < W x) (hzero : ∃ w, ∃ ε > 0, ∀ z ∈ ball w ε, W z = 0) {s : ℝ}
    (hs : s < 1) : ∃ x, 0 < W x ∧ s < ‖∇ W x‖ := by
  obtain ⟨xp, hxp⟩ := hpos
  obtain ⟨w, ε, hε, hw⟩ := hzero
  obtain ⟨ρ, hρ, p, hp, hpcl, hball⟩ := exists_exteriorBall hnn hxp hε hw
  have hcl : closure {x | 0 < W x} = closure (posSet W univ) := by
    congr 1; ext x; simp [posSet]
  obtain ⟨x, -, hx, hgx⟩ := exists_lt_norm_gradient_of_exteriorBall hd isOpen_univ
    hc.continuousOn (fun z _ ↦ hnn z) hmin hρ hp (mem_univ p) (hcl ▸ hpcl)
    (fun z hz ↦ hball z hz.1) hs one_pos
  exact ⟨x, hx, hgx⟩

/-- **The slope of proportional minimizers** (`λ = 1`). Let `2 ≤ d` and `U, V ≥ 0` continuous
global minimizers (`Q ≡ 1`) with `U = c V`, `c > 0`, where `V` is positive somewhere and vanishes
on some ball. Then `c = 1`. -/
theorem eq_one_of_eq_mul (hd : 2 ≤ d) {U V : E d → ℝ} {c : ℝ} (hUc : Continuous U)
    (hVc : Continuous V) (hUnn : ∀ x, 0 ≤ U x) (hVnn : ∀ x, 0 ≤ V x)
    (hUmin : IsLocalEnergyMinimizer univ (fun _ ↦ 1) U)
    (hVmin : IsLocalEnergyMinimizer univ (fun _ ↦ 1) V) (hc : 0 < c) (hUV : ∀ x, U x = c * V x)
    (hVpos : ∃ x, 0 < V x) (hVzero : ∃ w, ∃ ε > 0, ∀ z ∈ ball w ε, V z = 0) : c = 1 := by
  have hd1 : 1 ≤ d := by omega
  have hvisc : IsViscSolution univ (fun _ ↦ 1) V :=
    IsLocalEnergyMinimizer.isViscSolution isOpen_univ continuousOn_const
      (fun _ _ ↦ zero_le_one) hVc.continuousOn (fun y _ ↦ hVnn y) hVmin
  have hH := IsViscSolution.harmonicOnNhd_posSet isOpen_univ hvisc
  have hUfun : U = fun x ↦ c * V x := funext hUV
  have hgrad : ∀ x, 0 < V x → ∇ U x = c • ∇ V x := fun x hx ↦ by
    rw [hUfun]
    exact gradient_const_mul ((hH x ⟨mem_univ x, hx⟩).1.differentiableAt (by norm_num)) c
  have hpos_iff : ∀ x, 0 < U x ↔ 0 < V x := fun x ↦ by
    rw [hUV]; exact ⟨fun h ↦ pos_of_mul_pos_right h hc.le, fun h ↦ mul_pos hc h⟩
  rcases lt_trichotomy c 1 with hlt | heq | hgt
  · -- `c < 1`: `|∇U| = c |∇V| ≤ c < 1`
    obtain ⟨xp, hxp⟩ := hVpos
    obtain ⟨w, ε, hε, hw⟩ := hVzero
    obtain ⟨x, hx, hgx⟩ := exists_lt_norm_gradient_of_vanishing_ball hd1 hUc hUnn hUmin
      ⟨xp, (hpos_iff xp).2 hxp⟩ ⟨w, ε, hε, fun z hz ↦ by rw [hUV, hw z hz, mul_zero]⟩ hlt
    have hVx := (hpos_iff x).1 hx
    have h1 := IsLocalEnergyMinimizer.norm_gradient_le_one hd hVc hVnn hVmin x hVx
    rw [hgrad x hVx, norm_smul, Real.norm_of_nonneg hc.le] at hgx
    nlinarith
  · exact heq
  · -- `c > 1`: `|∇V| = |∇U| / c ≤ 1 / c < 1`
    obtain ⟨x, hx, hgx⟩ := exists_lt_norm_gradient_of_vanishing_ball hd1 hVc hVnn hVmin hVpos
      hVzero (s := 1 / c) (by rw [div_lt_one hc]; exact hgt)
    have h1 := IsLocalEnergyMinimizer.norm_gradient_le_one hd hUc hUnn hUmin x
      ((hpos_iff x).2 hx)
    rw [hgrad x hx, norm_smul, Real.norm_of_nonneg hc.le] at h1
    rw [div_lt_iff₀ hc] at hgx
    linarith

end EllipticBernoulli
