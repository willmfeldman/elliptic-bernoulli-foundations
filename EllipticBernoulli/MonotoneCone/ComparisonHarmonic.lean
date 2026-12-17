/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.MonotoneCone.Comparison
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import EllipticBernoulli.Singular.Replacement
import EllipticBernoulli.Sobolev.Lattice
import EllipticBernoulli.Sobolev.SobolevInequality
import EllipticBernoulli.Sobolev.Uniqueness
import EllipticBernoulli.Variational.EnergyMinimizer
import EllipticBernoulli.Regularity.Representative

/-!
# Harmonicity of Dirichlet minimizers between two obstacles

Let `w` minimize the Dirichlet energy `∫_B |∇φ|²` among `φ ∈ H¹_loc(U)` with `φ = g` off `B` and
`ψ₁ ≤ φ ≤ ψ₂` (`IsObstacleMinimizer U B 0 g (Icc ψ₁ ψ₂)`). On a ball `D ⊂⊂ B` on which the lower
obstacle is weakly subharmonic and the upper one weakly superharmonic (`IsWeakSubharmonicIn`,
`IsWeakSuperharmonicIn`, in the `H¹₀(D)` sense), `w` coincides a.e. with a harmonic function
(`IsObstacleMinimizer.exists_harmonic_ae_eq_ball`).

Proof. Let `h` be the harmonic replacement of `w` in `D` (`exists_harmonicReplacement`). Clamping
`h` to `[ψ₁, ψ₂]` does not increase the energy in `D`: with `A = {ψ₂ < h}`, the one-sided
minimality of `ψ₂` against `max(ψ₂, h)` gives `∫_{D ∩ A} |∇ψ₂|² ≤ ∫_{D ∩ A} |∇h|²`
(`lintegral_norm_sq_ite_le`), so `min(h, ψ₂)` has energy at most that of `h`; similarly for
`ψ₁`. The clamped function is admissible, so by minimality of `w` and the Pythagoras identity of
the replacement, `∫_D |∇(w − h)|² = 0`, and `w = h` a.e. in `D` by the Poincaré inequality.

This is the harmonic-replacement argument of Alt–Caffarelli (1981), §2, with the classical
maximum principle replaced by the one-sided Dirichlet minimality of the obstacles.

## References

* H. W. Alt, L. A. Caffarelli, *Existence and regularity for a minimum problem with free
  boundary*, J. Reine Angew. Math. 325 (1981), 105–144.
* D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
  (2011), 538–555; arXiv:1009.4694.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped ENNReal Gradient

namespace EllipticBernoulli

variable {d : ℕ}

public section

/-- `ψ` (with weak gradient `G`) is **weakly subharmonic in `D`** (relative to `U`):
`∫_D ⟪G, ∇η⟫ ≤ 0` for every `η ∈ H¹_loc(U)` with `η ≥ 0` on `U` and `η = 0` on `U \ D`. -/
@[expose] def IsWeakSubharmonicIn (U D : Set (E d)) (_ψ : E d → ℝ) (G : E d → E d) : Prop :=
  ∀ (η : E d → ℝ) (Gη : E d → E d), MemH1Loc U η Gη → (∀ y ∈ U, 0 ≤ η y) →
    (∀ y ∈ U \ D, η y = 0) → ∫ y in D, inner ℝ (G y) (Gη y) ≤ 0

/-- `ψ` (with weak gradient `G`) is **weakly superharmonic in `D`** (relative to `U`):
`0 ≤ ∫_D ⟪G, ∇η⟫` for every `η ∈ H¹_loc(U)` with `η ≥ 0` on `U` and `η = 0` on `U \ D`. -/
@[expose] def IsWeakSuperharmonicIn (U D : Set (E d)) (_ψ : E d → ℝ) (G : E d → E d) : Prop :=
  ∀ (η : E d → ℝ) (Gη : E d → E d), MemH1Loc U η Gη → (∀ y ∈ U, 0 ≤ η y) →
    (∀ y ∈ U \ D, η y = 0) → 0 ≤ ∫ y in D, inner ℝ (G y) (Gη y)

section Algebra

variable {X : Type*} [MeasurableSpace X]

/-- `∫ |A|² ≤ ∫ |A − V|²` when `∫ ⟪A, V⟫ ≤ 0` (`A, V ∈ L²`). -/
theorem lintegral_norm_sq_le_sub_of_integral_inner_nonpos {μ : Measure X} {A V : X → E d}
    (hA : MemLp A 2 μ) (hV : MemLp V 2 μ) (h : ∫ x, inner ℝ (A x) (V x) ∂μ ≤ 0) :
    ∫⁻ x, ENNReal.ofReal (‖A x‖ ^ 2) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (‖A x - V x‖ ^ 2) ∂μ := by
  rw [lintegral_norm_sq_eq_ofReal hA, lintegral_norm_sq_eq_ofReal (A := fun x ↦ A x - V x)
    (hA.sub hV)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp : ∀ x, ‖A x - V x‖ ^ 2 = ‖A x‖ ^ 2 + (-2) * inner ℝ (A x) (V x) + ‖V x‖ ^ 2 := by
    intro x; rw [norm_sub_sq_real]; ring
  simp_rw [hexp]
  have hIA := hA.norm.integrable_sq
  have hIV := hV.norm.integrable_sq
  have hIAV := (integrable_inner_of_memLp hA hV).const_mul (-2)
  rw [integral_add (f := fun x ↦ ‖A x‖ ^ 2 + -2 * inner ℝ (A x) (V x)) (hIA.add hIAV) hIV,
    integral_add hIA hIAV, integral_const_mul]
  have : 0 ≤ ∫ x, ‖V x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- **Exchanging the gradients on a set.** If `∫ |f|² ≤ ∫ |1_A g + 1_{Aᶜ} f|²` (finite), then
`∫ |1_A f + 1_{Aᶜ} g|² ≤ ∫ |g|²`. -/
theorem lintegral_norm_sq_ite_le {μ : Measure X} {f g : X → E d} (p : X → Prop)
    [DecidablePred p] (hf : AEStronglyMeasurable f μ)
    (hgf : AEStronglyMeasurable (fun x ↦ if p x then g x else f x) μ)
    (hfin : ∫⁻ x, ENNReal.ofReal (‖if p x then g x else f x‖ ^ 2) ∂μ ≠ ⊤)
    (h : ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (‖if p x then g x else f x‖ ^ 2) ∂μ) :
    ∫⁻ x, ENNReal.ofReal (‖if p x then f x else g x‖ ^ 2) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ := by
  have hm1 : AEMeasurable (fun x ↦ ENNReal.ofReal (‖f x‖ ^ 2)) μ :=
    (hf.norm.aemeasurable.pow_const 2).ennreal_ofReal
  have hm2 : AEMeasurable (fun x ↦ ENNReal.ofReal (‖if p x then g x else f x‖ ^ 2)) μ :=
    (hgf.norm.aemeasurable.pow_const 2).ennreal_ofReal
  have e : ∀ x, ENNReal.ofReal (‖if p x then f x else g x‖ ^ 2) +
      ENNReal.ofReal (‖if p x then g x else f x‖ ^ 2) =
      ENNReal.ofReal (‖f x‖ ^ 2) + ENNReal.ofReal (‖g x‖ ^ 2) := by
    intro x; split_ifs <;> simp [add_comm]
  have h1 : (∫⁻ x, ENNReal.ofReal (‖if p x then f x else g x‖ ^ 2) ∂μ) +
      ∫⁻ x, ENNReal.ofReal (‖if p x then g x else f x‖ ^ 2) ∂μ =
      (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) + ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ := by
    rw [← lintegral_add_right' _ hm2, ← lintegral_add_left' hm1]
    simp_rw [e]
  have h2 : (∫⁻ x, ENNReal.ofReal (‖if p x then f x else g x‖ ^ 2) ∂μ) +
      ∫⁻ x, ENNReal.ofReal (‖if p x then g x else f x‖ ^ 2) ∂μ ≤
      (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ) +
      ∫⁻ x, ENNReal.ofReal (‖if p x then g x else f x‖ ^ 2) ∂μ := by
    rw [h1, add_comm (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ)]
    exact add_le_add h le_rfl
  exact (ENNReal.add_le_add_iff_right hfin).1 h2

/-- `∫⁻ |F|² < ∞` for `F ∈ L²`. -/
theorem lintegral_norm_sq_ne_top {μ : Measure X} {F : X → E d} (hF : MemLp F 2 μ) :
    ∫⁻ x, ENNReal.ofReal (‖F x‖ ^ 2) ∂μ ≠ ⊤ := by
  rw [lintegral_norm_sq_eq_ofReal hF]; exact ENNReal.ofReal_ne_top

end Algebra

/-- `L²(D)` for a weak gradient, `D = ball z r`, `closedBall z r ⊆ U`. -/
theorem MemH1Loc.memLp_grad_ball {U : Set (E d)} {f : E d → ℝ} {F : E d → E d}
    (hf : MemH1Loc U f F) {z : E d} {r : ℝ} (hB : closedBall z r ⊆ U) :
    MemLp F 2 (volume.restrict (ball z r)) :=
  (hf.2 _ hB (isCompact_closedBall z r)).2.mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)

/-- **One-sided Dirichlet minimality of a weakly subharmonic function**: competitors below `ψ`
that agree with `ψ` off `D = ball z r` have at least its energy in `D`. -/
theorem IsWeakSubharmonicIn.lintegral_le {U : Set (E d)} {ψ : E d → ℝ} {G : E d → E d}
    (hψ : MemH1Loc U ψ G) {z : E d} {r : ℝ} (hB : closedBall z r ⊆ U)
    (hsub : IsWeakSubharmonicIn U (ball z r) ψ G) {φ : E d → ℝ} {Gφ : E d → E d}
    (hφ : MemH1Loc U φ Gφ) (hle : ∀ y ∈ U, φ y ≤ ψ y) (hout : ∀ y ∈ U \ ball z r, φ y = ψ y) :
    ∫⁻ y in ball z r, ENNReal.ofReal (‖G y‖ ^ 2) ≤
      ∫⁻ y in ball z r, ENNReal.ofReal (‖Gφ y‖ ^ 2) := by
  have h := hsub (fun y ↦ ψ y - φ y) (fun y ↦ G y - Gφ y) (hψ.sub hφ)
    (fun y hy ↦ sub_nonneg.2 (hle y hy)) (fun y hy ↦ by simp [hout y hy])
  have := lintegral_norm_sq_le_sub_of_integral_inner_nonpos (hψ.memLp_grad_ball hB)
    ((hψ.sub hφ).memLp_grad_ball hB) h
  simpa only [sub_sub_cancel] using this

/-- **One-sided Dirichlet minimality of a weakly superharmonic function**: competitors above `ψ`
that agree with `ψ` off `D = ball z r` have at least its energy in `D`. -/
theorem IsWeakSuperharmonicIn.lintegral_le {U : Set (E d)} {ψ : E d → ℝ} {G : E d → E d}
    (hψ : MemH1Loc U ψ G) {z : E d} {r : ℝ} (hB : closedBall z r ⊆ U)
    (hsup : IsWeakSuperharmonicIn U (ball z r) ψ G) {φ : E d → ℝ} {Gφ : E d → E d}
    (hφ : MemH1Loc U φ Gφ) (hle : ∀ y ∈ U, ψ y ≤ φ y) (hout : ∀ y ∈ U \ ball z r, φ y = ψ y) :
    ∫⁻ y in ball z r, ENNReal.ofReal (‖G y‖ ^ 2) ≤
      ∫⁻ y in ball z r, ENNReal.ofReal (‖Gφ y‖ ^ 2) := by
  have h := hsup (fun y ↦ φ y - ψ y) (fun y ↦ Gφ y - G y) (hφ.sub hψ)
    (fun y hy ↦ sub_nonneg.2 (hle y hy)) (fun y hy ↦ by simp [hout y hy])
  have h' : ∫ y in ball z r, inner ℝ (G y) (G y - Gφ y) ≤ 0 := by
    have e : ∀ y, inner ℝ (G y) (G y - Gφ y) = -inner ℝ (G y) (Gφ y - G y) := by
      intro y; rw [← inner_neg_right, neg_sub]
    simp_rw [e]
    rw [integral_neg]
    linarith
  have := lintegral_norm_sq_le_sub_of_integral_inner_nonpos (hψ.memLp_grad_ball hB)
    ((hψ.sub hφ).memLp_grad_ball hB) h'
  simpa only [sub_sub_cancel] using this

/-- **Dirichlet minimizers between two obstacles are harmonic where the obstacles are weakly
sub/superharmonic** (harmonic replacement; Alt–Caffarelli (1981), §2). Let `1 ≤ d`, `B` bounded
with `closure B ⊆ U`, `0 ≤ ψ₁` on `U`, and `w` minimize `∫_B |∇φ|²` under `φ = g` off `B` and
`ψ₁ ≤ φ ≤ ψ₂`. If `closedBall z r ⊆ B`, `ψ₁` is weakly subharmonic and `ψ₂` weakly superharmonic
in `ball z r`, then `w` agrees a.e. in `ball z r` with a harmonic function. -/
theorem IsObstacleMinimizer.exists_harmonic_ae_eq_ball (hd : 1 ≤ d) {U B : Set (E d)}
    (hU : IsOpen U) (hBm : MeasurableSet B) (hBb : Bornology.IsBounded B)
    (hBU : closure B ⊆ U) {g ψ₁ ψ₂ w : E d → ℝ} {Gw G₁ G₂ : E d → E d}
    (hw : IsObstacleMinimizer U B (fun _ ↦ 0) g (fun y ↦ Icc (ψ₁ y) (ψ₂ y)) w Gw)
    (hψ₁ : MemH1Loc U ψ₁ G₁) (hψ₂ : MemH1Loc U ψ₂ G₂) (hψ₁0 : ∀ y ∈ U, 0 ≤ ψ₁ y)
    {z : E d} {r : ℝ} (hr : 0 < r) (hzB : closedBall z r ⊆ B)
    (hsub : IsWeakSubharmonicIn U (ball z r) ψ₁ G₁)
    (hsup : IsWeakSuperharmonicIn U (ball z r) ψ₂ G₂) :
    ∃ h : E d → ℝ, HarmonicOnNhd h (ball z r) ∧
      ∀ᵐ y ∂(volume.restrict (ball z r)), w y = h y := by
  classical
  set D := ball z r with hDdef
  have hDB : D ⊆ B := ball_subset_closedBall.trans hzB
  have hDU : closedBall z r ⊆ U := hzB.trans (subset_closure.trans hBU)
  have hDm : MeasurableSet D := measurableSet_ball
  have hK := hw.2.2.1
  have hw0 : ∀ y ∈ U, 0 ≤ w y := fun y hy ↦ (hψ₁0 y hy).trans (hK y hy).1
  obtain ⟨h, Gh, hH, hout, hharm, hpyth⟩ := exists_harmonicReplacement hd hU hw.1 hw0 hr hDU
  -- clamp from above: `h₁ = min h ψ₂`
  set h₁ : E d → ℝ := fun y ↦ min (h y) (ψ₂ y) with hh₁def
  set G₁' : E d → E d := fun y ↦ if ψ₂ y < h y then G₂ y else Gh y with hG₁'def
  have hh₁ : MemH1Loc U h₁ G₁' := hH.min hU hψ₂
  have hmax : MemH1Loc U (fun y ↦ max (ψ₂ y) (h y))
      (fun y ↦ if ψ₂ y < h y then Gh y else G₂ y) := hψ₂.max hU hH
  have step1 := hsup.lintegral_le hψ₂ hDU hmax (fun y _ ↦ le_max_left _ _)
    (fun y hy ↦ by simp only [hout y hy]; exact max_eq_left (hK y hy.1).2)
  have step1' : ∫⁻ y in D, ENNReal.ofReal (‖G₁' y‖ ^ 2) ≤
      ∫⁻ y in D, ENNReal.ofReal (‖Gh y‖ ^ 2) :=
    lintegral_norm_sq_ite_le (fun y ↦ ψ₂ y < h y) (hψ₂.memLp_grad_ball hDU).aestronglyMeasurable
      (hmax.memLp_grad_ball hDU).aestronglyMeasurable
      (lintegral_norm_sq_ne_top (hmax.memLp_grad_ball hDU)) step1
  -- clamp from below: `h₂ = max ψ₁ h₁`
  have hh₁out : ∀ y ∈ U \ D, h₁ y = w y := fun y hy ↦ by
    simp only [hh₁def, hout y hy]; exact min_eq_left (hK y hy.1).2
  set h₂ : E d → ℝ := fun y ↦ max (ψ₁ y) (h₁ y) with hh₂def
  set G₂o : E d → E d := fun y ↦ if ψ₁ y < h₁ y then G₁' y else G₁ y with hG₂odef
  have hh₂ : MemH1Loc U h₂ G₂o := hψ₁.max hU hh₁
  have hmin : MemH1Loc U (fun y ↦ min (ψ₁ y) (h₁ y))
      (fun y ↦ if h₁ y < ψ₁ y then G₁' y else G₁ y) := hψ₁.min hU hh₁
  have step2 := hsub.lintegral_le hψ₁ hDU hmin (fun y _ ↦ min_le_left _ _)
    (fun y hy ↦ by simp only [hh₁out y hy]; exact min_eq_left (hK y hy.1).1)
  have step2' : ∫⁻ y in D, ENNReal.ofReal (‖if h₁ y < ψ₁ y then G₁ y else G₁' y‖ ^ 2) ≤
      ∫⁻ y in D, ENNReal.ofReal (‖G₁' y‖ ^ 2) :=
    lintegral_norm_sq_ite_le (fun y ↦ h₁ y < ψ₁ y) (hψ₁.memLp_grad_ball hDU).aestronglyMeasurable
      (hmin.memLp_grad_ball hDU).aestronglyMeasurable
      (lintegral_norm_sq_ne_top (hmin.memLp_grad_ball hDU)) step2
  have hG₂o : ∫⁻ y in D, ENNReal.ofReal (‖G₂o y‖ ^ 2) =
      ∫⁻ y in D, ENNReal.ofReal (‖if h₁ y < ψ₁ y then G₁ y else G₁' y‖ ^ 2) := by
    have hst := (hψ₁.1.sub hh₁.1).ae_eq_zero_of_eq_zero hU
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans hDU) hst]
      with y hy
    simp only [hG₂odef]
    rcases lt_trichotomy (ψ₁ y) (h₁ y) with hlt | heq | hgt
    · simp [hlt, not_lt.2 hlt.le]
    · simp [heq, sub_eq_zero.1 (hy (sub_eq_zero.2 heq))]
    · simp [hgt, not_lt.2 hgt.le]
  -- minimality of `w` against `h₂`
  have hh₂out : ∀ y ∈ U \ D, h₂ y = w y := fun y hy ↦ by
    simp only [hh₂def, hh₁out y hy]; exact max_eq_right (hK y hy.1).1
  have hJ := hw.2.2.2 h₂ G₂o hh₂
    ((ae_restrict_iff' (hU.measurableSet.diff hBm)).2 (ae_of_all _ fun y hy ↦ by
      rw [hh₂out y ⟨hy.1, fun h ↦ hy.2 (hDB h)⟩]; exact hw.2.1 y hy))
    ((ae_restrict_iff' hU.measurableSet).2 (ae_of_all _ fun y hy ↦
      ⟨le_max_left _ _, max_le ((hK y hy).1.trans (hK y hy).2) (min_le_right _ _)⟩))
  rw [energyJ_zero, energyJ_zero, ← lintegral_inter_add_sdiff _ B hDm,
    ← lintegral_inter_add_sdiff (fun y ↦ ENNReal.ofReal (‖G₂o y‖ ^ 2)) B hDm,
    inter_eq_right.2 hDB] at hJ
  have hrest : ∫⁻ y in B \ D, ENNReal.ofReal (‖G₂o y‖ ^ 2) =
      ∫⁻ y in B \ D, ENNReal.ofReal (‖Gw y‖ ^ 2) := by
    have h1 := hh₂.1.ae_eq_off hU hw.1.1 (B := D)
      ((ae_restrict_iff' (hU.measurableSet.diff hDm)).2 (ae_of_all _ fun y hy ↦ hh₂out y hy))
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (sdiff_subset_sdiff_left (subset_closure.trans hBU)) h1] with y hy
    rw [hy]
  have hfinBD : ∫⁻ y in B \ D, ENNReal.ofReal (‖Gw y‖ ^ 2) ≠ ⊤ :=
    lintegral_norm_sq_ne_top ((hw.1.2 _ hBU hBb.isCompact_closure).2.mono_measure
      (Measure.restrict_mono (sdiff_subset.trans subset_closure) le_rfl))
  rw [hrest, ENNReal.add_le_add_iff_right hfinBD, hG₂o] at hJ
  have hle := hJ.trans (step2'.trans step1')
  -- Pythagoras
  rw [hpyth] at hle
  have hfinh : ∫⁻ y in D, ENNReal.ofReal (‖Gh y‖ ^ 2) ≠ ⊤ :=
    lintegral_norm_sq_ne_top (hH.memLp_grad_ball hDU)
  have hzero : ∫⁻ y in D, ENNReal.ofReal (‖Gw y - Gh y‖ ^ 2) = 0 := by
    have := (ENNReal.add_le_add_iff_left hfinh).1 (hle.trans (add_zero _).symm.le)
    exact le_antisymm this zero_le
  have hGeq : ∀ᵐ y ∂(volume.restrict D), Gw y - Gh y = 0 := by
    have hm : AEMeasurable (fun y ↦ ENNReal.ofReal (‖Gw y - Gh y‖ ^ 2)) (volume.restrict D) :=
      (((hw.1.sub hH).memLp_grad_ball hDU).aestronglyMeasurable.norm.aemeasurable.pow_const
        2).ennreal_ofReal
    filter_upwards [(lintegral_eq_zero_iff' hm).1 hzero] with y hy
    have h1 : ‖Gw y - Gh y‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hy
    have h2 : ‖Gw y - Gh y‖ = 0 := by nlinarith [norm_nonneg (Gw y - Gh y)]
    exact norm_eq_zero.1 h2
  -- Poincaré
  obtain ⟨C, hC, hP⟩ := integral_sq_le_of_ae_eq_zero_off_ball hd
  have hPw := hP U (fun y ↦ w y - h y) (fun y ↦ Gw y - Gh y) z r hU (hw.1.sub hH) hr hDU
    ((ae_restrict_iff' (hU.measurableSet.diff hDm)).2
      (ae_of_all _ fun y hy ↦ by simp [hout y hy]))
  have hG0 : ∫ y in D, ‖Gw y - Gh y‖ ^ 2 = 0 :=
    integral_eq_zero_of_ae (by filter_upwards [hGeq] with y hy; simp [hy])
  rw [hG0, mul_zero] at hPw
  have hint : Integrable (fun y ↦ (w y - h y) ^ 2) (volume.restrict D) :=
    (((hw.1.sub hH).2 _ hDU (isCompact_closedBall z r)).1.mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)).integrable_sq
  have hI0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).1
    (le_antisymm hPw (integral_nonneg fun _ ↦ sq_nonneg _))
  refine ⟨h, hharm, ?_⟩
  filter_upwards [hI0] with y hy
  have : w y - h y = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hy
  linarith

end

end EllipticBernoulli
