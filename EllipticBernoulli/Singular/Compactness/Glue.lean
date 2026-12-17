/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Variational
import EllipticBernoulli.Sobolev.Lipschitz
import EllipticBernoulli.Singular.Compactness.Lsc
import EllipticBernoulli.Sobolev.Energy
import EllipticBernoulli.Sobolev.Lattice
import EllipticBernoulli.Sobolev.Uniqueness
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Gluing a competitor across an annulus

The energy estimate behind the stability of minimality under locally uniform convergence
(Alt–Caffarelli 1981, §4.7). Let `w` be a local minimizer of `J(v, B) = ∫_B |∇v|² + |{v > 0} ∩ B|`
in `B_{ρ₀}(x)`, let `w` and `u` be `L`-Lipschitz on `B_{ρ₀}(x)` with `|w - u| ≤ δ` there, and let
`v ∈ H¹_loc(B_{ρ₀}(x))` agree with `u` a.e. off `B_r(x)`. For `r < ρ < ρ₀`:

* `energyJ_ball_le_glue`:
  `J(w, B_ρ) ≤ J(v, B_r) + ((L + δ / (ρ - r))² + 1) |B_ρ \ B_r|`.

## Proof

With the cutoff `η = clamp((ρ - |y - x|) / (ρ - r), 0, 1)` (`η = 1` on `B̄_r`, `η = 0` off `B_ρ`),
put `ψ = (1 - η) w + η u` and test the minimality of `w` on `B_ρ` with `ψ + (v - u)`, which equals
`w` a.e. off `B_ρ`. On `B_r` it equals `v`; on the open annulus `B_ρ \ B̄_r` it equals `ψ` a.e., and
`ψ` is `(L + δ / (ρ - r))`-Lipschitz on `B_{ρ₀}`. The sphere `∂B_r` is null. The positivity term on
the annulus is bounded by the volume of the annulus.
-/

open Set Filter Topology MeasureTheory Metric
open scoped Gradient NNReal ENNReal

namespace EllipticBernoulli

variable {d : ℕ}

/-- The cutoff `η = clamp((ρ - |y - x|) / (ρ - r), 0, 1)`. -/
private noncomputable def glueCutoff (x : E d) (r ρ : ℝ) (y : E d) : ℝ :=
  max 0 (min 1 ((ρ - dist y x) / (ρ - r)))

private theorem glueCutoff_nonneg (x : E d) (r ρ : ℝ) (y : E d) : 0 ≤ glueCutoff x r ρ y :=
  le_max_left _ _

private theorem glueCutoff_le_one (x : E d) (r ρ : ℝ) (y : E d) : glueCutoff x r ρ y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem glueCutoff_of_le {x : E d} {r ρ : ℝ} (hrρ : r < ρ) {y : E d}
    (hy : dist y x ≤ r) : glueCutoff x r ρ y = 1 := by
  have h : 1 ≤ (ρ - dist y x) / (ρ - r) := by
    rw [le_div_iff₀ (sub_pos.2 hrρ)]; linarith
  simp [glueCutoff, min_eq_left h]

private theorem glueCutoff_of_ge {x : E d} {r ρ : ℝ} (hrρ : r < ρ) {y : E d}
    (hy : ρ ≤ dist y x) : glueCutoff x r ρ y = 0 := by
  have h : (ρ - dist y x) / (ρ - r) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 hrρ).le
  simp [glueCutoff, min_le_of_right_le h]

private theorem abs_glueCutoff_sub_le {x : E d} {r ρ : ℝ} (hrρ : r < ρ) (a b : E d) :
    |glueCutoff x r ρ a - glueCutoff x r ρ b| ≤ dist a b / (ρ - r) := by
  have hpos : 0 < ρ - r := sub_pos.2 hrρ
  have h1 : |(ρ - dist a x) / (ρ - r) - (ρ - dist b x) / (ρ - r)| ≤ dist a b / (ρ - r) := by
    rw [← sub_div, abs_div, abs_of_pos hpos]
    refine div_le_div_of_nonneg_right ?_ hpos.le
    rw [show ρ - dist a x - (ρ - dist b x) = dist b x - dist a x by ring, abs_sub_comm]
    exact abs_dist_sub_le a b x
  refine (abs_max_sub_max_le_max _ _ _ _).trans
    (max_le (by simp only [sub_self, abs_zero]; positivity) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans
    (max_le (by simp only [sub_self, abs_zero]; positivity) h1)

/-- **The glued competitor.** Let `w` be a local minimizer of `J` in `B_{ρ₀}(x)`, let `w` and `u`
be `L`-Lipschitz on `B_{ρ₀}(x)` with `|w - u| ≤ δ` there, and let `v ∈ H¹_loc(B_{ρ₀}(x))` with
`v = u` a.e. on `B_{ρ₀}(x) \ B_r(x)`. Then for `0 < r < ρ < ρ₀`,
`J(w, B_ρ(x)) ≤ J(v, B_r(x)) + ((L + δ / (ρ - r))² + 1) |B_ρ(x) \ B_r(x)|`
(Alt–Caffarelli 1981, §4.7). -/
public theorem energyJ_ball_le_glue {x : E d} {r ρ ρ₀ : ℝ} (hr : 0 < r) (hrρ : r < ρ)
    (hρρ₀ : ρ < ρ₀)
    {w u v : E d → ℝ} {Gv : E d → E d} {L : ℝ≥0} {δ : ℝ}
    (hmin : IsLocalEnergyMinimizer (ball x ρ₀) (fun _ ↦ 1) w)
    (hw : LipschitzOnWith L w (ball x ρ₀)) (hu : LipschitzOnWith L u (ball x ρ₀))
    (hδ : ∀ y ∈ ball x ρ₀, |w y - u y| ≤ δ) (hv : MemH1Loc (ball x ρ₀) v Gv)
    (hvu : ∀ᵐ y ∂(volume.restrict (ball x ρ₀ \ ball x r)), v y = u y) :
    energyJ (ball x ρ) (fun _ ↦ 1) w (∇ w) ≤
      energyJ (ball x r) (fun _ ↦ 1) v Gv +
        ENNReal.ofReal (((L : ℝ) + δ / (ρ - r)) ^ 2 + 1) * volume (ball x ρ \ ball x r) := by
  have hpos : 0 < ρ - r := sub_pos.2 hrρ
  have hρ0 : 0 < ρ := hr.trans hrρ
  have hρ₀ : 0 < ρ₀ := hρ0.trans hρρ₀
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ x (mem_ball_self hρ₀))
  set η := glueCutoff x r ρ with hη
  set ψ : E d → ℝ := fun y ↦ (1 - η y) * w y + η y * u y with hψ
  set M : ℝ := (L : ℝ) + δ / (ρ - r) with hM
  have hM0 : 0 ≤ M := by positivity
  -- `ψ` is `M`-Lipschitz on `B_{ρ₀}`
  have hψL : LipschitzOnWith (Real.toNNReal M) ψ (ball x ρ₀) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    rw [Real.coe_toNNReal _ hM0, Real.dist_eq]
    have hwab : |w a - w b| ≤ L * dist a b := by
      rw [← Real.dist_eq]; exact hw.dist_le_mul a ha b hb
    have huab : |u a - u b| ≤ L * dist a b := by
      rw [← Real.dist_eq]; exact hu.dist_le_mul a ha b hb
    have hηab := abs_glueCutoff_sub_le (x := x) hrρ a b
    have hη0 := glueCutoff_nonneg x r ρ a
    have hη1 := glueCutoff_le_one x r ρ a
    have hbδ : |u b - w b| ≤ δ := by rw [abs_sub_comm]; exact hδ b hb
    have hid : ψ a - ψ b = (1 - η a) * (w a - w b) + η a * (u a - u b) +
        (η a - η b) * (u b - w b) := by simp only [hψ]; ring
    rw [hid]
    calc |(1 - η a) * (w a - w b) + η a * (u a - u b) + (η a - η b) * (u b - w b)|
        ≤ (1 - η a) * |w a - w b| + η a * |u a - u b| + |η a - η b| * |u b - w b| := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_))
            (abs_mul _ _).le)
          · rw [abs_mul, abs_of_nonneg (by linarith)]
          · rw [abs_mul, abs_of_nonneg hη0]
      _ ≤ (1 - η a) * (L * dist a b) + η a * (L * dist a b) +
            dist a b / (ρ - r) * δ := by
          gcongr
      _ = M * dist a b := by rw [hM]; ring
  have hψloc := locallyLipschitzOn_of_lipschitzOnWith hψL
  have hψ1 := memH1Loc_gradient_of_locallyLipschitzOn isOpen_ball hψloc
  have hu1 := memH1Loc_gradient_of_locallyLipschitzOn isOpen_ball
    (locallyLipschitzOn_of_lipschitzOnWith hu)
  have hw1 := memH1Loc_gradient_of_locallyLipschitzOn isOpen_ball
    (locallyLipschitzOn_of_lipschitzOnWith hw)
  -- the competitor `ψ + (v - u)`
  set vw : E d → ℝ := fun y ↦ ψ y + (v y - u y) with hvw
  set G : E d → E d := fun y ↦ ∇ ψ y + (Gv y - ∇ u y) with hG
  have hH1 : MemH1Loc (ball x ρ₀) vw G := hψ1.add (hv.sub hu1)
  -- minimality of `w` on `B_ρ`
  obtain ⟨Gw, hGw, hm⟩ := hmin
  have hBρ : closedBall x ρ ⊆ ball x ρ₀ := closedBall_subset_ball hρρ₀
  have hρsub : ball x ρ ⊆ ball x ρ₀ := ball_subset_closedBall.trans hBρ
  have hrsub : ball x r ⊆ ball x ρ₀ := (ball_subset_ball hrρ.le).trans hρsub
  have hGwae : ∀ᵐ y ∂(volume.restrict (ball x ρ₀)), Gw y = ∇ w y :=
    hGw.1.ae_eq_of_eqOn isOpen_ball isOpen_ball subset_rfl hw1.1 fun _ _ ↦ rfl
  -- `vw = w` a.e. off `B_ρ`
  have hout : ∀ᵐ y ∂(volume.restrict (ball x ρ₀ \ ball x ρ)), vw y = w y := by
    have h := ae_restrict_of_ae_restrict_of_subset
      (sdiff_subset_sdiff_right (ball_subset_ball hrρ.le)) hvu
    rw [ae_restrict_iff' (measurableSet_ball.diff measurableSet_ball)] at h ⊢
    filter_upwards [h] with y hy hyA
    have hη0 : η y = 0 := glueCutoff_of_ge hrρ (not_lt.1 hyA.2)
    simp only [hvw, hψ, hη0, hy hyA]
    ring
  have hle := (hm x ρ hρ0 hBρ).2.2.2 vw G hH1 hout (ae_of_all _ fun _ ↦ mem_univ _)
  rw [energyJ_congr (fun _ _ ↦ rfl) (ae_restrict_of_ae_restrict_of_subset hρsub hGwae)] at hle
  rw [energyJ_split measurableSet_ball measurableSet_ball (ball_subset_ball hrρ.le) _ vw G] at hle
  refine hle.trans (add_le_add (le_of_eq ?_) ?_)
  · -- on `B_r`, the competitor is `v`
    have heq : EqOn vw v (ball x r) := fun y hy ↦ by
      have hη1 : η y = 1 := glueCutoff_of_le hrρ (mem_ball.1 hy).le
      simp only [hvw, hψ, hη1]
      ring
    exact energyJ_congr heq
      (hH1.1.ae_eq_of_eqOn isOpen_ball isOpen_ball hrsub (hv.1) heq)
  · -- on the annulus, `|G| ≤ M` a.e.
    set W : Set (E d) := ball x ρ \ closedBall x r with hW
    have hWo : IsOpen W := isOpen_ball.sdiff isClosed_closedBall
    have hWsub : W ⊆ ball x ρ₀ \ ball x r :=
      sdiff_subset_sdiff hρsub ball_subset_closedBall
    have hGv : ∀ᵐ y ∂(volume.restrict W), Gv y = ∇ u y :=
      hv.1.ae_eq_of_ae_eq_on hWo (hWsub.trans sdiff_subset) hu1.1
        (ae_restrict_of_ae_restrict_of_subset hWsub hvu)
    have hGv' : ∀ᵐ y, y ∈ W → Gv y = ∇ u y := (ae_restrict_iff' hWo.measurableSet).1 hGv
    have hmemW : ∀ᵐ y ∂(volume.restrict (ball x ρ \ ball x r)), y ∈ W := by
      have hs : ∀ᵐ y ∂(volume : Measure (E d)), y ∉ sphere x r :=
        measure_eq_zero_iff_ae_notMem.1 (volume_sphere_eq_zero_of_pos x hr)
      rw [ae_restrict_iff' (measurableSet_ball.diff measurableSet_ball)]
      filter_upwards [hs] with y hy hyA
      refine ⟨hyA.1, fun hyr ↦ hyA.2 ?_⟩
      exact mem_ball.2 (lt_of_le_of_ne (mem_closedBall.1 hyr) fun h ↦ hy (mem_sphere.2 h))
    have hbd : ∀ᵐ y ∂(volume.restrict (ball x ρ \ ball x r)),
        ENNReal.ofReal (‖G y‖ ^ 2 + (fun _ ↦ (1 : ℝ)) y ^ 2 *
          (posSet vw (ball x ρ \ ball x r)).indicator 1 y) ≤ ENNReal.ofReal (M ^ 2 + 1) := by
      filter_upwards [hmemW, ae_restrict_of_ae hGv'] with y hyW hyG
      refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
      · have hG' : G y = ∇ ψ y := by simp only [hG, hyG hyW, sub_self, add_zero]
        rw [hG']
        have hn : ‖∇ ψ y‖ ≤ M := by
          rw [norm_gradient_eq_norm_fderiv]
          have := norm_fderiv_le_of_lipschitzOn ℝ
            (isOpen_ball.mem_nhds (hWsub hyW).1) hψL
          rwa [Real.coe_toNNReal _ hM0] at this
        exact pow_le_pow_left₀ (norm_nonneg _) hn 2
      · rw [one_pow, one_mul]
        exact indicator_le_self' (fun _ _ ↦ zero_le_one) y |>.trans (by simp)
    calc energyJ (ball x ρ \ ball x r) (fun _ ↦ 1) vw G
        ≤ ∫⁻ _ in ball x ρ \ ball x r, ENNReal.ofReal (M ^ 2 + 1) := lintegral_mono_ae hbd
      _ = _ := by rw [setLIntegral_const]

end EllipticBernoulli
