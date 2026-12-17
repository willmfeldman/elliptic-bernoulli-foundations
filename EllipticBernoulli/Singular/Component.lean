/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Variational
public import EllipticBernoulli.Basic.Setting
public import Mathlib.Topology.Connected.LocallyConnected
import EllipticBernoulli.Singular.Lipschitz
import EllipticBernoulli.Variational.OneSided
import EllipticBernoulli.Viscosity.Harmonic
import EllipticBernoulli.Viscosity.Basic
import EllipticBernoulli.Lipschitz.Estimate
import EllipticBernoulli.Nondegeneracy.Minimizer
import EllipticBernoulli.Harmonic.Harnack
import EllipticBernoulli.Hodograph.Flat
import EllipticBernoulli.Sobolev.Energy
import EllipticBernoulli.Sobolev.Lattice
import EllipticBernoulli.Sobolev.Lipschitz
import EllipticBernoulli.Sobolev.Uniqueness
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Positive-phase balls in a connected component (recentred ESV Lemma 2.2)

Let `u ≥ 0` be a continuous local minimizer (`Q ≡ 1`) in the open set `U`, and let
`Ω' = connectedComponentIn (posSet u U) x₀` be a connected component of `{u > 0}`.

## Main results

* `IsLocalEnergyMinimizer.isDownwardMinimizer_indicator`: the zero extension `w = 1_{Ω'} u` of
  `u` from one component is a downward minimizer in `U`. (It is in general not a minimizer for
  upward competitors; downward minimality is what non-degeneracy needs.)
* `exists_ball_subset_component`: if `x ∈ closure Ω'` and `B̄_{2r}(x) ⊆ U`, there is a ball
  `B_{cr}(y) ⊆ Ω' ∩ B_r(x)` on which `u ≥ c r`, with `c = c(d) > 0`. This is
  Edelen–Spolaor–Velichkov, Lemma 2.2 (lower bound), recentred at an arbitrary point of
  `closure Ω'` (gap (a) of the reading note).

## Proof of downward minimality

Let `u₂ = u − w`, which vanishes on the open set `Ω'`. For a competitor `v ≤ w` with `v = w` off
`B`, put `ũ = v⁺ + u₂`; then `ũ = u` off `B`. A.e. on `B`: `{v > 0} ⊆ {w > 0} = Ω'`, where
`∇u₂ = 0`; and `∇w = 0` on `{w = 0}` (Stampacchia). Hence `J(ũ) ≤ J(v⁺) + J(u₂)` and
`J(u) ≥ J(w) + J(u₂)`, and minimality of `u` gives `J(w) ≤ J(v⁺) ≤ J(v)`.

Dimension: `2 ≤ d` (non-degeneracy).
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped ENNReal NNReal

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-! ### Topology of a component -/

/-- A point of `F` in the closure of a component of the open set `F` lies in that component. -/
theorem mem_connectedComponentIn_of_mem_closure {F : Set (E d)} (hF : IsOpen F) {x₀ z : E d}
    (hz : z ∈ closure (connectedComponentIn F x₀)) (hzF : z ∈ F) :
    z ∈ connectedComponentIn F x₀ := by
  have hO : IsOpen (connectedComponentIn F z) := hF.connectedComponentIn
  obtain ⟨p, hpO, hpΩ⟩ := mem_closure_iff.1 hz _ hO (mem_connectedComponentIn hzF)
  rw [connectedComponentIn_eq hpΩ, ← connectedComponentIn_eq hpO]
  exact mem_connectedComponentIn hzF

/-- A preconnected subset of `F` meeting a component of `F` lies in that component. -/
theorem subset_connectedComponentIn_of_meets {F S : Set (E d)} {x₀ y : E d}
    (hS : IsPreconnected S) (hSF : S ⊆ F) (hy : y ∈ S) (hyΩ : y ∈ connectedComponentIn F x₀) :
    S ⊆ connectedComponentIn F x₀ := by
  rw [connectedComponentIn_eq hyΩ]
  exact hS.subset_connectedComponentIn hy hSF

/-- **Lipschitz bound for a zero extension.** If `u` is `K`-Lipschitz on a convex `S`, `Ω` is
open and `u` vanishes at the points of `S ∩ closure Ω` outside `Ω`, then `1_Ω u` is
`K`-Lipschitz on `S`. -/
theorem LipschitzOnWith.indicator_of_convex {S Ω : Set (E d)} (hS : Convex ℝ S) (hΩ : IsOpen Ω)
    {u : E d → ℝ} {K : ℝ≥0} (hu : LipschitzOnWith K u S)
    (hzero : ∀ c ∈ S, c ∈ closure Ω → c ∉ Ω → u c = 0) :
    LipschitzOnWith K (Ω.indicator u) S := by
  -- the mixed case
  have key : ∀ a ∈ S, ∀ b ∈ S, a ∈ Ω → b ∉ Ω → |u a| ≤ K * dist a b := by
    intro a ha b hb haΩ hbΩ
    have hseg : segment ℝ a b ⊆ S := hS.segment_subset ha hb
    obtain ⟨c, hc, hcΩ, hccl⟩ : ∃ c ∈ segment ℝ a b, c ∉ Ω ∧ c ∈ closure Ω := by
      by_contra hne
      push Not at hne
      obtain ⟨c, -, hc1, hc2⟩ := (convex_segment a b).isPreconnected Ω (closure Ω)ᶜ hΩ
        isClosed_closure.isOpen_compl (fun c hc ↦ by
          by_cases hcΩ : c ∈ Ω
          · exact Or.inl hcΩ
          · exact Or.inr (hne c hc hcΩ)) ⟨a, left_mem_segment ℝ a b, haΩ⟩
        ⟨b, right_mem_segment ℝ a b, hne b (right_mem_segment ℝ a b) hbΩ⟩
      exact hc2 (subset_closure hc1)
    have huc : u c = 0 := hzero c (hseg hc) hccl hcΩ
    have h1 := hu.dist_le_mul a ha c (hseg hc)
    rw [Real.dist_eq, huc, sub_zero] at h1
    have h2 : dist a c ≤ dist a b := by
      have := dist_add_dist_of_mem_segment hc
      linarith [dist_nonneg (x := c) (y := b)]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 K.2)
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  rw [Real.dist_eq]
  by_cases haΩ : a ∈ Ω <;> by_cases hbΩ : b ∈ Ω
  · rw [indicator_of_mem haΩ, indicator_of_mem hbΩ, ← Real.dist_eq]
    exact hu.dist_le_mul a ha b hb
  · rw [indicator_of_mem haΩ, indicator_of_notMem hbΩ, sub_zero]
    exact key a ha b hb haΩ hbΩ
  · rw [indicator_of_notMem haΩ, indicator_of_mem hbΩ, zero_sub, abs_neg, dist_comm]
    exact key b hb a ha hbΩ haΩ
  · rw [indicator_of_notMem haΩ, indicator_of_notMem hbΩ, sub_zero, abs_zero]
    positivity

/-! ### The zero extension from one component -/

/-- **The zero extension from one component is a downward minimizer.** Let `u ≥ 0` be a
continuous local minimizer (`Q ≡ 1`) in the open set `U` and `Ω' = connectedComponentIn
(posSet u U) x₀`. Then `1_{Ω'} u` is locally Lipschitz on `U` and a downward minimizer in `U`. -/
theorem IsLocalEnergyMinimizer.isDownwardMinimizer_indicator {U : Set (E d)} {u : E d → ℝ}
    (hU : IsOpen U) (hc : ContinuousOn u U) (hnn : ∀ y ∈ U, 0 ≤ u y)
    (hmin : IsLocalEnergyMinimizer U (fun _ ↦ 1) u) (x₀ : E d) :
    LocallyLipschitzOn U ((connectedComponentIn (posSet u U) x₀).indicator u) ∧
      IsDownwardMinimizer U (fun _ ↦ 1) ((connectedComponentIn (posSet u U) x₀).indicator u) := by
  classical
  set F := posSet u U with hFdef
  set Ω := connectedComponentIn F x₀ with hΩdef
  set w := Ω.indicator u with hwdef
  have hF : IsOpen F := isOpen_posSet hU hc
  have hΩ : IsOpen Ω := hF.connectedComponentIn
  have hΩF : Ω ⊆ F := connectedComponentIn_subset _ _
  have hΩU : Ω ⊆ U := fun y hy ↦ (hΩF hy).1
  have hvisc : IsViscSolution U (fun _ ↦ 1) u :=
    IsLocalEnergyMinimizer.isViscSolution hU continuousOn_const (fun _ _ ↦ zero_le_one) hc hnn
      hmin
  have hH : HarmonicOnNhd u F := IsViscSolution.harmonicOnNhd_posSet hU hvisc
  have hlip : LocallyLipschitzOn U u := locallyLipschitzOn_of_isViscSolution hU continuousOn_const
    hvisc
  have hzero : ∀ c ∈ U, c ∈ closure Ω → c ∉ Ω → u c = 0 := fun c hcU hccl hcΩ ↦
    le_antisymm (not_lt.1 fun hpos ↦ hcΩ
      (mem_connectedComponentIn_of_mem_closure hF hccl ⟨hcU, hpos⟩)) (hnn c hcU)
  have hwu : ∀ y ∈ Ω, w y = u y := fun y hy ↦ indicator_of_mem hy u
  have hw0 : ∀ y, 0 ≤ w y := fun y ↦ by
    by_cases hy : y ∈ Ω
    · rw [hwu y hy]; exact hnn y (hΩU hy)
    · rw [hwdef, indicator_of_notMem hy]
  -- `w` is locally Lipschitz
  have hwlip : LocallyLipschitzOn U w := by
    intro p hp
    obtain ⟨K, t, ht, hK⟩ := hlip hp
    obtain ⟨ε₁, hε₁, hε₁t⟩ := Metric.mem_nhdsWithin_iff.1 ht
    obtain ⟨ε₂, hε₂, hε₂U⟩ := Metric.isOpen_iff.1 hU p hp
    set δ := min ε₁ ε₂
    have hδ : 0 < δ := lt_min hε₁ hε₂
    have hδU : ball p δ ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hε₂U
    have hδt : ball p δ ⊆ t := fun y hy ↦
      hε₁t ⟨ball_subset_ball (min_le_left _ _) hy, hδU hy⟩
    refine ⟨K, ball p δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hδ), ?_⟩
    exact LipschitzOnWith.indicator_of_convex (convex_ball p δ) hΩ (LipschitzOnWith.mono hK hδt)
      fun c hc ↦ hzero c (hδU hc)
  refine ⟨hwlip, ?_⟩
  have hpos : posSet w U = Ω := by
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ ⟨hΩU hy, by rw [hwu y hy]; exact (hΩF hy).2⟩⟩
    by_contra hyΩ
    have : w y = 0 := by rw [hwdef, indicator_of_notMem hyΩ]
    exact (lt_irrefl 0) (this ▸ hy.2)
  refine ⟨⟨_, memH1Loc_gradient_of_locallyLipschitzOn hU hwlip⟩, hpos ▸ hΩ,
    hpos ▸ ((hH.contDiffOn.mono hΩF).congr hwu), hpos ▸ fun y hy ↦ ?_, ?_⟩
  · have heq : w =ᶠ[𝓝 y] u := eventually_of_mem (hΩ.mem_nhds hy) hwu
    rw [(laplacian_congr_nhds heq).eq_of_nhds]
    exact (hH y (hΩF hy)).2.eq_of_nhds
  -- the energy inequality
  intro z r hr hB Gw v Gv hGw hv hvle hvout
  obtain ⟨Gu, hGu, hm⟩ := hmin
  set B := ball z r with hBdef
  have hBU : B ⊆ U := ball_subset_closedBall.trans hB
  set u₂ : E d → ℝ := fun y ↦ u y - w y with hu₂
  set G₂ : E d → E d := fun y ↦ Gu y - Gw y with hG₂def
  have hG₂ : MemH1Loc U u₂ G₂ := hGu.sub hGw
  set vp : E d → ℝ := fun y ↦ max (v y) 0 with hvp
  set Gp : E d → E d := {y | 0 < v y}.indicator Gv with hGpdef
  have hGp : MemH1Loc U vp Gp := memH1Loc_posPart hU hv
  have hGt : MemH1Loc U (fun y ↦ vp y + u₂ y) (fun y ↦ Gp y + G₂ y) := hGp.add hG₂
  have hout : ∀ᵐ y ∂(volume.restrict (U \ B)), vp y + u₂ y = u y := by
    filter_upwards [hvout] with y hy
    simp only [hvp, hu₂, hy, max_eq_left (hw0 y)]
    ring
  have hle := (hm z r hr hB).2.2.2 _ _ hGt hout (ae_of_all _ fun _ ↦ mem_univ _)
  -- a.e. facts on `B`
  have f1 : ∀ᵐ y ∂(volume.restrict B), y ∈ Ω → G₂ y = 0 := by
    have h := hG₂.1.ae_eq_zero_of_ae_eq_zero_on hΩ hΩU ((ae_restrict_iff' hΩ.measurableSet).2
      (ae_of_all _ fun y hy ↦ by simp only [hu₂, hwu y hy, sub_self]))
    exact ae_restrict_of_ae ((ae_restrict_iff' hΩ.measurableSet).1 h)
  have f2 : ∀ᵐ y ∂(volume.restrict B), w y = 0 → Gw y = 0 :=
    ae_restrict_of_ae_restrict_of_subset hBU (hGw.1.ae_eq_zero_of_eq_zero hU)
  have f3 : ∀ᵐ y ∂(volume.restrict B), v y ≤ w y := ae_restrict_of_ae_restrict_of_subset hBU hvle
  have hBm : MeasurableSet B := measurableSet_ball
  rw [energyJ_eq_lintegral_indicator_Ioi hBm, energyJ_eq_lintegral_indicator_Ioi hBm] at hle
  -- `J(w) + J(u₂) ≤ J(u)`
  have hA : energyJ B (fun _ ↦ 1) w Gw + energyJ B (fun _ ↦ 1) u₂ G₂ ≤
      ∫⁻ y in B, ENNReal.ofReal (‖Gu y‖ ^ 2 +
        (fun _ ↦ (1 : ℝ)) y ^ 2 * (Ioi (0 : ℝ)).indicator 1 (u y)) := by
    rw [energyJ_eq_lintegral_indicator_Ioi hBm, energyJ_eq_lintegral_indicator_Ioi hBm]
    refine (le_lintegral_add _ _).trans (lintegral_mono_ae ?_)
    filter_upwards [f1, f2] with y h1 h2
    by_cases hyΩ : y ∈ Ω
    · have hG : G₂ y = 0 := h1 hyΩ
      have hGu' : Gu y = Gw y := sub_eq_zero.1 hG
      simp [hu₂, hwu y hyΩ, hG, hGu']
    · have hwy : w y = 0 := by rw [hwdef, indicator_of_notMem hyΩ]
      have hG : Gw y = 0 := h2 hwy
      simp [hu₂, hG₂def, hwy, hG]
  -- `J(ũ) ≤ J(v⁺) + J(u₂)`
  have hGpm : AEMeasurable Gp (volume.restrict B) :=
    (hGp.2 _ hB (isCompact_closedBall z r)).2.aestronglyMeasurable.aemeasurable.mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)
  have hvpm : AEMeasurable vp (volume.restrict B) :=
    (hGp.2 _ hB (isCompact_closedBall z r)).1.aestronglyMeasurable.aemeasurable.mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)
  have hBt : ∫⁻ y in B, ENNReal.ofReal (‖Gp y + G₂ y‖ ^ 2 +
        (fun _ ↦ (1 : ℝ)) y ^ 2 * (Ioi (0 : ℝ)).indicator 1 (vp y + u₂ y)) ≤
      energyJ B (fun _ ↦ 1) vp Gp + energyJ B (fun _ ↦ 1) u₂ G₂ := by
    have hmeas : AEMeasurable (fun y ↦ ENNReal.ofReal (‖Gp y‖ ^ 2 +
        (1 : ℝ) ^ 2 * (Ioi (0 : ℝ)).indicator 1 (vp y))) (volume.restrict B) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((hGpm.norm.pow_const 2).add (aemeasurable_const.mul
          ((measurable_const.indicator measurableSet_Ioi).comp_aemeasurable hvpm)))
    rw [energyJ_eq_lintegral_indicator_Ioi hBm, energyJ_eq_lintegral_indicator_Ioi hBm,
      ← lintegral_add_left' hmeas]
    refine lintegral_mono_ae ?_
    filter_upwards [f1, f3] with y h1 h3
    by_cases hv0 : 0 < v y
    · have hyΩ : y ∈ Ω := by
        by_contra hyΩ
        have : w y = 0 := by rw [hwdef, indicator_of_notMem hyΩ]
        linarith
      have hG : G₂ y = 0 := h1 hyΩ
      have hu₂0 : u₂ y = 0 := by simp only [hu₂, hwu y hyΩ, sub_self]
      simp only [hG, hu₂0, add_zero]
      exact le_self_add
    · have hGp0 : Gp y = 0 := by
        rw [hGpdef, indicator_of_notMem (show y ∉ {y | 0 < v y} from hv0)]
      have hvp0 : vp y = 0 := by simp only [hvp]; exact max_eq_right (not_lt.1 hv0)
      simp only [hGp0, hvp0, zero_add]
      exact le_add_self
  -- conclude
  have hfin : energyJ B (fun _ ↦ 1) u₂ G₂ ≠ ⊤ := by
    have hcl : closure B ⊆ closedBall z r := closure_ball_subset_closedBall
    exact (energyJ_lt_top hG₂ ((isCompact_closedBall z r).of_isClosed_subset isClosed_closure hcl)
      (hcl.trans hB) (CQ := 1) fun _ _ ↦ by simp).ne
  have := hA.trans (hle.trans hBt)
  exact ((ENNReal.add_le_add_iff_right hfin).1 this).trans (energyJ_posPart_le _ _ _ _)

/-! ### Positive-phase balls -/

/-- **Positive-phase balls in a component** (Edelen–Spolaor–Velichkov, Lemma 2.2, recentred).
For `2 ≤ d` there is `c = c(d) > 0` such that: if `u ≥ 0` is a continuous local minimizer
(`Q ≡ 1`) in the open set `U`, `Ω' = connectedComponentIn (posSet u U) x₀`, `x ∈ closure Ω'` and
`B̄_{2r}(x) ⊆ U`, then there is `y` with `B_{cr}(y) ⊆ Ω' ∩ B_r(x)` and `u ≥ c r` on `B_{cr}(y)`.

Case A (`u` vanishes in `B̄_{r/4}(x)`): non-degeneracy of `1_{Ω'} u` gives `y ∈ Ω'` with
`u(y) ≥ c_d r/8`, and the universal Lipschitz bound keeps `u` large on a ball around `y`, which
stays in `Ω'` by connectedness. Case B (`u > 0` on `B̄_{r/4}(x)`): `B_{r/4}(x) ⊆ Ω'`, and
non-degeneracy plus Harnack's inequality give the ball. -/
theorem exists_ball_subset_component (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (U : Set (E d)) (u : E d → ℝ) (x₀ x : E d) (r : ℝ), IsOpen U →
      ContinuousOn u U → (∀ y ∈ U, 0 ≤ u y) → IsLocalEnergyMinimizer U (fun _ ↦ 1) u →
      x ∈ closure (connectedComponentIn (posSet u U) x₀) → 0 < r → closedBall x (2 * r) ⊆ U →
      ∃ y : E d, ball y (c * r) ⊆ connectedComponentIn (posSet u U) x₀ ∩ ball x r ∧
        ∀ z ∈ ball y (c * r), c * r ≤ u z := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C₅, hC₅, hLipThm⟩ := IsLocalEnergyMinimizer.lipschitzOnWith_of_exists_zero (d := d) hd1
  set L := max C₅ 1 with hLdef
  have hL1 : 1 ≤ L := le_max_right _ _
  have hL0 : 0 < L := by linarith
  set cn : ℝ := 1 / (8 * d * Real.exp ((d : ℝ) / 2)) with hcn
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hcn0 : 0 < cn := by positivity
  have hcn1 : cn ≤ 1 := by
    rw [hcn, div_le_one (by positivity)]
    have := Real.one_le_exp (show (0 : ℝ) ≤ d / 2 by positivity)
    nlinarith
  set H : ℝ := ((3 : ℝ) ^ d) ^ 8 with hH
  have hH1 : 1 ≤ H := one_le_pow₀ (one_le_pow₀ (by norm_num))
  set c := min (cn / (16 * L)) (min (1 / 16) (cn / (8 * H))) with hc
  have hc0 : 0 < c := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hc1 : c ≤ cn / (16 * L) := min_le_left _ _
  have hc2 : c ≤ 1 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c ≤ cn / (8 * H) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc0, ?_⟩
  intro U u x₀ x r hU hc hnn hmin hx hr hB
  set F := posSet u U with hFdef
  set Ω := connectedComponentIn F x₀ with hΩdef
  have hF : IsOpen F := isOpen_posSet hU hc
  have hΩF : Ω ⊆ F := connectedComponentIn_subset _ _
  have hvisc : IsViscSolution U (fun _ ↦ 1) u :=
    IsLocalEnergyMinimizer.isViscSolution hU continuousOn_const (fun _ _ ↦ zero_le_one) hc hnn
      hmin
  have hHarm : HarmonicOnNhd u F := IsViscSolution.harmonicOnNhd_posSet hU hvisc
  have hlip : LocallyLipschitzOn U u := locallyLipschitzOn_of_isViscSolution hU continuousOn_const
    hvisc
  have hr8U : closedBall x (r / 8) ⊆ U := (closedBall_subset_closedBall (by linarith)).trans hB
  have hcr : c * r ≤ r / 16 := by nlinarith
  by_cases hzero : ∃ z ∈ closedBall x (r / 4), u z = 0
  · -- Case A: the zero extension from `Ω` is non-degenerate
    obtain ⟨hLip, -⟩ := hLipThm U u x (r / 4) hU hc hnn hmin (by positivity) hzero
      ((closedBall_subset_closedBall (by linarith)).trans hB)
    obtain ⟨hwlip, hdm⟩ := hmin.isDownwardMinimizer_indicator hU hc hnn x₀
    have hposw : posSet (Ω.indicator u) U = Ω := by
      ext y
      refine ⟨fun hy ↦ ?_, fun hy ↦ ⟨(hΩF hy).1, by rw [indicator_of_mem hy]; exact (hΩF hy).2⟩⟩
      by_contra hyΩ
      have := hy.2
      rw [indicator_of_notMem hyΩ] at this
      exact lt_irrefl 0 this
    have hw0 : ∀ y ∈ U, 0 ≤ Ω.indicator u y := fun y hy ↦ by
      by_cases h : y ∈ Ω
      · rw [indicator_of_mem h]; exact hnn y hy
      · rw [indicator_of_notMem h]
    obtain ⟨y, hy, hwy⟩ := IsDownwardMinimizer.exists_le_of_closedBall_subset hd1 hU hdm hwlip hw0
      one_pos (fun _ _ ↦ le_rfl) ⟨1, fun _ _ ↦ le_rfl⟩ measurable_const x (hposw ▸ hx) (r / 8)
      (by positivity) hr8U
    have hwy' : cn * (r / 8) ≤ Ω.indicator u y := by rw [hcn]; simpa using hwy
    have hyΩ : y ∈ Ω := by
      by_contra hyΩ
      rw [indicator_of_notMem hyΩ] at hwy'
      have : 0 < cn * (r / 8) := by positivity
      linarith
    rw [indicator_of_mem hyΩ] at hwy'
    have hyx : dist y x ≤ r / 8 := mem_closedBall.1 hy
    have hball : ball y (c * r) ⊆ ball x (r / 4) := fun z hz ↦ by
      rw [mem_ball] at hz ⊢
      linarith [dist_triangle z y x]
    have hyb : y ∈ ball x (r / 4) := mem_ball.2 (by linarith)
    have hlow : ∀ z ∈ ball y (c * r), cn * r / 16 ≤ u z := by
      intro z hz
      have h1 := hLip.dist_le_mul z (hball hz) y hyb
      rw [Real.dist_eq, Real.coe_toNNReal _ hC₅] at h1
      have h2 : C₅ * dist z y ≤ L * (c * r) :=
        mul_le_mul (le_max_left _ _) (mem_ball.1 hz).le dist_nonneg hL0.le
      have h3 : L * (c * r) ≤ cn * r / 16 := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc1 hr.le) hL0.le
        calc L * (c * r) ≤ L * (cn / (16 * L) * r) := this
          _ = cn * r / 16 := by field_simp
      linarith [(abs_le.1 h1).1]
    have hsubF : ball y (c * r) ⊆ F := fun z hz ↦
      ⟨hB (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) (hball hz)),
        lt_of_lt_of_le (by positivity) (hlow z hz)⟩
    refine ⟨y, subset_inter (subset_connectedComponentIn_of_meets (convex_ball y _).isPreconnected
      hsubF (mem_ball_self (by positivity)) hyΩ) (hball.trans (ball_subset_ball (by linarith))),
      fun z hz ↦ le_trans ?_ (hlow z hz)⟩
    calc c * r ≤ cn / (16 * L) * r := mul_le_mul_of_nonneg_right hc1 hr.le
      _ ≤ cn / 16 * r := by
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hcn0.le (by norm_num)
          (by linarith)) hr.le
      _ = cn * r / 16 := by ring
  · -- Case B: `B_{r/4}(x) ⊆ Ω`; non-degeneracy and Harnack
    push Not at hzero
    have hposB : ball x (r / 4) ⊆ F := fun z hz ↦ by
      have hzU : z ∈ U := hB (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith)) hz)
      exact ⟨hzU, lt_of_le_of_ne (hnn z hzU) (hzero z (ball_subset_closedBall hz)).symm⟩
    obtain ⟨p, hpB, hpΩ⟩ := mem_closure_iff.1 hx (ball x (r / 4)) isOpen_ball
      (mem_ball_self (by positivity))
    have hBΩ : ball x (r / 4) ⊆ Ω :=
      subset_connectedComponentIn_of_meets (convex_ball x _).isPreconnected hposB hpB hpΩ
    have hxF : x ∈ closure (posSet u U) := closure_mono hΩF hx
    obtain ⟨y, hy, huy⟩ := IsDownwardMinimizer.exists_le_of_closedBall_subset hd1 hU
      (hmin.isDownwardMinimizer hU hc hHarm) hlip hnn one_pos (fun _ _ ↦ le_rfl)
      ⟨1, fun _ _ ↦ le_rfl⟩ measurable_const x hxF (r / 8) (by positivity) hr8U
    have huy' : cn * (r / 8) ≤ u y := by rw [hcn]; simpa using huy
    have hyx : dist y x ≤ r / 8 := mem_closedBall.1 hy
    have h2B : ball y (2 * (r / 16)) ⊆ ball x (r / 4) := fun z hz ↦ by
      rw [mem_ball] at hz ⊢
      linarith [dist_triangle z y x]
    have hharn := harnack_ball_explicit u y (r / 16) (by positivity)
      (hHarm.mono (h2B.trans hposB)) (fun z hz ↦ hnn z (hposB (h2B hz)).1)
    have hball : ball y (c * r) ⊆ ball y (r / 16) := ball_subset_ball hcr
    refine ⟨y, subset_inter (hball.trans ((ball_subset_ball (by linarith)).trans
      (h2B.trans hBΩ))) (hball.trans ((ball_subset_ball (by linarith)).trans
        (h2B.trans (ball_subset_ball (by linarith))))), fun z hz ↦ ?_⟩
    have h1 := hharn y (mem_ball_self (by positivity)) z (hball hz)
    have hH0 : 0 < H := by linarith
    have h2 : cn * (r / 8) / H ≤ u z := by
      rw [div_le_iff₀ hH0]; linarith
    calc c * r ≤ cn / (8 * H) * r := mul_le_mul_of_nonneg_right hc3 hr.le
      _ = cn * (r / 8) / H := by field_simp
      _ ≤ u z := h2

end EllipticBernoulli
