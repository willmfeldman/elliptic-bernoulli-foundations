/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Regularity
public import EllipticBernoulli.Defs.TwoPhase
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import EllipticBernoulli.Singular.Compactness.Blowup
import EllipticBernoulli.Singular.Compactness.Stability
import EllipticBernoulli.Singular.Lipschitz
import EllipticBernoulli.TwoPhase.Weiss
import EllipticBernoulli.TwoPhase.WeissLocal
import EllipticBernoulli.TwoPhase.Rescaling.Compact
import EllipticBernoulli.QuantChart.Scaling
import EllipticBernoulli.Viscosity.Local
import EllipticBernoulli.Sobolev.Energy
import EllipticBernoulli.Sobolev.Lipschitz
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Homogeneity of blow-ups and blow-downs

* `tendsto_weissW_of_tendsto_energyJ`: if `J(f_k, B_ρ) → J(f₀, B_ρ)` and `f_k → f₀` uniformly on
  `B̄_ρ`, then `W(f_k, 0, ρ) → W(f₀, 0, ρ)`.
* `homogeneous_of_weissW_eq`: a Lipschitz global minimizer with `v 0 = 0` whose Weiss energy
  `W(v, 0, ·)` is constant is `1`-homogeneous (rigidity in `weissMonotoneLocal`).
* `exists_blowup_limit_homogeneous`: blow-ups at a free-boundary point `x₀` of a nonnegative,
  continuous local minimizer in `U` (`d ≥ 2`) subconverge to a nonnegative Lipschitz global
  minimizer `u₀` that is `1`-homogeneous, with `0 ∈ freeBoundary u₀ univ`.
* `exists_blowdown_limit_homogeneous`: blow-downs of a nonnegative continuous global minimizer at
  a zero subconverge to a Lipschitz, `1`-homogeneous global minimizer.

## Proof

`W(u_{x₀,r_k}, 0, ρ) = W(u, x₀, r_k ρ) → W(u, x₀, 0⁺)` (monotonicity and boundedness from
`weissMonotoneLocal`), and `W(u_{x₀,r_k}, 0, ρ) → W(u₀, 0, ρ)` by the convergence of the energies
(`tendsto_energyJ_ball`) and the uniform convergence of the sphere term. So `W(u₀, 0, ·)` is
constant, and the rigidity part of `weissMonotoneLocal` applied to the global minimizer `u₀` gives
homogeneity. No global harmonicity of the rescalings is needed (compare
`TwoPhase/Rescaling/Homogeneity.lean`, which assumes globally Lipschitz two-phase minimizers).
-/

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Gradient

namespace EllipticBernoulli

variable {d : ℕ}

/-! ### Convergence of the Weiss energy -/

/-- **Convergence of the Weiss energy** from convergence of the energies and uniform convergence
on the closed ball. -/
public theorem tendsto_weissW_of_tendsto_energyJ {f : ℕ → E d → ℝ} {f₀ : E d → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ)
    (hJ : Tendsto (fun k ↦ energyJ (ball 0 ρ) (fun _ ↦ 1) (f k) (∇ (f k))) atTop
      (𝓝 (energyJ (ball 0 ρ) (fun _ ↦ 1) f₀ (∇ f₀))))
    (hfin : energyJ (ball 0 ρ) (fun _ ↦ 1) f₀ (∇ f₀) ≠ ⊤)
    (hunif : TendstoUniformlyOn f f₀ atTop (closedBall 0 ρ))
    (hfc : ∀ᶠ k in atTop, ContinuousOn (f k) (closedBall 0 ρ))
    (hf₀ : ContinuousOn f₀ (closedBall 0 ρ)) :
    Tendsto (fun k ↦ weissW (f k) 0 ρ) atTop (𝓝 (weissW f₀ 0 ρ)) := by
  unfold weissW
  refine (((ENNReal.tendsto_toReal hfin).comp hJ).div_const _).sub (Tendsto.div_const ?_ _)
  have hmem : ∀ ω : sphere (0 : E d) 1, (0 : E d) + ρ • (ω : E d) ∈ closedBall 0 ρ := by
    intro ω
    rw [mem_closedBall, dist_zero_right, zero_add, norm_smul, norm_eq_of_mem_sphere ω, mul_one,
      Real.norm_of_nonneg hρ.le]
  have hg : Continuous fun ω : sphere (0 : E d) 1 ↦ (0 : E d) + ρ • (ω : E d) := by fun_prop
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E d) ρ).exists_bound_of_continuousOn hf₀
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (M + 1) ^ 2) ?_ ?_
    (integrable_const _) (ae_of_all _ fun ω ↦ ((hunif.tendsto_at (hmem ω)).pow 2))
  · filter_upwards [hfc] with k hk
    exact ((hk.comp_continuous hg hmem).pow 2).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif 1 one_pos] with k hk
    refine ae_of_all _ fun ω ↦ ?_
    have h1 := hk _ (hmem ω)
    have h2 := hM _ (hmem ω)
    rw [Real.dist_eq] at h1
    rw [Real.norm_eq_abs] at h2
    rw [norm_pow, Real.norm_eq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    calc |f k ((0 : E d) + ρ • (ω : E d))|
        ≤ |f₀ ((0 : E d) + ρ • (ω : E d))| +
          |f₀ ((0 : E d) + ρ • (ω : E d)) - f k ((0 : E d) + ρ • (ω : E d))| := by
          have := abs_sub_abs_le_abs_sub (f k ((0 : E d) + ρ • (ω : E d)))
            (f₀ ((0 : E d) + ρ • (ω : E d)))
          rw [abs_sub_comm (f₀ _)]; linarith
      _ ≤ M + 1 := add_le_add h2 h1.le

/-! ### Rigidity -/

/-- **Constant Weiss energy forces homogeneity.** If `v` is a Lipschitz global minimizer of `J`
with `v 0 = 0` and `W(v, 0, ρ) = W(v, 0, s)` for all `0 < ρ < s`, then `v (t y) = t v y` for all
`t > 0` and `y` (rigidity in `weissMonotoneLocal`; `d ≥ 2`). -/
public theorem homogeneous_of_weissW_eq (hd : 2 ≤ d) {v : E d → ℝ} {L : ℝ≥0}
    (hv : LipschitzWith L v) (hmin : IsLocalEnergyMinimizer univ (fun _ ↦ 1) v) (hv0 : v 0 = 0)
    (hW : ∀ ρ s : ℝ, 0 < ρ → ρ < s → weissW v 0 ρ = weissW v 0 s) :
    ∀ t : ℝ, 0 < t → ∀ y, v (t • y) = t * v y := by
  intro t ht y
  rcases eq_or_ne y 0 with rfl | hy
  · simp [hv0]
  have ha : 0 < ‖y‖ := norm_pos_iff.2 hy
  set a := ‖y‖
  set r := min a (t * a) / 2
  set s := 2 * max a (t * a)
  have hta : 0 < t * a := mul_pos ht ha
  have hr : 0 < r := by positivity
  have hr1 : r < a := by have := min_le_left a (t * a); simp only [r]; linarith
  have hr2 : r < t * a := by have := min_le_right a (t * a); simp only [r]; linarith
  have hs1 : a < s := by have := le_max_left a (t * a); simp only [s]; linarith
  have hs2 : t * a < s := by have := le_max_right a (t * a); simp only [s]; linarith
  have hrs : r < s := hr1.trans hs1
  obtain ⟨-, -, hrig⟩ := weissMonotoneLocal hd isOpen_univ (subset_univ (ball 0 (s + 1))) hmin
    hv.lipschitzOnWith hv0
  have h := hrig r s hr hrs (by linarith) (hW r s hr hrs) y (by simpa using hr1)
    (by simpa using hs1) t ht (by simpa using hr2) (by simpa using hs2)
  simpa using h

/-! ### Blow-ups -/

/-- `W(u_{x₀,s}, 0, ρ) = W(u, x₀, sρ)` when `u` is Lipschitz on `B_R(x₀)` and `sρ < R`. -/
private theorem weissW_blowup_eq {u : E d → ℝ} {x₀ : E d} {R : ℝ} {L : ℝ≥0}
    (hL : LipschitzOnWith L u (ball x₀ R)) {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (hsρ : s * ρ < R) : weissW (blowup u x₀ s) 0 ρ = weissW u x₀ (s * ρ) := by
  obtain ⟨w, hw, hwu⟩ := hL.extend_real
  have e1 : EqOn (blowup u x₀ s) (blowup w x₀ s) (ball 0 (R / s)) := fun y hy ↦ by
    have hy' : x₀ + s • y ∈ ball x₀ R := by
      rw [mem_ball, dist_zero_right, lt_div_iff₀ hs] at hy
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
      linarith
    simp only [blowup, hwu hy']
  rw [weissW_congr_of_eqOn_ball e1 hρ.le (by rw [lt_div_iff₀ hs]; linarith),
    weissW_blowup hw x₀ hs ρ, ← weissW_congr_of_eqOn_ball hwu (by positivity) hsρ]

/-- The energy of a Lipschitz function on a ball is finite. -/
private theorem energyJ_ne_top_of_lipschitzWith {v : E d → ℝ} {L : ℝ≥0}
    (hv : LipschitzWith L v) (ρ : ℝ) : energyJ (ball 0 ρ) (fun _ ↦ 1) v (∇ v) ≠ ⊤ :=
  (energyJ_lt_top (memH1Loc_gradient_of_locallyLipschitzOn isOpen_univ
    hv.locallyLipschitz.locallyLipschitzOn)
    ((isCompact_closedBall (0 : E d) ρ).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall) (subset_univ _) (CQ := 1) fun _ _ ↦ by simp).ne

/-- **Homogeneous blow-ups at a free-boundary point** (Weiss 1999; Alt–Caffarelli 1981, §4.7). Let
`d ≥ 2`, `U` open, `u ≥ 0` continuous on `U` and a local minimizer of `J` in `U`, `x₀ ∈
freeBoundary u U`, `r k → 0⁺`. Along a subsequence, `blowup u x₀ (r k) → u₀` locally uniformly,
where `u₀` is a nonnegative Lipschitz global minimizer, `0 ∈ freeBoundary u₀ univ`, and `u₀` is
positively `1`-homogeneous. -/
public theorem exists_blowup_limit_homogeneous (hd : 2 ≤ d) {U : Set (E d)} {u : E d → ℝ}
    {x₀ : E d} {r : ℕ → ℝ} (hU : IsOpen U) (hc : ContinuousOn u U) (hnn : ∀ y ∈ U, 0 ≤ u y)
    (hmin : IsLocalEnergyMinimizer U (fun _ ↦ 1) u) (hx₀ : x₀ ∈ freeBoundary u U)
    (hr : ∀ k, 0 < r k) (hr0 : Tendsto r atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u₀ : E d → ℝ, ∃ L : ℝ≥0, LipschitzWith L u₀ ∧
      TendstoLocallyUniformly (fun k ↦ blowup u x₀ (r (φ k))) u₀ atTop ∧
      IsLocalEnergyMinimizer univ (fun _ ↦ 1) u₀ ∧ (∀ y, 0 ≤ u₀ y) ∧ u₀ 0 = 0 ∧
      0 ∈ freeBoundary u₀ univ ∧ ∀ t : ℝ, 0 < t → ∀ y, u₀ (t • y) = t * u₀ y := by
  obtain ⟨φ, hφ, u₀, L, hu₀L, hconv, hmin₀, hnn₀, h00, hfb⟩ := exists_blowup_limit hd hU hc hnn
    hmin hx₀.2 (x := fun _ ↦ x₀) (fun _ ↦ hx₀) tendsto_const_nhds hr hr0
  refine ⟨φ, hφ, u₀, L, hu₀L, hconv, hmin₀, hnn₀, h00, hfb, ?_⟩
  -- the Weiss energy of `u` at `x₀` has a limit at `0⁺`
  obtain ⟨C, -, hC⟩ := IsLocalEnergyMinimizer.lipschitzOnWith_of_mem_freeBoundary (d := d)
    (by omega)
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀.2
  obtain ⟨R₁, hR₁def⟩ : ∃ R₁ : ℝ, R₁ = ε / 4 := ⟨_, rfl⟩
  have hR₁ : 0 < R₁ := by rw [hR₁def]; positivity
  have hR₁U : closedBall x₀ (2 * R₁) ⊆ U := (closedBall_subset_ball (by linarith)).trans hεU
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = R₁ / 2 := ⟨_, rfl⟩
  have hRdef' : R₁ / 2 = R := hRdef.symm
  have hLu := (hC U u x₀ R₁ hU hc hnn hmin hR₁ hx₀ hR₁U).1
  rw [hRdef'] at hLu
  have hR : 0 < R := by rw [hRdef]; positivity
  have hux₀ := eq_zero_of_mem_freeBoundary hU hc hnn hx₀
  obtain ⟨hmono, hbd, -⟩ := weissMonotoneLocal hd hU (ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (by linarith)).trans hR₁U)) hmin hLu hux₀
  have hMon : MonotoneOn (weissW u x₀) (Ioo 0 R) := fun a ha b hb hab ↦ by
    rcases hab.lt_or_eq with h | h
    · have := hmono a b ha.1 h hb.2; linarith [this.1, this.2]
    · rw [h]
  have hBdd : BddBelow (weissW u x₀ '' Ioo 0 R) := by
    refine ⟨-(((C.toNNReal : ℝ) ^ 2 + 1) * volume.real (ball (0 : E d) 1) +
      (C.toNNReal : ℝ) ^ 2 * (volume : Measure (E d)).toSphere.real univ), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (abs_le.1 (hbd t ht.1 ht.2)).1
  have hlim0 := hMon.tendsto_nhdsWithin_Ioo_right ⟨R / 2, by positivity, by linarith⟩ hBdd
  have hrφ : ∀ k, 0 < r (φ k) := fun k ↦ hr _
  have hr0φ : Tendsto (fun k ↦ r (φ k)) atTop (𝓝 0) := hr0.comp hφ.tendsto_atTop
  have hWk : ∀ ρ, 0 < ρ → Tendsto (fun k ↦ weissW (blowup u x₀ (r (φ k))) 0 ρ) atTop
      (𝓝 (sInf (weissW u x₀ '' Ioo 0 R))) := by
    intro ρ hρ
    have hs : Tendsto (fun k ↦ r (φ k) * ρ) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using hr0φ.mul_const ρ,
        Eventually.of_forall fun k ↦ mul_pos (hrφ k) hρ⟩
    refine (hlim0.comp hs).congr' ?_
    filter_upwards [(hr0φ.mul_const ρ).eventually (gt_mem_nhds (show 0 * ρ < R by
      rw [zero_mul]; exact hR))] with k hk
    exact (weissW_blowup_eq hLu (hrφ k) hρ hk).symm
  -- the Weiss energy of the rescalings converges to that of `u₀`
  obtain ⟨C', hC'⟩ := exists_lipschitzOnWith_blowup (d := d) (by omega)
  obtain ⟨R', hR', hLev⟩ := hC' hU hc hnn hmin hx₀.2 (x := fun _ ↦ x₀) (fun _ ↦ hx₀)
    tendsto_const_nhds hrφ
  have hsub := eventually_closedBall_subset_preimage hU hx₀.2 (x := fun _ ↦ x₀)
    tendsto_const_nhds hrφ hr0φ
  have hWu₀ : ∀ ρ, 0 < ρ → Tendsto (fun k ↦ weissW (blowup u x₀ (r (φ k))) 0 ρ) atTop
      (𝓝 (weissW u₀ 0 ρ)) := by
    intro ρ hρ
    have hJ := tendsto_energyJ_ball isOpen_univ (fun k ↦ hU.preimage (by fun_prop))
      (fun k ↦ blowup_isLocalEnergyMinimizer hU hmin x₀ (hrφ k)) (fun y s _ ↦ hsub y s)
      (fun y s _ ↦ ⟨C', eventually_lipschitzOnWith_closedBall_of_ball hrφ hr0φ hR' hLev y s⟩)
      (tendstoLocallyUniformlyOn_univ.2 hconv) hρ (subset_univ (closedBall (0 : E d) ρ))
    exact tendsto_weissW_of_tendsto_energyJ hρ hJ (energyJ_ne_top_of_lipschitzWith hu₀L ρ)
      ((tendstoLocallyUniformly_iff_forall_isCompact.1 hconv) _ (isCompact_closedBall 0 ρ))
      ((eventually_lipschitzOnWith_closedBall_of_ball hrφ hr0φ hR' hLev 0 ρ).mono
        fun _ h ↦ h.continuousOn) hu₀L.continuous.continuousOn
  exact homogeneous_of_weissW_eq hd hu₀L hmin₀ h00 fun ρ s hρ hρs ↦
    (tendsto_nhds_unique (hWu₀ ρ hρ) (hWk ρ hρ)).trans
      (tendsto_nhds_unique (hWu₀ s (hρ.trans hρs)) (hWk s (hρ.trans hρs))).symm

/-! ### Blow-downs -/

/-- **Homogeneous blow-downs** (Weiss 1999). Let `d ≥ 2` and `u ≥ 0` be a continuous global
minimizer of `J` with `u x₀ = 0`, and `r k → ∞`. Along a subsequence, `blowup u x₀ (r k) → u₀`
locally uniformly, where `u₀` is a nonnegative Lipschitz global minimizer, `u₀ 0 = 0`, and `u₀` is
positively `1`-homogeneous. -/
public theorem exists_blowdown_limit_homogeneous (hd : 2 ≤ d) {u : E d → ℝ} (hc : Continuous u)
    (hnn : ∀ y, 0 ≤ u y) (hmin : IsLocalEnergyMinimizer univ (fun _ ↦ 1) u) {x₀ : E d}
    (hx₀ : u x₀ = 0) {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hrinf : Tendsto r atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u₀ : E d → ℝ, ∃ L : ℝ≥0, LipschitzWith L u₀ ∧
      TendstoLocallyUniformly (fun k ↦ blowup u x₀ (r (φ k))) u₀ atTop ∧
      IsLocalEnergyMinimizer univ (fun _ ↦ 1) u₀ ∧ (∀ y, 0 ≤ u₀ y) ∧ u₀ 0 = 0 ∧
      ∀ t : ℝ, 0 < t → ∀ y, u₀ (t • y) = t * u₀ y := by
  obtain ⟨C, hC⟩ := IsLocalEnergyMinimizer.lipschitzWith_of_exists_zero (d := d) (by omega)
  have hu := hC u hc hnn hmin ⟨x₀, hx₀⟩
  have hf : ∀ k, LipschitzWith C (blowup u x₀ (r k)) := fun k ↦ lipschitzWith_blowup hu x₀ (hr k)
  have hf0 : ∀ k, blowup u x₀ (r k) 0 = 0 := fun k ↦ by simp [blowup, hx₀]
  obtain ⟨φ, hφ, u₀, hu₀L, h00, hconv⟩ := exists_subseq_tendstoLocallyUniformly_of_apply_zero hf hf0
  have hpt : ∀ y, Tendsto (fun k ↦ blowup u x₀ (r (φ k)) y) atTop (𝓝 (u₀ y)) := fun y ↦
    (tendstoLocallyUniformlyOn_univ.2 hconv).tendsto_at (mem_univ y)
  have hminφ : ∀ k, IsLocalEnergyMinimizer ((fun z ↦ x₀ + r (φ k) • z) ⁻¹' univ) (fun _ ↦ 1)
      (blowup u x₀ (r (φ k))) := fun k ↦ hmin.rescale isOpen_univ x₀ (hr _)
  have hJ : ∀ ρ, 0 < ρ → Tendsto (fun k ↦ energyJ (ball 0 ρ) (fun _ ↦ 1)
      (blowup u x₀ (r (φ k))) (∇ (blowup u x₀ (r (φ k))))) atTop
      (𝓝 (energyJ (ball 0 ρ) (fun _ ↦ 1) u₀ (∇ u₀))) := fun ρ hρ ↦
    tendsto_energyJ_ball isOpen_univ (fun k ↦ isOpen_univ.preimage (by fun_prop)) hminφ
      (fun y s _ ↦ Eventually.of_forall fun k z _ ↦ mem_univ _)
      (fun y s _ ↦ ⟨C, Eventually.of_forall fun k ↦ (hf _).lipschitzOnWith⟩)
      (tendstoLocallyUniformlyOn_univ.2 hconv) hρ (subset_univ (closedBall (0 : E d) ρ))
  refine ⟨φ, hφ, u₀, C, hu₀L, hconv, ?_, fun y ↦ ge_of_tendsto' (hpt y) fun k ↦
    div_nonneg (hnn _) (hr _).le, h00, ?_⟩
  · exact isLocalEnergyMinimizer_of_tendstoLocallyUniformlyOn isOpen_univ
      (fun k ↦ isOpen_univ.preimage (by fun_prop)) hminφ
      (fun y s _ ↦ Eventually.of_forall fun k z _ ↦ mem_univ _)
      (fun y s _ ↦ ⟨C, Eventually.of_forall fun k ↦ (hf _).lipschitzOnWith⟩)
      (tendstoLocallyUniformlyOn_univ.2 hconv)
  · obtain ⟨-, W₁, -, hW₁, -⟩ := exists_tendsto_weissW (by omega) hu hmin hx₀
    have hWk : ∀ ρ, 0 < ρ → Tendsto (fun k ↦ weissW (blowup u x₀ (r (φ k))) 0 ρ) atTop
        (𝓝 W₁) := fun ρ hρ ↦
      ((hW₁.comp ((hrinf.comp hφ.tendsto_atTop).atTop_mul_const hρ)).congr fun k ↦
        (weissW_blowup hu x₀ (hr _) ρ).symm)
    have hWu₀ : ∀ ρ, 0 < ρ → Tendsto (fun k ↦ weissW (blowup u x₀ (r (φ k))) 0 ρ) atTop
        (𝓝 (weissW u₀ 0 ρ)) := fun ρ hρ ↦
      tendsto_weissW_of_tendsto_energyJ hρ (hJ ρ hρ) (energyJ_ne_top_of_lipschitzWith hu₀L ρ)
        ((tendstoLocallyUniformly_iff_forall_isCompact.1 hconv) _ (isCompact_closedBall 0 ρ))
        (Eventually.of_forall fun k ↦ (hf _).continuous.continuousOn)
        hu₀L.continuous.continuousOn
    have hmin₀ : IsLocalEnergyMinimizer univ (fun _ ↦ 1) u₀ :=
      isLocalEnergyMinimizer_of_tendstoLocallyUniformlyOn isOpen_univ
        (fun k ↦ isOpen_univ.preimage (by fun_prop)) hminφ
        (fun y s _ ↦ Eventually.of_forall fun k z _ ↦ mem_univ _)
        (fun y s _ ↦ ⟨C, Eventually.of_forall fun k ↦ (hf _).lipschitzOnWith⟩)
        (tendstoLocallyUniformlyOn_univ.2 hconv)
    exact homogeneous_of_weissW_eq hd hu₀L hmin₀ h00 fun ρ s hρ hρs ↦
      (tendsto_nhds_unique (hWu₀ ρ hρ) (hWk ρ hρ)).trans
        (tendsto_nhds_unique (hWu₀ s (hρ.trans hρs)) (hWk s (hρ.trans hρs))).symm

end EllipticBernoulli
