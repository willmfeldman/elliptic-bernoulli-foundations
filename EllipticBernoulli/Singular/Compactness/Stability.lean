/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Variational
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import EllipticBernoulli.Singular.Compactness.Glue
import EllipticBernoulli.Singular.Compactness.Lsc
import EllipticBernoulli.Sobolev.Closure
import EllipticBernoulli.Sobolev.Energy
import EllipticBernoulli.Sobolev.Lipschitz
import EllipticBernoulli.QuantChart.Restrict
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Limits of local minimizers are local minimizers

Throughout, `U ⊆ ℝᵈ` is open and, for each `k`, `u k` is a local minimizer of
`J(v, B) = ∫_B |∇v|² + |{v > 0} ∩ B|` in an open set `V k`, such that

* every closed ball `B̄ ⊆ U` lies in `V k` for `k` large (`V k = U` for stability; growing balls
  `V k ⊇ B_{R/r_k}` and `U = ℝᵈ` for blow-ups);
* for every closed ball `B̄ ⊆ U` there is `L` with `u k` `L`-Lipschitz on `B̄` for `k` large;
* `u k → u₀` locally uniformly on `U`.

No sign condition, harmonicity or non-degeneracy is assumed.

* `isLocalEnergyMinimizer_of_tendstoLocallyUniformlyOn`: `u₀` is a local minimizer of `J` in `U`
  (Alt–Caffarelli 1981, §4.7).
* `tendsto_energyJ_ball`: `J(u k, B) → J(u₀, B)` on every ball `B` with `B̄ ⊆ U`.
* `tendsto_gradient_and_posSet_ball`: `∇u_k → ∇u₀` in `L²(B)` and `1_{u_k > 0} → 1_{u₀ > 0}` in
  `L¹(B)`.

## Proof

Fix `B̄_r(x) ⊆ U`, a competitor `v` of `u₀` on `B_r(x)` and `B̄_{ρ₀}(x) ⊆ U` with `r < ρ₀`. By the
gluing estimate `energyJ_ball_le_glue` applied to `w = u k` (minimizing in `B_{ρ₀}(x)` for large
`k`), for `r < ρ < ρ₀` and `k` large,
`J(u k, B_ρ) ≤ J(v, B_r) + ((L + 1)² + 1) |B_ρ \ B_r|`. Along a subsequence `∇u_k ⇀ ∇u₀` weakly in
`L²(B_{ρ₀})` (`exists_subseq_tendstoWeakL2_gradient_ball`), so `J(u₀, B_ρ) ≤ liminf J(u k, B_ρ)`
(`energyJ_le_liminf`). Letting `ρ ↓ r` gives `J(u₀, B_r) ≤ J(v, B_r)`. With `v = u₀` the same
estimate gives `limsup J(u k, B_r) ≤ J(u₀, B_r)`, hence the convergence of the energies.
-/

open Set Filter Topology MeasureTheory Metric
open scoped Gradient NNReal ENNReal

namespace EllipticBernoulli

variable {d : ℕ}

/-! ### Preliminaries -/

/-- The volume of the annulus `B_ρ(x) \ B_r(x)` tends to `0` as `ρ ↓ r`. -/
public theorem tendsto_volume_ball_diff_ball (x : E d) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ρ ↦ volume (ball x ρ \ ball x r)) (𝓝[>] r) (𝓝 0) := by
  have h := tendsto_measure_biInter_gt (μ := volume) (s := fun ρ ↦ ball x ρ \ ball x r) (a := r)
    (fun _ _ ↦ (measurableSet_ball.diff measurableSet_ball).nullMeasurableSet)
    (fun i j _ hij ↦ sdiff_subset_sdiff_left (ball_subset_ball hij))
    ⟨r + 1, by linarith, ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne⟩
  have h0 : volume (⋂ ρ, ⋂ (_ : ρ > r), ball x ρ \ ball x r) = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (volume_sphere_eq_zero_of_pos x hr)
    simp only [mem_iInter, Set.mem_sdiff, mem_ball, not_lt] at hy
    refine mem_sphere.2 (le_antisymm (le_of_forall_gt fun ρ hρ ↦ (hy ρ hρ).1) ?_)
    exact (hy (r + 1) (by linarith)).2
  rw [h0] at h
  exact h

/-- A closed ball in an open set lies in a strictly larger closed ball in the set. -/
public theorem exists_closedBall_subset_of_closedBall_subset {U : Set (E d)} (hU : IsOpen U)
    {x : E d} {r : ℝ} (hr : 0 ≤ r) (hB : closedBall x r ⊆ U) :
    ∃ ρ₀, r < ρ₀ ∧ closedBall x ρ₀ ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall x r).exists_cthickening_subset_open hU hB
  rw [cthickening_closedBall hδ.le hr] at hsub
  exact ⟨δ + r, by linarith, hsub⟩

section Setting

variable {U : Set (E d)} {V : ℕ → Set (E d)} {u : ℕ → E d → ℝ} {u₀ : E d → ℝ}

/-- The data at a closed ball `B̄_r(x) ⊆ U`: a larger closed ball `B̄_{ρ₀}(x) ⊆ U`, a common
Lipschitz constant, eventual inclusion in the domains, and uniform convergence on it. -/
private theorem exists_ball_data (hU : IsOpen U)
    (hVU : ∀ x r, closedBall x r ⊆ U → ∀ᶠ k in atTop, closedBall x r ⊆ V k)
    (hLip : ∀ x r, closedBall x r ⊆ U →
      ∃ L : ℝ≥0, ∀ᶠ k in atTop, LipschitzOnWith L (u k) (closedBall x r))
    (hconv : TendstoLocallyUniformlyOn u u₀ atTop U) {x : E d} {r : ℝ} (hr : 0 ≤ r)
    (hB : closedBall x r ⊆ U) :
    ∃ ρ₀, r < ρ₀ ∧ closedBall x ρ₀ ⊆ U ∧ ∃ L : ℝ≥0,
      (∀ᶠ k in atTop, closedBall x ρ₀ ⊆ V k ∧ LipschitzOnWith L (u k) (closedBall x ρ₀)) ∧
      LipschitzOnWith L u₀ (closedBall x ρ₀) ∧ TendstoUniformlyOn u u₀ atTop (closedBall x ρ₀) := by
  obtain ⟨ρ₀, hrρ₀, hB₀⟩ := exists_closedBall_subset_of_closedBall_subset hU hr hB
  obtain ⟨L, hL⟩ := hLip x ρ₀ hB₀
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hconv _ hB₀
    (isCompact_closedBall x ρ₀)
  exact ⟨ρ₀, hrρ₀, hB₀, L, (hVU x ρ₀ hB₀).and hL,
    lipschitzOnWith_of_tendsto hL fun y hy ↦ hunif.tendsto_at hy, hunif⟩

/-- The limit is locally Lipschitz on `U`. -/
private theorem locallyLipschitzOn_limit (hU : IsOpen U)
    (hLip : ∀ x r, closedBall x r ⊆ U →
      ∃ L : ℝ≥0, ∀ᶠ k in atTop, LipschitzOnWith L (u k) (closedBall x r))
    (hconv : TendstoLocallyUniformlyOn u u₀ atTop U) : LocallyLipschitzOn U u₀ := by
  intro y hy
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU y hy
  have hB : closedBall y (ε / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hεU
  obtain ⟨L, hL⟩ := hLip y _ hB
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hconv _ hB
    (isCompact_closedBall y _)
  exact ⟨L, closedBall y (ε / 2),
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds y (by linarith)),
    lipschitzOnWith_of_tendsto hL fun z hz ↦ hunif.tendsto_at hz⟩

/-- Along any subsequence, a further subsequence has `∇u_k ⇀ ∇u₀` weakly in `L²(B_{ρ₀})`. -/
private theorem exists_subseq_weak {x : E d} {ρ₀ : ℝ} {L : ℝ≥0}
    (hdata : ∀ᶠ k in atTop, closedBall x ρ₀ ⊆ V k ∧ LipschitzOnWith L (u k) (closedBall x ρ₀))
    (hunif : TendstoUniformlyOn u u₀ atTop (closedBall x ρ₀)) {ns : ℕ → ℕ}
    (hns : Tendsto ns atTop atTop) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧
      (∀ j, closedBall x ρ₀ ⊆ V (ns (ms j)) ∧
        LipschitzOnWith L (u (ns (ms j))) (closedBall x ρ₀)) ∧
      TendstoWeakL2 volume (ball x ρ₀) (fun j ↦ ∇ (u (ns (ms j)))) (∇ u₀) atTop := by
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (hns.eventually hdata)
  have hf : ∀ j, LipschitzOnWith L (u (ns (j + j₀))) (ball x ρ₀) := fun j ↦
    (hj₀ (j + j₀) (by omega)).2.mono ball_subset_closedBall
  have hconv : TendstoUniformlyOn (fun j ↦ u (ns (j + j₀))) u₀ atTop (ball x ρ₀) :=
    fun s hs ↦ ((hns.comp (tendsto_add_atTop_nat j₀)).eventually
      ((hunif.mono ball_subset_closedBall) s hs))
  obtain ⟨-, φ, hφ, hweak⟩ := exists_subseq_tendstoWeakL2_gradient_ball hf hconv
  exact ⟨fun j ↦ φ j + j₀, fun a b hab ↦ by simpa using hφ hab,
    fun j ↦ hj₀ _ (Nat.le_add_left _ _), hweak⟩

/-- **Lower semicontinuity along a weakly convergent subsequence.** -/
private theorem energyJ_le_liminf_ball {x : E d} {ρ ρ₀ : ℝ} (hρ : ρ ≤ ρ₀) {f : ℕ → E d → ℝ}
    (hweak : TendstoWeakL2 volume (ball x ρ₀) (fun j ↦ ∇ (f j)) (∇ u₀) atTop)
    (hfc : ∀ j, ContinuousOn (f j) (ball x ρ₀))
    (hpt : ∀ y ∈ ball x ρ₀, Tendsto (fun j ↦ f j y) atTop (𝓝 (u₀ y))) :
    energyJ (ball x ρ) (fun _ ↦ 1) u₀ (∇ u₀) ≤
      liminf (fun j ↦ energyJ (ball x ρ) (fun _ ↦ 1) (f j) (∇ (f j))) atTop :=
  energyJ_le_liminf measurableSet_ball aemeasurable_const
    (fun j ↦ ((hfc j).mono (ball_subset_ball hρ)).aestronglyMeasurable
      measurableSet_ball |>.aemeasurable)
    ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦ hpt y (ball_subset_ball hρ hy))
    (hweak.mono_set measurableSet_ball (ball_subset_ball hρ))

/-- **The glued upper bound, eventually.** For `r < ρ < ρ₀` and `v ∈ H¹_loc(B_{ρ₀})` with
`v = u₀` a.e. off `B_r`, eventually `J(u k, B_ρ) ≤ J(v, B_r) + ((L + 1)² + 1) |B_ρ \ B_r|`. -/
private theorem eventually_energyJ_le (hV : ∀ k, IsOpen (V k))
    (hmin : ∀ k, IsLocalEnergyMinimizer (V k) (fun _ ↦ 1) (u k)) {x : E d} {r ρ ρ₀ : ℝ}
    (hr : 0 < r) (hrρ : r < ρ) (hρρ₀ : ρ < ρ₀) {L : ℝ≥0}
    (hdata : ∀ᶠ k in atTop, closedBall x ρ₀ ⊆ V k ∧ LipschitzOnWith L (u k) (closedBall x ρ₀))
    (hu₀ : LipschitzOnWith L u₀ (closedBall x ρ₀))
    (hunif : TendstoUniformlyOn u u₀ atTop (closedBall x ρ₀)) {v : E d → ℝ} {Gv : E d → E d}
    (hv : MemH1Loc (ball x ρ₀) v Gv)
    (hvu : ∀ᵐ y ∂(volume.restrict (ball x ρ₀ \ ball x r)), v y = u₀ y) :
    ∀ᶠ k in atTop, energyJ (ball x ρ) (fun _ ↦ 1) (u k) (∇ (u k)) ≤
      energyJ (ball x r) (fun _ ↦ 1) v Gv +
        ENNReal.ofReal (((L : ℝ) + 1) ^ 2 + 1) * volume (ball x ρ \ ball x r) := by
  have hpos : 0 < ρ - r := sub_pos.2 hrρ
  filter_upwards [hdata, Metric.tendstoUniformlyOn_iff.1 hunif (ρ - r) hpos] with k hk hδ
  have hle := energyJ_ball_le_glue hr hrρ hρρ₀
    ((hmin k).mono (hV k) isOpen_ball (ball_subset_closedBall.trans hk.1))
    (hk.2.mono ball_subset_closedBall) (hu₀.mono ball_subset_closedBall)
    (fun y hy ↦ by
      rw [← Real.dist_eq, dist_comm]; exact (hδ y (ball_subset_closedBall hy)).le) hv hvu
  rwa [div_self hpos.ne'] at hle

/-- From `J(a) ≤ J(b) + C |B_ρ \ B_r|` for all `ρ ∈ (r, ρ₀)`, `J(a) ≤ J(b)`. -/
private theorem le_of_forall_le_add_volume {x : E d} {r ρ₀ : ℝ} (hr : 0 < r) (hrρ₀ : r < ρ₀)
    {a b : ℝ≥0∞} {C : ℝ} (h : ∀ ρ, r < ρ → ρ < ρ₀ →
      a ≤ b + ENNReal.ofReal C * volume (ball x ρ \ ball x r)) : a ≤ b := by
  have hlim : Tendsto (fun ρ ↦ b + ENNReal.ofReal C * volume (ball x ρ \ ball x r)) (𝓝[>] r)
      (𝓝 (b + ENNReal.ofReal C * 0)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul (tendsto_volume_ball_diff_ball x hr)
      (Or.inr ENNReal.ofReal_ne_top))
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hrρ₀] with ρ hρ
  exact h ρ hρ.1 hρ.2

/-- Restriction of `H¹_loc` membership to an open subset. -/
private theorem MemH1Loc.mono_set' {W W' : Set (E d)} (hW : W' ⊆ W) {v : E d → ℝ}
    {G : E d → E d} (hv : MemH1Loc W v G) : MemH1Loc W' v G :=
  ⟨hv.1.mono_set hW, fun K hK hKc ↦ hv.2 K (hK.trans hW) hKc⟩

end Setting

/-! ### Stability of minimality -/

/-- **Limits of local minimizers are local minimizers** (Alt–Caffarelli 1981, §4.7). Let `U` be
open; let `u k` be a local minimizer of `J` in the open set `V k`, where every closed ball
`B̄ ⊆ U` lies in `V k` for `k` large; suppose that on every closed ball `B̄ ⊆ U` the `u k` are
eventually `L`-Lipschitz for some `L`; and let `u k → u₀` locally uniformly on `U`. Then `u₀` is a
local minimizer of `J` in `U`, with weak gradient `∇u₀`. -/
public theorem isLocalEnergyMinimizer_of_tendstoLocallyUniformlyOn {U : Set (E d)}
    (hU : IsOpen U) {V : ℕ → Set (E d)} (hV : ∀ k, IsOpen (V k)) {u : ℕ → E d → ℝ}
    {u₀ : E d → ℝ} (hmin : ∀ k, IsLocalEnergyMinimizer (V k) (fun _ ↦ 1) (u k))
    (hVU : ∀ x r, closedBall x r ⊆ U → ∀ᶠ k in atTop, closedBall x r ⊆ V k)
    (hLip : ∀ x r, closedBall x r ⊆ U →
      ∃ L : ℝ≥0, ∀ᶠ k in atTop, LipschitzOnWith L (u k) (closedBall x r))
    (hconv : TendstoLocallyUniformlyOn u u₀ atTop U) :
    IsLocalEnergyMinimizer U (fun _ ↦ 1) u₀ := by
  have hH1 : MemH1Loc U u₀ (∇ u₀) :=
    memH1Loc_gradient_of_locallyLipschitzOn hU (locallyLipschitzOn_limit hU hLip hconv)
  refine ⟨∇ u₀, hH1, fun x r hr hB ↦ ⟨hH1, fun _ _ ↦ rfl, fun _ _ ↦ mem_univ _,
    fun v Gv hv hvout _ ↦ ?_⟩⟩
  obtain ⟨ρ₀, hrρ₀, hB₀, L, hdata, hu₀, hunif⟩ :=
    exists_ball_data hU hVU hLip hconv hr.le hB
  have hsub : ball x ρ₀ ⊆ U := ball_subset_closedBall.trans hB₀
  have hv' : MemH1Loc (ball x ρ₀) v Gv := MemH1Loc.mono_set' hsub hv
  have hvu : ∀ᵐ y ∂(volume.restrict (ball x ρ₀ \ ball x r)), v y = u₀ y :=
    ae_restrict_of_ae_restrict_of_subset (sdiff_subset_sdiff_left hsub) hvout
  obtain ⟨ms, hms, hms', hweak⟩ := exists_subseq_weak hdata hunif (ns := id) tendsto_id
  have hpt : ∀ y ∈ ball x ρ₀, Tendsto (fun j ↦ u (ms j) y) atTop (𝓝 (u₀ y)) := fun y hy ↦
    (hunif.tendsto_at (ball_subset_closedBall hy)).comp hms.tendsto_atTop
  refine le_of_forall_le_add_volume (x := x) (C := ((L : ℝ) + 1) ^ 2 + 1) hr hrρ₀
    fun ρ hrρ hρρ₀ ↦ ?_
  have hup := eventually_energyJ_le hV hmin hr hrρ hρρ₀ hdata hu₀ hunif hv' hvu
  calc energyJ (ball x r) (fun _ ↦ 1) u₀ (∇ u₀)
      ≤ energyJ (ball x ρ) (fun _ ↦ 1) u₀ (∇ u₀) := by
        rw [energyJ_split measurableSet_ball measurableSet_ball (ball_subset_ball hrρ.le)]
        exact le_self_add
    _ ≤ liminf (fun j ↦ energyJ (ball x ρ) (fun _ ↦ 1) (u (ms j)) (∇ (u (ms j)))) atTop :=
        energyJ_le_liminf_ball hρρ₀.le hweak
          (fun j ↦ (hms' j).2.continuousOn.mono ball_subset_closedBall) hpt
    _ ≤ _ := liminf_le_of_frequently_le' (hms.tendsto_atTop.eventually hup).frequently

/-! ### Convergence of the energies -/

/-- **Convergence of the energies.** In the setting of
`isLocalEnergyMinimizer_of_tendstoLocallyUniformlyOn`, `J(u k, B_r(x)) → J(u₀, B_r(x))` for every
closed ball `B̄_r(x) ⊆ U` with `r > 0` (pointwise gradients). -/
public theorem tendsto_energyJ_ball {U : Set (E d)} (hU : IsOpen U) {V : ℕ → Set (E d)}
    (hV : ∀ k, IsOpen (V k)) {u : ℕ → E d → ℝ} {u₀ : E d → ℝ}
    (hmin : ∀ k, IsLocalEnergyMinimizer (V k) (fun _ ↦ 1) (u k))
    (hVU : ∀ x r, closedBall x r ⊆ U → ∀ᶠ k in atTop, closedBall x r ⊆ V k)
    (hLip : ∀ x r, closedBall x r ⊆ U →
      ∃ L : ℝ≥0, ∀ᶠ k in atTop, LipschitzOnWith L (u k) (closedBall x r))
    (hconv : TendstoLocallyUniformlyOn u u₀ atTop U) {x : E d} {r : ℝ} (hr : 0 < r)
    (hB : closedBall x r ⊆ U) :
    Tendsto (fun k ↦ energyJ (ball x r) (fun _ ↦ 1) (u k) (∇ (u k))) atTop
      (𝓝 (energyJ (ball x r) (fun _ ↦ 1) u₀ (∇ u₀))) := by
  obtain ⟨ρ₀, hrρ₀, hB₀, L, hdata, hu₀, hunif⟩ :=
    exists_ball_data hU hVU hLip hconv hr.le hB
  set J₀ := energyJ (ball x r) (fun _ ↦ 1) u₀ (∇ u₀)
  have hH1₀ : MemH1Loc (ball x ρ₀) u₀ (∇ u₀) :=
    memH1Loc_gradient_of_locallyLipschitzOn isOpen_ball
      (locallyLipschitzOn_of_lipschitzOnWith (hu₀.mono ball_subset_closedBall))
  -- the upper bound, with `v = u₀`
  have hup : ∀ ρ, r < ρ → ρ < ρ₀ → ∀ᶠ k in atTop,
      energyJ (ball x r) (fun _ ↦ 1) (u k) (∇ (u k)) ≤
        J₀ + ENNReal.ofReal (((L : ℝ) + 1) ^ 2 + 1) * volume (ball x ρ \ ball x r) := by
    intro ρ hrρ hρρ₀
    filter_upwards [eventually_energyJ_le hV hmin hr hrρ hρρ₀ hdata hu₀ hunif hH1₀
      (ae_of_all _ fun _ ↦ rfl)] with k hk
    refine le_trans ?_ hk
    rw [energyJ_split measurableSet_ball measurableSet_ball (ball_subset_ball hrρ.le)]
    exact le_self_add
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, hms, hms', hweak⟩ := exists_subseq_weak hdata hunif hns
  have hpt : ∀ y ∈ ball x ρ₀, Tendsto (fun j ↦ u (ns (ms j)) y) atTop (𝓝 (u₀ y)) :=
    fun y hy ↦ (hunif.tendsto_at (ball_subset_closedBall hy)).comp
      (hns.comp hms.tendsto_atTop)
  refine ⟨ms, tendsto_of_le_liminf_of_limsup_le ?_ ?_⟩
  · exact energyJ_le_liminf_ball hrρ₀.le hweak
      (fun j ↦ (hms' j).2.continuousOn.mono ball_subset_closedBall) hpt
  · refine le_of_forall_le_add_volume (x := x) (C := ((L : ℝ) + 1) ^ 2 + 1) hr hrρ₀
      fun ρ hrρ hρρ₀ ↦ limsup_le_of_le ?_ ((hns.comp hms.tendsto_atTop).eventually
        (hup ρ hrρ hρρ₀))
    isBoundedDefault

/-! ### Strong convergence of the gradients and `L¹` convergence of the positivity sets -/

/-- If `a k + b k → A + B`, `B ≠ ⊤`, and every subsequence has a further subsequence along which
`A ≤ liminf a` and `B ≤ liminf b`, then `a k → A` and `b k → B`. -/
private theorem tendsto_of_tendsto_add_of_le_liminf {a b : ℕ → ℝ≥0∞} {A B : ℝ≥0∞}
    (hsum : Tendsto (fun k ↦ a k + b k) atTop (𝓝 (A + B))) (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hlsc : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ ms : ℕ → ℕ, Tendsto ms atTop atTop ∧
      A ≤ liminf (fun j ↦ a (ns (ms j))) atTop ∧ B ≤ liminf (fun j ↦ b (ns (ms j))) atTop) :
    Tendsto a atTop (𝓝 A) ∧ Tendsto b atTop (𝓝 B) := by
  have key : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ ms : ℕ → ℕ,
      Tendsto (fun j ↦ a (ns (ms j))) atTop (𝓝 A) ∧
        Tendsto (fun j ↦ b (ns (ms j))) atTop (𝓝 B) := by
    intro ns hns
    obtain ⟨ms, hms, ha, hb⟩ := hlsc ns hns
    obtain ⟨α, φ, hφ, hα⟩ := CompactSpace.tendsto_subseq (fun j ↦ a (ns (ms j)))
    obtain ⟨β, ψ, hψ, hβ⟩ := CompactSpace.tendsto_subseq (fun j ↦ b (ns (ms (φ j))))
    have hsub : Tendsto (fun j ↦ φ (ψ j)) atTop atTop :=
      hφ.tendsto_atTop.comp hψ.tendsto_atTop
    have hα' : Tendsto (fun j ↦ a (ns (ms (φ (ψ j))))) atTop (𝓝 α) :=
      hα.comp hψ.tendsto_atTop
    have hβ' : Tendsto (fun j ↦ b (ns (ms (φ (ψ j))))) atTop (𝓝 β) := hβ
    have hαβ : α + β = A + B :=
      tendsto_nhds_unique (hα'.add hβ') (hsum.comp (hns.comp (hms.comp hsub)))
    have hlow : ∀ {c : ℕ → ℝ≥0∞} {C γ : ℝ≥0∞}, C ≤ liminf (fun j ↦ c (ns (ms j))) atTop →
        Tendsto (fun j ↦ c (ns (ms (φ (ψ j))))) atTop (𝓝 γ) → C ≤ γ := by
      intro c C γ hC hγ
      refine le_of_forall_lt_imp_le_of_dense fun e he ↦ ?_
      exact ge_of_tendsto hγ ((hsub.eventually
        (eventually_lt_of_lt_liminf (he.trans_le hC))).mono fun _ h ↦ h.le)
    have hAα := hlow ha hα'
    have hBβ := hlow hb hβ'
    have hαA : α ≤ A := by
      by_contra h
      exact ((ENNReal.add_lt_add_right hB (not_le.1 h)).trans_le
        (add_le_add le_rfl hBβ)).ne' hαβ
    have hβB : β ≤ B := by
      by_contra h
      exact ((ENNReal.add_lt_add_left hA (not_le.1 h)).trans_le
        (add_le_add hAα le_rfl)).ne' hαβ
    refine ⟨fun j ↦ ms (φ (ψ j)), ?_, ?_⟩
    · rwa [le_antisymm hαA hAα] at hα'
    · rwa [le_antisymm hβB hBβ] at hβ'
  exact ⟨tendsto_of_subseq_tendsto fun ns hns ↦ (key ns hns).imp fun _ h ↦ h.1,
    tendsto_of_subseq_tendsto fun ns hns ↦ (key ns hns).imp fun _ h ↦ h.2⟩

/-- The positivity set of a function continuous on the ball is relatively open, hence open. -/
private theorem isOpen_posSet_ball {x : E d} {r : ℝ} {f : E d → ℝ}
    (hf : ContinuousOn f (ball x r)) : IsOpen (posSet f (ball x r)) :=
  hf.isOpen_inter_preimage isOpen_ball isOpen_Ioi

/-- The positivity term of `energyJ` on a ball is the volume of the positivity set. -/
private theorem lintegral_posSet_eq {x : E d} {r : ℝ} {f : E d → ℝ}
    (hf : ContinuousOn f (ball x r)) :
    ∫⁻ y in ball x r, ENNReal.ofReal ((fun _ ↦ (1 : ℝ)) y ^ 2 *
      (posSet f (ball x r)).indicator 1 y) = volume (posSet f (ball x r)) := by
  have hm := (isOpen_posSet_ball hf).measurableSet
  have e : (fun y ↦ ENNReal.ofReal ((fun _ ↦ (1 : ℝ)) y ^ 2 *
      (posSet f (ball x r)).indicator 1 y)) = (posSet f (ball x r)).indicator 1 := by
    funext y
    by_cases hy : y ∈ posSet f (ball x r) <;> simp [hy]
  rw [e, lintegral_indicator_one hm, Measure.restrict_apply hm,
    inter_eq_left.2 (show posSet f (ball x r) ⊆ ball x r from fun y hy ↦ hy.1)]

/-- `J(f, B) = ∫_B |∇f|² + |{f > 0} ∩ B|` for `f` continuous on the ball `B`. -/
private theorem energyJ_ball_eq {x : E d} {r : ℝ} {f : E d → ℝ}
    (hf : ContinuousOn f (ball x r)) :
    energyJ (ball x r) (fun _ ↦ 1) f (∇ f) =
      (∫⁻ y in ball x r, ENNReal.ofReal (‖∇ f y‖ ^ 2)) + volume (posSet f (ball x r)) := by
  rw [energyJ_eq_add _ _ (measurable_gradient f).aestronglyMeasurable, lintegral_posSet_eq hf]

/-- The core of `tendsto_gradient_and_posSet_ball`, with the Lipschitz bound for every `k`. -/
private theorem tendsto_gradient_and_posSet_core {x : E d} {r ρ₀ : ℝ} (hrρ₀ : r ≤ ρ₀)
    {L : ℝ≥0} {u : ℕ → E d → ℝ} {u₀ : E d → ℝ}
    (hLk : ∀ k, LipschitzOnWith L (u k) (ball x ρ₀)) (hu₀ : LipschitzOnWith L u₀ (ball x ρ₀))
    (hunif : TendstoUniformlyOn u u₀ atTop (ball x ρ₀))
    (hJ : Tendsto (fun k ↦ energyJ (ball x r) (fun _ ↦ 1) (u k) (∇ (u k))) atTop
      (𝓝 (energyJ (ball x r) (fun _ ↦ 1) u₀ (∇ u₀)))) :
    Tendsto (fun k ↦ ∫ y in ball x r, ‖∇ (u k) y - ∇ u₀ y‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ volume (symmDiff (posSet (u k) (ball x r)) (posSet u₀ (ball x r))))
        atTop (𝓝 0) := by
  set B := ball x r with hBdef
  have hBρ : B ⊆ ball x ρ₀ := ball_subset_ball hrρ₀
  have hcont : ∀ k, ContinuousOn (u k) B := fun k ↦ (hLk k).continuousOn.mono hBρ
  have hcont₀ : ContinuousOn u₀ B := hu₀.continuousOn.mono hBρ
  set D : (E d → ℝ) → ℝ≥0∞ := fun f ↦ ∫⁻ y in B, ENNReal.ofReal (‖∇ f y‖ ^ 2) with hD
  have hbd : ∀ f : E d → ℝ, LipschitzOnWith L f (ball x ρ₀) → ∀ y ∈ B, ‖∇ f y‖ ≤ L :=
    fun f hf y hy ↦ norm_gradient_le_of_lipschitzOnWith isOpen_ball hf (hBρ hy)
  have hint : ∀ f : E d → ℝ, LipschitzOnWith L f (ball x ρ₀) →
      IntegrableOn (fun y ↦ ‖∇ f y‖ ^ 2) B := fun f hf ↦
    Measure.integrableOn_of_bounded (M := (L : ℝ) ^ 2) measure_ball_lt_top.ne
      ((measurable_gradient f).norm.pow_const 2).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦ by
        rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (hbd f hf y hy) 2)
  have hDeq : ∀ f : E d → ℝ, LipschitzOnWith L f (ball x ρ₀) →
      D f = ENNReal.ofReal (∫ y in B, ‖∇ f y‖ ^ 2) := fun f hf ↦
    (ofReal_integral_eq_lintegral_ofReal (hint f hf) (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  have hD₀ : D u₀ ≠ ⊤ := by rw [hDeq u₀ hu₀]; exact ENNReal.ofReal_ne_top
  have hP₀ : volume (posSet u₀ B) ≠ ⊤ :=
    ((measure_mono (sep_subset _ _)).trans_lt measure_ball_lt_top).ne
  have hsum : Tendsto (fun k ↦ D (u k) + volume (posSet (u k) B)) atTop
      (𝓝 (D u₀ + volume (posSet u₀ B))) := by
    rw [← energyJ_ball_eq hcont₀]
    exact hJ.congr fun k ↦ energyJ_ball_eq (hcont k)
  -- along subsequences: weak convergence of the gradients
  have hsubw : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoWeakL2 volume B (fun j ↦ ∇ (u (ns (φ j)))) (∇ u₀) atTop := by
    intro ns hns
    obtain ⟨-, φ, hφ, hweak⟩ := exists_subseq_tendstoWeakL2_gradient_ball
      (f := fun j ↦ u (ns j)) (fun j ↦ hLk (ns j)) fun s hs ↦ hns.eventually (hunif s hs)
    exact ⟨φ, hφ, hweak.mono_set measurableSet_ball hBρ⟩
  have hpt : ∀ y ∈ B, Tendsto (fun k ↦ u k y) atTop (𝓝 (u₀ y)) := fun y hy ↦
    hunif.tendsto_at (hBρ hy)
  obtain ⟨hDlim, hPlim⟩ := tendsto_of_tendsto_add_of_le_liminf hsum hD₀ hP₀ fun ns hns ↦ by
    obtain ⟨φ, hφ, hweak⟩ := hsubw ns hns
    refine ⟨φ, hφ.tendsto_atTop, ?_, ?_⟩
    · have h := lintegral_weighted_sq_le_liminf volume B _ _ hweak (fun _ ↦ 1)
        measurable_const (fun _ ↦ zero_le_one) 1 (fun _ ↦ le_rfl)
      simpa only [one_mul] using h
    · have hm : ∀ j, MeasurableSet (posSet (u (ns (φ j))) B) := fun j ↦
        (isOpen_posSet_ball (hcont _)).measurableSet
      rw [← lintegral_indicator_one (isOpen_posSet_ball hcont₀).measurableSet]
      simp_rw [← lintegral_indicator_one (hm _)]
      refine le_trans (lintegral_mono fun y ↦ ?_) (lintegral_liminf_le' fun j ↦
        (measurable_one.indicator (hm j)).aemeasurable)
      by_cases hy : y ∈ posSet u₀ B
      · have hev : ∀ᶠ j in atTop, (posSet (u (ns (φ j))) B).indicator 1 y = (1 : ℝ≥0∞) := by
          filter_upwards [(hns.comp hφ.tendsto_atTop).eventually
            ((hpt y hy.1).eventually (lt_mem_nhds hy.2))] with j hj
          exact indicator_of_mem (show y ∈ posSet (u (ns (φ j))) B from ⟨hy.1, hj⟩) _
        rw [(tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).liminf_eq,
          indicator_of_mem hy]
        rfl
      · rw [indicator_of_notMem hy]; exact zero_le
  refine ⟨tendsto_of_subseq_tendsto fun ns hns ↦ ?_, ?_⟩
  · -- strong convergence of the gradients
    obtain ⟨φ, hφ, hweak⟩ := hsubw ns hns
    set g : ℕ → E d → E d := fun j ↦ ∇ (u (ns (φ j)))
    set T : ℝ := ∫ y in B, ‖∇ u₀ y‖ ^ 2
    have hmem₀ : MemLp (∇ u₀) 2 (volume.restrict B) :=
      (memLp_gradient_ball (hu₀.mono hBρ)).1
    have h1 : Tendsto (fun j ↦ ∫ y in B, ‖g j y‖ ^ 2) atTop (𝓝 T) := by
      have h := (ENNReal.tendsto_toReal hD₀).comp
        (hDlim.comp (hns.comp hφ.tendsto_atTop))
      rw [Function.comp_def] at h
      simp only [Function.comp_def, hDeq _ (hLk _), hDeq _ hu₀] at h
      rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at h
      exact h.congr fun j ↦ ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)
    have h2 : Tendsto (fun j ↦ ∫ y in B, inner ℝ (g j y) (∇ u₀ y)) atTop (𝓝 T) := by
      have h := hweak.2.2 _ hmem₀
      simp only [real_inner_self_eq_norm_sq] at h
      exact h
    have hlim : Tendsto (fun j ↦ (∫ y in B, ‖g j y‖ ^ 2) -
        2 * (∫ y in B, inner ℝ (g j y) (∇ u₀ y)) + T) atTop (𝓝 (T - 2 * T + T)) :=
      (h1.sub (h2.const_mul 2)).add_const T
    rw [show T - 2 * T + T = 0 by ring] at hlim
    refine ⟨φ, hlim.congr fun j ↦ ?_⟩
    have hi1 : IntegrableOn (fun y ↦ ‖g j y‖ ^ 2) B := hint _ (hLk (ns (φ j)))
    have hi2 : IntegrableOn (fun y ↦ inner ℝ (g j y) (∇ u₀ y)) B :=
      Measure.integrableOn_of_bounded (M := (L : ℝ) * L) measure_ball_lt_top.ne
        (Measurable.inner (measurable_gradient _) (measurable_gradient _)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦
          (norm_inner_le_norm _ _).trans (mul_le_mul (hbd _ (hLk _) y hy) (hbd _ hu₀ y hy)
            (norm_nonneg _) L.2))
    have hsq : ∫ y in B, ‖∇ (u (ns (φ j))) y - ∇ u₀ y‖ ^ 2 =
        ∫ y in B, (‖g j y‖ ^ 2 - 2 * inner ℝ (g j y) (∇ u₀ y) + ‖∇ u₀ y‖ ^ 2) :=
      integral_congr_ae (ae_of_all _ fun y ↦ norm_sub_sq_real _ _)
    have hi3 : IntegrableOn (fun y ↦ ‖g j y‖ ^ 2 - 2 * inner ℝ (g j y) (∇ u₀ y)) B :=
      hi1.sub (hi2.const_mul 2)
    have hi4 : IntegrableOn (fun y ↦ 2 * inner ℝ (g j y) (∇ u₀ y)) B := hi2.const_mul 2
    rw [hsq, integral_add hi3 (hint _ hu₀), integral_sub hi1 hi4, integral_const_mul]
  · -- `L¹` convergence of the positivity sets
    set S : ℕ → Set (E d) := fun k ↦ posSet (u k) B
    set S₀ := posSet u₀ B
    have hSm : ∀ k, MeasurableSet (S k) := fun k ↦ (isOpen_posSet_ball (hcont k)).measurableSet
    have hS₀m : MeasurableSet S₀ := (isOpen_posSet_ball hcont₀).measurableSet
    have hlim0 : ∀ y, Tendsto (fun k ↦ (S₀ \ S k).indicator (1 : E d → ℝ≥0∞) y) atTop
        (𝓝 0) := by
      intro y
      by_cases hy : y ∈ S₀
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [(hpt y hy.1).eventually (lt_mem_nhds hy.2)] with k hk
        exact (indicator_of_notMem (fun (h : y ∈ S₀ \ S k) ↦
          h.2 (show y ∈ S k from ⟨hy.1, hk⟩)) _).symm
      · exact tendsto_const_nhds.congr fun k ↦
          (indicator_of_notMem (fun (h : y ∈ S₀ \ S k) ↦ hy h.1) _).symm
    have hfin : ∫⁻ y, B.indicator (1 : E d → ℝ≥0∞) y ≠ ⊤ := by
      rw [lintegral_indicator_one measurableSet_ball]; exact measure_ball_lt_top.ne
    have he : Tendsto (fun k ↦ volume (S₀ \ S k)) atTop (𝓝 0) := by
      have h := tendsto_lintegral_of_dominated_convergence (μ := volume)
        (F := fun k ↦ (S₀ \ S k).indicator (1 : E d → ℝ≥0∞)) (f := fun _ ↦ 0)
        (B.indicator 1) (fun k ↦ measurable_one.indicator (hS₀m.diff (hSm k)))
        (fun k ↦ ae_of_all _ fun y ↦ indicator_le_indicator_of_subset
          (fun z (hz : z ∈ S₀ \ S k) ↦ hz.1.1) (fun _ ↦ zero_le) y)
        hfin (ae_of_all _ hlim0)
      simpa only [lintegral_indicator_one (hS₀m.diff (hSm _)), lintegral_zero] using h
    -- `|S_k \ S₀| + |S₀| = |S_k| + |S₀ \ S_k|`
    have hid : ∀ k, volume (S k \ S₀) + volume S₀ = volume (S k) + volume (S₀ \ S k) := by
      intro k
      rw [← measure_sdiff_add_inter (S k) hS₀m, ← measure_inter_add_sdiff S₀ (hSm k),
        inter_comm]
      ring
    have hf : Tendsto (fun k ↦ volume (S k \ S₀)) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.sub (hPlim.add he) (tendsto_const_nhds (x := volume S₀))
        (Or.inr hP₀)
      rw [add_zero, tsub_self] at h
      exact h.congr fun k ↦ by rw [← hid k, ENNReal.add_sub_cancel_right hP₀]
    have h := hf.add he
    rw [add_zero] at h
    exact h.congr fun k ↦ (measure_symmDiff_eq (hSm k).nullMeasurableSet
      hS₀m.nullMeasurableSet).symm

/-- **Strong `L²` convergence of the gradients and `L¹` convergence of the positivity sets**
(Alt–Caffarelli 1981, §4.7). In the setting of
`isLocalEnergyMinimizer_of_tendstoLocallyUniformlyOn`, for every closed ball `B̄_r(x) ⊆ U` with
`r > 0`: `∫_{B_r(x)} |∇u_k - ∇u₀|² → 0` and `|({u_k > 0} △ {u₀ > 0}) ∩ B_r(x)| → 0`. No
non-degeneracy is needed: the energies converge (`tendsto_energyJ_ball`) and both parts of the
energy are lower semicontinuous. -/
public theorem tendsto_gradient_and_posSet_ball {U : Set (E d)} (hU : IsOpen U)
    {V : ℕ → Set (E d)} (hV : ∀ k, IsOpen (V k)) {u : ℕ → E d → ℝ} {u₀ : E d → ℝ}
    (hmin : ∀ k, IsLocalEnergyMinimizer (V k) (fun _ ↦ 1) (u k))
    (hVU : ∀ x r, closedBall x r ⊆ U → ∀ᶠ k in atTop, closedBall x r ⊆ V k)
    (hLip : ∀ x r, closedBall x r ⊆ U →
      ∃ L : ℝ≥0, ∀ᶠ k in atTop, LipschitzOnWith L (u k) (closedBall x r))
    (hconv : TendstoLocallyUniformlyOn u u₀ atTop U) {x : E d} {r : ℝ} (hr : 0 < r)
    (hB : closedBall x r ⊆ U) :
    Tendsto (fun k ↦ ∫ y in ball x r, ‖∇ (u k) y - ∇ u₀ y‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ volume (symmDiff (posSet (u k) (ball x r)) (posSet u₀ (ball x r))))
        atTop (𝓝 0) := by
  obtain ⟨ρ₀, hrρ₀, -, L, hdata, hu₀, hunif⟩ := exists_ball_data hU hVU hLip hconv hr.le hB
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hdata
  have hJ := (tendsto_energyJ_ball hU hV hmin hVU hLip hconv hr hB).comp
    (tendsto_add_atTop_nat k₀)
  have h := tendsto_gradient_and_posSet_core (u := fun k ↦ u (k + k₀)) hrρ₀.le
    (fun k ↦ (hk₀ (k + k₀) (Nat.le_add_left _ _)).2.mono ball_subset_closedBall)
    (hu₀.mono ball_subset_closedBall)
    (fun s hs ↦ (tendsto_add_atTop_nat k₀).eventually
      ((hunif.mono ball_subset_closedBall) s hs)) hJ
  exact ⟨(tendsto_add_atTop_iff_nat k₀).1 h.1, (tendsto_add_atTop_iff_nat k₀).1 h.2⟩

end EllipticBernoulli
