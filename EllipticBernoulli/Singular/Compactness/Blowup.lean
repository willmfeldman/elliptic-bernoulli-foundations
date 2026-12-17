/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Regularity
public import EllipticBernoulli.Defs.Variational
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import EllipticBernoulli.Singular.Compactness.Stability
import EllipticBernoulli.Singular.Compactness.Lsc
import EllipticBernoulli.Singular.Lipschitz
import EllipticBernoulli.QuantChart.LocalChart
import EllipticBernoulli.QuantChart.Scaling
import EllipticBernoulli.Classical.BlowupExtraction
import EllipticBernoulli.Viscosity.Local

/-!
# Blow-ups of local minimizers at (moving) free-boundary points

Let `d ≥ 2`, `U` open, `u ≥ 0` continuous on `U` and a local minimizer of
`J(v, B) = ∫_B |∇v|² + |{v > 0} ∩ B|` in `U`. Let `x k ∈ freeBoundary u U` with `x k → x₀ ∈ U`
and `r k → 0⁺`. The rescalings `u_k = blowup u (x k) (r k)`, `u_k(y) = u(x_k + r_k y) / r_k`:

* `blowup_isLocalEnergyMinimizer`: `u_k` is a local minimizer in `V k = (x_k + r_k ·)⁻¹ U`;
* `eventually_closedBall_subset_preimage`: every closed ball lies in `V k` for `k` large;
* `exists_lipschitzOnWith_blowup`: for a constant `C` (the universal Lipschitz constant of
  `IsLocalEnergyMinimizer.lipschitzOnWith_of_mem_freeBoundary`), every closed ball eventually lies
  where `u_k` is `C`-Lipschitz.

So the sequence satisfies the hypotheses of `isLocalEnergyMinimizer_of_tendstoLocallyUniformlyOn`
with `U = ℝᵈ`, and of its companions `tendsto_energyJ_ball` and
`tendsto_gradient_and_posSet_ball`.

* `exists_blowup_limit`: a subsequence converges locally uniformly on `ℝᵈ` to a Lipschitz global
  minimizer `u₀ ≥ 0` with `u₀ 0 = 0` and `0 ∈ freeBoundary u₀ univ` (non-degeneracy passes to the
  limit).

Homogeneity (for a fixed centre) is in `Singular/Compactness/Homogeneity.lean`.
-/

open Set Filter Topology MeasureTheory Metric
open scoped NNReal

namespace EllipticBernoulli

variable {d : ℕ}

section Hyps

variable {U : Set (E d)} {u : E d → ℝ} {x : ℕ → E d} {x₀ : E d} {r : ℕ → ℝ}

/-- The rescaled domains. -/
private theorem isOpen_preimage_affine (hU : IsOpen U) (z : E d) (s : ℝ) :
    IsOpen ((fun y ↦ z + s • y) ⁻¹' U) :=
  hU.preimage (by fun_prop)

/-- The blow-up `u_{z,s}` is a local minimizer in `(z + s ·)⁻¹ U`. -/
public theorem blowup_isLocalEnergyMinimizer (hU : IsOpen U)
    (hmin : IsLocalEnergyMinimizer U (fun _ ↦ 1) u) (z : E d) {s : ℝ} (hs : 0 < s) :
    IsLocalEnergyMinimizer ((fun y ↦ z + s • y) ⁻¹' U) (fun _ ↦ 1) (blowup u z s) :=
  hmin.rescale hU z hs

/-- Around a point `x₀ ∈ U`, a radius `R > 0` with `B̄_{4R}(x₀) ⊆ U`. -/
private theorem exists_radius (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ R > 0, closedBall x₀ (4 * R) ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  exact ⟨ε / 8, by positivity, (closedBall_subset_ball (by linarith)).trans hεU⟩

/-- Eventually, `x_k + r_k B̄_s(y) ⊆ B_{2R}(x₀)`. -/
private theorem eventually_affine_mem_ball (hxlim : Tendsto x atTop (𝓝 x₀))
    (hr : ∀ k, 0 < r k) (hr0 : Tendsto r atTop (𝓝 0)) {R : ℝ} (hR : 0 < R) (y : E d)
    (s : ℝ) : ∀ᶠ k in atTop, dist (x k) x₀ < R ∧ r k * (‖y‖ + s + 1) < R ∧
      ∀ z ∈ closedBall y s, x k + r k • z ∈ ball x₀ (2 * R) := by
  have h1 : ∀ᶠ k in atTop, dist (x k) x₀ < R := Metric.tendsto_nhds.1 hxlim R hR
  have h2 : ∀ᶠ k in atTop, r k * (‖y‖ + s + 1) < R := by
    have := (hr0.mul_const (‖y‖ + s + 1)).eventually (gt_mem_nhds (by rw [zero_mul]; exact hR))
    exact this
  filter_upwards [h1, h2] with k hk1 hk2
  refine ⟨hk1, hk2, fun z hz ↦ ?_⟩
  have hz' : ‖z‖ ≤ ‖y‖ + s := by
    have := norm_le_norm_add_norm_sub' z y
    rw [mem_closedBall, dist_eq_norm] at hz
    linarith
  rw [mem_ball]
  calc dist (x k + r k • z) x₀ ≤ dist (x k + r k • z) (x k) + dist (x k) x₀ := dist_triangle _ _ _
    _ < r k * (‖y‖ + s + 1) + R := by
        refine add_lt_add_of_le_of_lt ?_ hk1
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hr k).le]
        exact mul_le_mul_of_nonneg_left (by linarith) (hr k).le
    _ < 2 * R := by linarith

/-- **Every closed ball eventually lies in the rescaled domain.** -/
public theorem eventually_closedBall_subset_preimage (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hr : ∀ k, 0 < r k) (hr0 : Tendsto r atTop (𝓝 0))
    (y : E d) (s : ℝ) :
    ∀ᶠ k in atTop, closedBall y s ⊆ (fun z ↦ x k + r k • z) ⁻¹' U := by
  obtain ⟨R, hR, hRU⟩ := exists_radius hU hx₀
  filter_upwards [eventually_affine_mem_ball hxlim hr hr0 hR y s] with k hk z hz
  exact hRU (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
    (hk.2.2 z hz))

/-- `R / r_k → ∞` for `r_k → 0⁺`. -/
private theorem tendsto_div_atTop (hr : ∀ k, 0 < r k) (hr0 : Tendsto r atTop (𝓝 0)) {R : ℝ}
    (hR : 0 < R) : Tendsto (fun k ↦ R / r k) atTop atTop := by
  have h : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hr0, Eventually.of_forall hr⟩
  simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp h).const_mul_atTop hR

/-- **Uniform Lipschitz bound for blow-ups at free-boundary points.** For `d ≥ 1` there is `C`
such that, if `x k ∈ freeBoundary u U` converge to `x₀ ∈ U` and `r k → 0⁺`, then for some
`R > 0`, eventually `blowup u (x k) (r k)` is `C`-Lipschitz on `B_{R / r_k}(0)`. -/
public theorem exists_lipschitzOnWith_blowup (hd : 1 ≤ d) :
    ∃ C : ℝ≥0, ∀ {U : Set (E d)} {u : E d → ℝ} {x : ℕ → E d} {x₀ : E d} {r : ℕ → ℝ},
      IsOpen U → ContinuousOn u U → (∀ y ∈ U, 0 ≤ u y) →
      IsLocalEnergyMinimizer U (fun _ ↦ 1) u → x₀ ∈ U → (∀ k, x k ∈ freeBoundary u U) →
      Tendsto x atTop (𝓝 x₀) → (∀ k, 0 < r k) →
      ∃ R > 0, ∀ᶠ k in atTop, LipschitzOnWith C (blowup u (x k) (r k)) (ball 0 (R / r k)) := by
  obtain ⟨C, -, hC⟩ := IsLocalEnergyMinimizer.lipschitzOnWith_of_mem_freeBoundary hd
  refine ⟨C.toNNReal, fun {U u x x₀ r} hU hc hnn hmin hx₀ hx hxlim hr ↦ ?_⟩
  obtain ⟨R, hR, hRU⟩ := exists_radius hU hx₀
  refine ⟨R / 2, half_pos hR, ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 hxlim R hR] with k hk
  -- `u` is `C`-Lipschitz on `B_{R/2}(x_k)`
  have hB : closedBall (x k) (2 * R) ⊆ U := fun z hz ↦ hRU (by
    rw [mem_closedBall] at hz ⊢
    linarith [dist_triangle z (x k) x₀])
  have hL := (hC U u (x k) R hU hc hnn hmin hR (hx k) hB).1
  have hmem : ∀ z ∈ ball (0 : E d) (R / 2 / r k), x k + r k • z ∈ ball (x k) (R / 2) := by
    intro z hz
    rw [mem_ball, dist_zero_right, lt_div_iff₀ (hr k)] at hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hr k).le]
    linarith
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  have h := hL.dist_le_mul _ (hmem a ha) _ (hmem b hb)
  have hab : dist (x k + r k • a) (x k + r k • b) = r k * dist a b := by
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg (hr k).le]
  rw [hab] at h
  simp only [blowup, Real.dist_eq]
  rw [← sub_div, abs_div, abs_of_pos (hr k), div_le_iff₀ (hr k), ← Real.dist_eq]
  calc dist (u (x k + r k • a)) (u (x k + r k • b)) ≤ C.toNNReal * (r k * dist a b) := h
    _ = C.toNNReal * dist a b * r k := by ring

/-- Closed-ball form of `exists_lipschitzOnWith_blowup`. -/
public theorem eventually_lipschitzOnWith_closedBall_of_ball {C : ℝ≥0} {f : ℕ → E d → ℝ}
    (hr : ∀ k, 0 < r k) (hr0 : Tendsto r atTop (𝓝 0)) {R : ℝ} (hR : 0 < R)
    (hf : ∀ᶠ k in atTop, LipschitzOnWith C (f k) (ball 0 (R / r k))) (y : E d) (s : ℝ) :
    ∀ᶠ k in atTop, LipschitzOnWith C (f k) (closedBall y s) := by
  filter_upwards [hf, (tendsto_div_atTop hr hr0 hR).eventually_gt_atTop (‖y‖ + s)]
    with k hk hk'
  refine hk.mono fun z hz ↦ ?_
  rw [mem_ball, dist_zero_right]
  rw [mem_closedBall, dist_eq_norm] at hz
  linarith [norm_le_norm_add_norm_sub' z y]

end Hyps

/-! ### The blow-up limit -/

/-- **Blow-ups at (moving) free-boundary points.** Let `d ≥ 2`, `U` open, `u ≥ 0` continuous on
`U` and a local minimizer of `J` in `U`; let `x k ∈ freeBoundary u U` with `x k → x₀ ∈ U` and
`r k → 0⁺`. Then along a subsequence `blowup u (x k) (r k) → u₀` locally uniformly on `ℝᵈ`, where
`u₀` is Lipschitz, nonnegative, a global minimizer of `J`, `u₀ 0 = 0` and
`0 ∈ freeBoundary u₀ univ`. (Alt–Caffarelli 1981, §4.7; homogeneity for a fixed centre is
`exists_blowup_limit_homogeneous`.) -/
public theorem exists_blowup_limit (hd : 2 ≤ d) {U : Set (E d)} {u : E d → ℝ} {x : ℕ → E d}
    {x₀ : E d} {r : ℕ → ℝ} (hU : IsOpen U) (hc : ContinuousOn u U) (hnn : ∀ y ∈ U, 0 ≤ u y)
    (hmin : IsLocalEnergyMinimizer U (fun _ ↦ 1) u) (hx₀ : x₀ ∈ U)
    (hx : ∀ k, x k ∈ freeBoundary u U) (hxlim : Tendsto x atTop (𝓝 x₀)) (hr : ∀ k, 0 < r k)
    (hr0 : Tendsto r atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u₀ : E d → ℝ, ∃ L : ℝ≥0, LipschitzWith L u₀ ∧
      TendstoLocallyUniformly (fun k ↦ blowup u (x (φ k)) (r (φ k))) u₀ atTop ∧
      IsLocalEnergyMinimizer univ (fun _ ↦ 1) u₀ ∧ (∀ y, 0 ≤ u₀ y) ∧ u₀ 0 = 0 ∧
      0 ∈ freeBoundary u₀ univ := by
  obtain ⟨C, hC⟩ := exists_lipschitzOnWith_blowup (d := d) (by omega)
  obtain ⟨R, hR, hLev⟩ := hC hU hc hnn hmin hx₀ hx hxlim hr
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hLev
  have hux : ∀ k, u (x k) = 0 := fun k ↦ eq_zero_of_mem_freeBoundary hU hc hnn (hx k)
  obtain ⟨φ, hφ, u₀, hu₀L, hconv⟩ := exists_blowup_subseq
    (f := fun k ↦ blowup u (x (k + k₀)) (r (k + k₀))) (ρ := fun k ↦ R / r (k + k₀))
    ((tendsto_div_atTop hr hr0 hR).comp (tendsto_add_atTop_nat k₀))
    (fun k ↦ div_pos hR (hr _)) (fun k ↦ hk₀ (k + k₀) (Nat.le_add_left _ _)) (M := 0)
    (fun k ↦ by simp [blowup, hux])
  set ψ : ℕ → ℕ := fun k ↦ φ k + k₀ with hψdef
  have hψ : StrictMono ψ := fun a b hab ↦ by simpa [hψdef] using hφ hab
  have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hconv' : TendstoLocallyUniformly (fun k ↦ blowup u (x (ψ k)) (r (ψ k))) u₀ atTop :=
    hconv
  have hxs : Tendsto (fun k ↦ x (ψ k)) atTop (𝓝 x₀) := hxlim.comp hψt
  have hrs : ∀ k, 0 < r (ψ k) := fun k ↦ hr _
  have hr0s : Tendsto (fun k ↦ r (ψ k)) atTop (𝓝 0) := hr0.comp hψt
  have hsub := eventually_closedBall_subset_preimage hU hx₀ hxs hrs hr0s
  have hpt : ∀ y, Tendsto (fun k ↦ blowup u (x (ψ k)) (r (ψ k)) y) atTop (𝓝 (u₀ y)) :=
    fun y ↦ (tendstoLocallyUniformlyOn_univ.2 hconv').tendsto_at (mem_univ y)
  refine ⟨ψ, hψ, u₀, C, hu₀L, hconv', ?_, ?_, ?_, ?_⟩
  · exact isLocalEnergyMinimizer_of_tendstoLocallyUniformlyOn isOpen_univ
      (fun k ↦ isOpen_preimage_affine hU _ _)
      (fun k ↦ blowup_isLocalEnergyMinimizer hU hmin _ (hrs k))
      (fun y s _ ↦ hsub y s)
      (fun y s _ ↦ ⟨C, eventually_lipschitzOnWith_closedBall_of_ball hrs hr0s hR
        (hψt.eventually hLev) y s⟩)
      (tendstoLocallyUniformlyOn_univ.2 hconv')
  · intro y
    refine ge_of_tendsto (hpt y) ?_
    filter_upwards [hsub y 0] with k hk
    exact div_nonneg (hnn _ (hk (mem_closedBall_self le_rfl))) (hrs k).le
  · exact tendsto_nhds_unique (hpt 0) (by simp [blowup, hux])
  · -- non-degeneracy passes to the limit
    have hnd := nondegenerate_of_isLocalEnergyMinimizer hd hU hc hnn hmin
    have hc₀ := ndConst_pos hd
    have hpos : ∀ ρ, 0 < ρ → ∃ w ∈ closedBall (0 : E d) ρ, 0 < u₀ w := by
      intro ρ hρ
      have hunif := (tendstoLocallyUniformly_iff_forall_isCompact.1 hconv') _
        (isCompact_closedBall (0 : E d) ρ)
      obtain ⟨k, hk1, hk2⟩ := ((hsub 0 ρ).and (Metric.tendstoUniformlyOn_iff.1 hunif
        (ndConst d * ρ / 2) (by positivity))).exists
      have hB : closedBall (x (ψ k)) (r (ψ k) * ρ) ⊆ U := by
        intro z hz
        have hw : (r (ψ k))⁻¹ • (z - x (ψ k)) ∈ closedBall (0 : E d) ρ := by
          rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
            (inv_nonneg.2 (hrs k).le), inv_mul_le_iff₀ (hrs k), ← dist_eq_norm]
          exact mem_closedBall.1 hz
        have := hk1 hw
        simp only [mem_preimage, smul_smul, mul_inv_cancel₀ (hrs k).ne', one_smul,
          add_sub_cancel] at this
        exact this
      obtain ⟨y, hy, hyu⟩ := hnd (x (ψ k)) (frontier_subset_closure (hx (ψ k)).1)
        (r (ψ k) * ρ) (mul_pos (hrs k) hρ) hB
      set w := (r (ψ k))⁻¹ • (y - x (ψ k)) with hwdef
      have hw : w ∈ closedBall (0 : E d) ρ := by
        rw [mem_closedBall, dist_zero_right, hwdef, norm_smul, Real.norm_of_nonneg
          (inv_nonneg.2 (hrs k).le), inv_mul_le_iff₀ (hrs k), ← dist_eq_norm]
        exact mem_closedBall.1 hy
      have hbw : ndConst d * ρ ≤ blowup u (x (ψ k)) (r (ψ k)) w := by
        simp only [blowup, hwdef, smul_smul, mul_inv_cancel₀ (hrs k).ne', one_smul,
          add_sub_cancel]
        rw [le_div_iff₀ (hrs k)]
        linarith
      have hd2 := hk2 w hw
      rw [Real.dist_eq] at hd2
      refine ⟨w, hw, ?_⟩
      have : ndConst d * ρ / 2 > 0 := by positivity
      linarith [(abs_lt.1 hd2).1]
    have h00 : u₀ 0 = 0 := tendsto_nhds_unique (hpt 0) (by simp [blowup, hux])
    refine ⟨⟨?_, fun h ↦ ?_⟩, mem_univ _⟩
    · refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
      obtain ⟨w, hw, hw0⟩ := hpos (ε / 2) (half_pos hε)
      refine ⟨w, ⟨mem_univ _, hw0⟩, ?_⟩
      rw [dist_comm]
      exact (mem_closedBall.1 hw).trans_lt (half_lt_self hε)
    · have := (interior_subset h : (0 : E d) ∈ posSet u₀ univ).2
      rw [h00] at this
      exact lt_irrefl _ this

end EllipticBernoulli
