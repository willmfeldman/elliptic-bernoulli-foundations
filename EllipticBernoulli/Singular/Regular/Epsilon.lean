/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Singular
public import EllipticBernoulli.Defs.Regularity
import EllipticBernoulli.Singular.Regular.Basic
import EllipticBernoulli.Singular.Regular.Rescale
import EllipticBernoulli.Singular.Compactness.Blowup
import EllipticBernoulli.QuantChart.Two
import EllipticBernoulli.QuantChart.Restrict
import EllipticBernoulli.Hodograph.Chart

/-!
# ε-regularity: flat points are regular

Let `d ≥ 2`, `U` open, `u ≥ 0` continuous on `U` and a local minimizer of
`J(v; B) = ∫_B |∇v|² + 1_{v>0}` in `U`.

* `isRegularFreeBoundaryPoint_of_isBlowupLimit`: a free-boundary point at which some blow-up is
  the half-plane solution `(y · e)₊` is regular (`flat_chart`).
* `exists_epsRegularity`: there is `ε₀(d) > 0` such that, if `B_r(x) ⊆ U` and
  `|u(x + r y)/r - (y · e)₊| ≤ ε₀` on `B_1` for a unit vector `e`, then every free-boundary
  point of `u` in `B_{r/2}(x)` is regular (`quantFlatChart` applied to the rescaling, De Silva
  (2011) and Kinderlehrer–Nirenberg (1977)).

## References

* D. De Silva, *Free boundary regularity for a problem with right hand side*, Interfaces Free Bound.
  13 (2011), no. 2, 223–238.
* D. Kinderlehrer, L. Nirenberg, *Regularity in free boundary problems*, Ann. Sc. Norm. Sup. Pisa
  Cl. Sci. (4) 4 (1977), no. 2, 373–391.
* B. Velichkov, *Regularity of the One-phase Free Boundaries*, Lecture Notes of the Unione
  Matematica Italiana 28, Springer, 2023.
-/

open Set Filter Topology Metric InnerProductSpace

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- **A flat blow-up makes a free-boundary point regular** (Kinderlehrer–Nirenberg (1977), De
Silva (2011); `flat_chart`). -/
theorem isRegularFreeBoundaryPoint_of_isBlowupLimit (hd : 2 ≤ d) {U : Set (E d)}
    {u : E d → ℝ} {x₀ e : E d} (hU : IsOpen U) (hc : ContinuousOn u U)
    (hnn : ∀ x ∈ U, 0 ≤ u x) (hmin : IsLocalEnergyMinimizer U (fun _ ↦ 1) u)
    (hx₀ : x₀ ∈ freeBoundary u U) (he : ‖e‖ = 1)
    (hblow : IsBlowupLimit u x₀ (fun y ↦ max (inner ℝ y e) 0)) :
    IsRegularFreeBoundaryPoint U u x₀ := by
  obtain ⟨ρ, hρ, hρU, F, hF, hu, -, hgrad, hlap, -⟩ := flat_chart hd hU hc hnn hmin hx₀ he hblow
  exact isRegularFreeBoundaryPoint_of_chart isOpen_ball hρU hF hu hgrad hlap (mem_ball_self hρ)
    hx₀

/-- **ε-regularity at a scale** (De Silva (2011), Theorem 1.1, through `quantFlatChart`). For
`d ≥ 2` there is `ε₀ > 0` such that: if `U` is open, `u ≥ 0` is continuous on `U` and a local
minimizer of `J` in `U`, `B_r(x) ⊆ U`, `‖e‖ = 1`, and `|u(x + r y)/r - (y · e)₊| ≤ ε₀` for
`y ∈ B_1`, then every free-boundary point of `u` in `B_{r/2}(x)` is regular. -/
theorem exists_epsRegularity (hd : 2 ≤ d) :
    ∃ ε₀ > 0, ∀ {U : Set (E d)} {u : E d → ℝ} {x e : E d} {r : ℝ}, IsOpen U →
      ContinuousOn u U → (∀ y ∈ U, 0 ≤ u y) → IsLocalEnergyMinimizer U (fun _ ↦ 1) u →
      0 < r → ball x r ⊆ U → ‖e‖ = 1 →
      (∀ y ∈ ball (0 : E d) 1, |blowup u x r y - max (inner ℝ y e) 0| ≤ ε₀) →
      ∀ z ∈ ball x (r / 2), z ∈ freeBoundary u U → IsRegularFreeBoundaryPoint U u z := by
  obtain ⟨ε₀, hε₀, α, -, C, -, hQ⟩ := quantFlatChart hd
  refine ⟨ε₀, hε₀, fun {U u x e r} hU hc hnn hmin hr hB he hflat z hz hfb ↦ ?_⟩
  have hball : ∀ y ∈ ball (0 : E d) 1, x + r • y ∈ ball x r := by
    intro y hy
    rw [mem_ball, dist_zero_right] at hy
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  have hsub : ball (0 : E d) 1 ⊆ (fun y ↦ x + r • y) ⁻¹' U := fun y hy ↦ hB (hball y hy)
  have hwc : ContinuousOn (blowup u x r) (ball 0 1) :=
    (hc.comp (by fun_prop : Continuous fun y : E d ↦ x + r • y).continuousOn
      fun y hy ↦ hsub hy).div_const r
  have hwnn : ∀ y ∈ ball (0 : E d) 1, 0 ≤ blowup u x r y := fun y hy ↦
    div_nonneg (hnn _ (hsub hy)) hr.le
  have hwmin : IsLocalEnergyMinimizer (ball 0 1) (fun _ ↦ 1) (blowup u x r) :=
    (blowup_isLocalEnergyMinimizer hU hmin x hr).mono (hU.preimage (by fun_prop)) isOpen_ball
      hsub
  obtain ⟨F, hF, hu, hgrad, hlap, -⟩ := hQ hwc hwnn hwmin he le_rfl hflat
  set y : E d := r⁻¹ • (z - x) with hydef
  have hzy : z = x + r • y := by
    rw [hydef, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hy : y ∈ ball (0 : E d) (1 / 2) := by
    rw [mem_ball, dist_zero_right, hydef, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
      ← dist_eq_norm, inv_mul_lt_iff₀ hr]
    have := mem_ball.1 hz
    linarith
  have hyfb : y ∈ freeBoundary (blowup u x r) ((fun w ↦ x + r • w) ⁻¹' U) :=
    (mem_freeBoundary_blowup_iff x hr y).2 (hzy ▸ hfb)
  have hreg := isRegularFreeBoundaryPoint_of_chart isOpen_ball
    ((ball_subset_ball (by norm_num)).trans hsub) hF hu hgrad hlap hy hyfb
  rw [hzy]
  exact hreg.of_blowup hr

end EllipticBernoulli
