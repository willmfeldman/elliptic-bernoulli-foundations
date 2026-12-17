/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Variational
public import EllipticBernoulli.Basic.Setting
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import EllipticBernoulli.Singular.Lipschitz
import EllipticBernoulli.Singular.Component
import EllipticBernoulli.QuantChart.LocalChart
import EllipticBernoulli.Harmonic.Harnack
import EllipticBernoulli.Viscosity.Harmonic
import EllipticBernoulli.Viscosity.Local
import EllipticBernoulli.Variational.OneSided

/-!
# Corkscrew balls and two-sided distance bounds for minimizers

Let `d ≥ 2`, `U ⊆ ℝᵈ` open and `u ≥ 0` a continuous local minimizer of
`J(v, B) = ∫_B |∇v|² + |{v > 0} ∩ B|` in `U`. All constants below depend on `d` only.

## Main results

* `exists_mul_le_of_ball_subset_posSet` (interior non-degeneracy): if `B_r(x) ⊆ {u > 0}` and
  `B̄_r(x) ⊆ U`, then `u(x) ≥ c r`.
* `exists_corkscrew` (interior corkscrew condition): if `x ∈ closure {u > 0}` and
  `B̄_{2r}(x) ⊆ U`, there is a ball `B_{cr}(y) ⊆ {u > 0} ∩ B_r(x)` on which `u ≥ c r`.
* `exists_le_mul_dist_of_eq_zero` (linear growth): if `u(z) = 0` and `B̄_{8|x - z|}(z) ⊆ U`, then
  `u(x) ≤ K |x - z|`.
* `exists_mul_infDist_le_and_le_mul_infDist`: with `δ(x) = dist(x, ℝᵈ \ {u > 0})`,
  `c δ(x) ≤ u(x) ≤ K δ(x)` at every `x ∈ {u > 0}` with `B̄_{9 δ(x)}(x) ⊆ U`.

These are the standard consequences of the Lipschitz bound and of non-degeneracy
(Alt–Caffarelli 1981, Lemmas 3.2–3.4; see also Caffarelli–Salsa, *A Geometric Approach to Free
Boundary Problems*, Ch. 1). The lower bound combines non-degeneracy on `B_{r/4}(x)` with Harnack's
inequality on `B_r(x) ⊆ {u > 0}`.
-/

open Set Metric InnerProductSpace

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- **Interior non-degeneracy.** For `2 ≤ d` there is `c = c(d) > 0` such that: if `u ≥ 0` is a
continuous local minimizer (`Q ≡ 1`) in the open set `U`, `B_r(x) ⊆ {u > 0}` and `B̄_r(x) ⊆ U`,
then `c r ≤ u(x)`. -/
theorem exists_mul_le_of_ball_subset_posSet (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (U : Set (E d)) (u : E d → ℝ) (x : E d) (r : ℝ), IsOpen U →
      ContinuousOn u U → (∀ y ∈ U, 0 ≤ u y) → IsLocalEnergyMinimizer U (fun _ ↦ 1) u →
      0 < r → ball x r ⊆ posSet u U → closedBall x r ⊆ U → c * r ≤ u x := by
  set H : ℝ := ((3 : ℝ) ^ d) ^ 8 with hH
  have hH0 : 0 < H := by positivity
  refine ⟨ndConst d / (4 * H), div_pos (ndConst_pos hd) (by positivity), ?_⟩
  intro U u x r hU hc hnn hmin hr hpos hB
  have hvisc : IsViscSolution U (fun _ ↦ 1) u :=
    IsLocalEnergyMinimizer.isViscSolution hU continuousOn_const (fun _ _ ↦ zero_le_one) hc hnn
      hmin
  have hHarm : HarmonicOnNhd u (posSet u U) := IsViscSolution.harmonicOnNhd_posSet hU hvisc
  have hx : x ∈ closure (posSet u U) := subset_closure (hpos (mem_ball_self hr))
  obtain ⟨y, hy, huy⟩ := nondegenerate_of_isLocalEnergyMinimizer hd hU hc hnn hmin x hx (r / 4)
    (by positivity) ((closedBall_subset_closedBall (by linarith)).trans hB)
  have h2 : ball x (2 * (r / 2)) = ball x r := by rw [show 2 * (r / 2) = r by ring]
  have hharn := harnack_ball_explicit u x (r / 2) (by positivity)
    (h2 ▸ hHarm.mono hpos) (fun z hz ↦ ((hpos (h2 ▸ hz)).2).le)
  have hyb : y ∈ ball x (r / 2) := mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith))
  have := hharn y hyb x (mem_ball_self (by positivity))
  rw [← hH] at this
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [ndConst_pos hd]

/-- **Interior corkscrew condition.** For `2 ≤ d` there is `c = c(d) > 0` such that: if `u ≥ 0` is
a continuous local minimizer (`Q ≡ 1`) in the open set `U`, `x ∈ closure {u > 0}` (for instance a
free-boundary point) and `B̄_{2r}(x) ⊆ U`, then there is `y` with `B_{cr}(y) ⊆ {u > 0} ∩ B_r(x)`
and `u ≥ c r` on `B_{cr}(y)`. -/
theorem exists_corkscrew (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (U : Set (E d)) (u : E d → ℝ) (x : E d) (r : ℝ), IsOpen U →
      ContinuousOn u U → (∀ y ∈ U, 0 ≤ u y) → IsLocalEnergyMinimizer U (fun _ ↦ 1) u →
      x ∈ closure (posSet u U) → 0 < r → closedBall x (2 * r) ⊆ U →
      ∃ y : E d, ball y (c * r) ⊆ posSet u U ∩ ball x r ∧ ∀ z ∈ ball y (c * r), c * r ≤ u z := by
  obtain ⟨c₀, hc₀, h⟩ := exists_ball_subset_component hd
  refine ⟨c₀ / 2, half_pos hc₀, ?_⟩
  intro U u x r hU hc hnn hmin hx hr hB
  obtain ⟨p, hp, hpx⟩ := Metric.mem_closure_iff.1 hx (r / 2) (half_pos hr)
  have hBp : closedBall p (2 * (r / 2)) ⊆ U := fun z hz ↦ hB (by
    rw [mem_closedBall] at hz ⊢
    linarith [dist_triangle z p x, dist_comm x p])
  obtain ⟨y, hy, hyu⟩ := h U u p p (r / 2) hU hc hnn hmin
    (subset_closure (mem_connectedComponentIn hp)) (half_pos hr) hBp
  have hcr : c₀ / 2 * r = c₀ * (r / 2) := by ring
  refine ⟨y, hcr ▸ fun z hz ↦ ⟨connectedComponentIn_subset _ _ (hy hz).1, ?_⟩,
    hcr ▸ hyu⟩
  have := mem_ball.1 (hy hz).2
  rw [mem_ball]
  linarith [dist_triangle z p x, dist_comm x p]

/-- **Linear growth from a zero.** For `1 ≤ d` there is `K = K(d) ≥ 0` such that: if `u ≥ 0` is a
continuous local minimizer (`Q ≡ 1`) in the open set `U`, `u(z) = 0` and
`B̄_{8|x - z|}(z) ⊆ U`, then `u(x) ≤ K |x - z|`. -/
theorem exists_le_mul_dist_of_eq_zero (hd : 1 ≤ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (U : Set (E d)) (u : E d → ℝ) (x z : E d), IsOpen U →
      ContinuousOn u U → (∀ y ∈ U, 0 ≤ u y) → IsLocalEnergyMinimizer U (fun _ ↦ 1) u →
      u z = 0 → closedBall z (8 * dist x z) ⊆ U → u x ≤ K * dist x z := by
  obtain ⟨C, hC, h⟩ := IsLocalEnergyMinimizer.lipschitzOnWith_of_eq_zero hd (d := d)
  refine ⟨4 * C, by positivity, ?_⟩
  intro U u x z hU hc hnn hmin hz hB
  rcases eq_or_ne x z with rfl | hxz
  · rw [hz, dist_self, mul_zero]
  have hpos : 0 < dist x z := dist_pos.2 hxz
  have h' := (h U u z (4 * dist x z) hU hc hnn hmin (by positivity) hz
    (by rw [show 2 * (4 * dist x z) = 8 * dist x z by ring]; exact hB)).2 x
    (mem_ball.2 (by linarith))
  linarith

/-- **Two-sided distance bounds.** For `2 ≤ d` there are `c = c(d) > 0` and `K = K(d) ≥ 0` such
that: if `u ≥ 0` is a continuous local minimizer (`Q ≡ 1`) in the open set `U`, `x ∈ {u > 0}`,
the complement of `{u > 0}` is nonempty, `δ = dist(x, ℝᵈ \ {u > 0})` and `B̄_{9δ}(x) ⊆ U`, then
`c δ ≤ u(x) ≤ K δ`. -/
theorem exists_mul_infDist_le_and_le_mul_infDist (hd : 2 ≤ d) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (U : Set (E d)) (u : E d → ℝ) (x : E d), IsOpen U →
      ContinuousOn u U → (∀ y ∈ U, 0 ≤ u y) → IsLocalEnergyMinimizer U (fun _ ↦ 1) u →
      x ∈ posSet u U → (posSet u U)ᶜ.Nonempty →
      closedBall x (9 * infDist x (posSet u U)ᶜ) ⊆ U →
      c * infDist x (posSet u U)ᶜ ≤ u x ∧ u x ≤ K * infDist x (posSet u U)ᶜ := by
  obtain ⟨c, hc0, hlow⟩ := exists_mul_le_of_ball_subset_posSet hd
  obtain ⟨K, hK0, hup⟩ := exists_le_mul_dist_of_eq_zero (d := d) (by omega)
  refine ⟨c, K, hc0, hK0, ?_⟩
  intro U u x hU hc hnn hmin hx hne hB
  set D := posSet u U with hDdef
  have hDo : IsOpen D := isOpen_posSet hU hc
  have hcl : IsClosed Dᶜ := hDo.isClosed_compl
  set δ := infDist x Dᶜ with hδ
  have hδ0 : 0 < δ := (hcl.notMem_iff_infDist_pos hne).1 fun h ↦ h hx
  have hBδ : closedBall x δ ⊆ U :=
    (closedBall_subset_closedBall (by linarith)).trans hB
  refine ⟨hlow U u x δ hU hc hnn hmin hδ0 ball_infDist_compl_subset hBδ, ?_⟩
  obtain ⟨z, hzD, hzd⟩ := hcl.exists_infDist_eq_dist hne x
  have hzU : z ∈ U := hBδ (by rw [mem_closedBall, dist_comm, ← hzd])
  have hz0 : u z = 0 := le_antisymm (not_lt.1 fun h ↦ hzD ⟨hzU, h⟩) (hnn z hzU)
  have hBz : closedBall z (8 * dist x z) ⊆ U := fun w hw ↦ hB (by
    rw [mem_closedBall] at hw ⊢
    rw [← hzd] at hw
    linarith [dist_triangle w z x, dist_comm z x, hzd])
  have := hup U u x z hU hc hnn hmin hz0 hBz
  rwa [← hzd] at this

end EllipticBernoulli
