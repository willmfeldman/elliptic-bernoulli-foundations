/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Regularity
public import EllipticBernoulli.Defs.TwoPhase
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The zero phase under rescaling and under uniform limits

* `volume_blowup_zero_inter_ball`: `rᵈ |{u_{x₀,r} = 0} ∩ B₁| = |{u = 0} ∩ B_r(x₀)|` for the
  rescaling `u_{x₀,r}(y) = u(x₀ + r y)/r`.
* `le_volume_zero_inter_closedBall_of_tendstoUniformlyOn`: if `f_k → f₀ ≥ 0` uniformly on `B̄₁`
  and `|{f_k = 0} ∩ B₁| ≥ ε` for all `k`, then `|{f₀ = 0} ∩ B̄₁| ≥ ε`. (For `δ > 0`, eventually
  `{f_k = 0} ∩ B₁ ⊆ {f₀ ≤ δ} ∩ B̄₁`; let `δ ↓ 0` and use continuity of the measure from above.)
-/

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal Pointwise

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- **Rescaling the zero phase.** For `r > 0`,
`rᵈ |{u_{x₀,r} = 0} ∩ B₁(0)| = |{u = 0} ∩ B_r(x₀)|`. -/
theorem volume_blowup_zero_inter_ball (u : E d → ℝ) (x₀ : E d) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ d) * volume ({y | blowup u x₀ r y = 0} ∩ ball (0 : E d) 1) =
      volume ({y | u y = 0} ∩ ball x₀ r) := by
  have hset : (fun z : E d ↦ x₀ + z) ⁻¹' ({y | u y = 0} ∩ ball x₀ r) =
      r • ({y | blowup u x₀ r y = 0} ∩ ball (0 : E d) 1) := by
    ext z
    rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_ball, dist_self_add_left,
      dist_zero_right, blowup, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, div_eq_zero_iff,
      hr.ne', or_false, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    rw [inv_mul_lt_iff₀ hr, mul_one]
  rw [← measure_preimage_add volume x₀ ({y | u y = 0} ∩ ball x₀ r), hset,
    Measure.addHaar_smul_of_nonneg _ hr.le,
    finrank_euclideanSpace_fin]

/-- **Upper semicontinuity of the zero phase.** If `f_k → f₀` uniformly on `B̄₁(0)`, `f₀ ≥ 0`
is continuous and `|{f_k = 0} ∩ B₁(0)| ≥ ε` for every `k`, then `|{f₀ = 0} ∩ B̄₁(0)| ≥ ε`. -/
theorem le_volume_zero_inter_closedBall_of_tendstoUniformlyOn {f : ℕ → E d → ℝ}
    {f₀ : E d → ℝ} (hf₀ : Continuous f₀) (hnn : ∀ x, 0 ≤ f₀ x)
    (hconv : TendstoUniformlyOn f f₀ atTop (closedBall (0 : E d) 1)) {ε : ℝ≥0∞}
    (hε : ∀ k, ε ≤ volume ({y | f k y = 0} ∩ ball (0 : E d) 1)) :
    ε ≤ volume ({y | f₀ y = 0} ∩ closedBall (0 : E d) 1) := by
  set T : ℕ → Set (E d) := fun n ↦ {y | f₀ y ≤ 1 / ((n : ℝ) + 1)} ∩ closedBall 0 1 with hT
  have hTle : ∀ n, ε ≤ volume (T n) := by
    intro n
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.1 hconv _ hδ).exists
    refine (hε k).trans (measure_mono fun y hy ↦ ⟨?_, ball_subset_closedBall hy.2⟩)
    have h := hk y (ball_subset_closedBall hy.2)
    have hy0 : f k y = 0 := hy.1
    rw [hy0, Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans h.le
  have hanti : Antitone T := by
    intro m n hmn y hy
    refine ⟨(show f₀ y ≤ _ from hy.1).trans ?_, hy.2⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hmeas : ∀ n, NullMeasurableSet (T n) volume := fun n ↦
    ((isClosed_le hf₀ continuous_const).inter isClosed_closedBall).measurableSet.nullMeasurableSet
  have hlim := tendsto_measure_iInter_atTop hmeas hanti
    ⟨0, ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne⟩
  have hinter : (⋂ n, T n) = {y | f₀ y = 0} ∩ closedBall 0 1 := by
    ext y
    simp only [hT, mem_iInter, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨le_antisymm (le_of_forall_pos_lt_add fun δ hδ ↦ ?_) (hnn y), (h 0).2⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      linarith [(h n).1]
    · rintro ⟨h0, hb⟩ n
      exact ⟨by rw [h0]; positivity, hb⟩
  rw [← hinter]
  exact ge_of_tendsto hlim (Eventually.of_forall hTle)

end EllipticBernoulli
