/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Harmonic.BoundaryHarnackChain

/-!
# Propagation of positivity to the boundary (De Silva–Savin, Step 1)

Let `D` satisfy the NTA conditions in `ball P r` (`IsNTAPatch D P r M N`, `P ∉ D`), and write
`H = (6 ^ d) ^ N (48 M)` for the Harnack constant of a chain, `θ = 2⁻ᵈ M⁻¹` for the density
fraction, and `δ = 1 / (4 k)` with `k ∈ ℕ` such that `2 M + 1 ≤ k`, `N (48 M) + 2 ≤ k` and
`(1 - θ) ^ k ≤ (2 H)⁻¹` (`exists_boundaryHarnack_k`).

* `boundaryHarnack_step`: if `w` is continuous on `ball P r`, viscosity superharmonic on
  `D ∩ ball P r`, `w ≥ 0` off `D`, `w ≥ 2 H` at the points of `D ∩ ball P r` at distance `> δ r`
  from `Dᶜ`, and `w ≥ -1` on `D ∩ ball P r`, then `w ≥ 1` at the points of `D ∩ ball P (r / 2)`
  at distance `> δ r / 2` from `Dᶜ`, and `w ≥ -(2 H)⁻¹` on `D ∩ ball P (r / 2)`.
  So the hypotheses hold again for `2 H w` on `ball P (r / 2)`.
* `boundaryHarnack_pos`: iterating, `w > 0` at every `x ∈ D ∩ ball P r` with
  `2 δ |x - P| < dist(x, Dᶜ)`.

## References

* D. De Silva, O. Savin, *A short proof of Boundary Harnack Inequality*, J. Differential Equations
  269 (2020), arXiv:1909.00062, Section 2 (Step 1) and Section 3.2.
-/

open InnerProductSpace MeasureTheory Metric Module Set Filter Topology
open scoped ContDiff Laplacian

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- A ball of radius `ρ` about `y` inside `D` gives `ρ ≤ dist(y, Dᶜ)`. -/
theorem le_infDist_compl_of_ball_subset {D : Set (E d)} (hne : Dᶜ.Nonempty) {y : E d} {ρ : ℝ}
    (h : ball y ρ ⊆ D) : ρ ≤ infDist y Dᶜ :=
  (le_infDist hne).2 fun q hq ↦ by
    by_contra hlt
    exact hq (h (mem_ball'.2 (not_le.1 hlt)))

/-- Choice of the integer `k` (so `δ = 1 / (4 k)`) in `boundaryHarnack_step`. -/
theorem exists_boundaryHarnack_k (d : ℕ) {M : ℝ} (hM : 1 ≤ M) (N : ℝ → ℕ) :
    ∃ k : ℕ, 2 * M + 1 ≤ k ∧ (N (48 * M) : ℝ) + 2 ≤ k ∧
      (1 - (2 ^ d)⁻¹ * M⁻¹) ^ k ≤ (2 * ((6 : ℝ) ^ d) ^ N (48 * M))⁻¹ := by
  have hθ0 : 0 < (2 ^ d : ℝ)⁻¹ * M⁻¹ := by positivity
  have hθ1 : (2 ^ d : ℝ)⁻¹ * M⁻¹ ≤ 1 := by
    have h1 : (2 ^ d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have h2 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
    nlinarith [inv_nonneg.2 (show (0 : ℝ) ≤ 2 ^ d by positivity),
      inv_nonneg.2 (by linarith : (0 : ℝ) ≤ M)]
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < (2 * ((6 : ℝ) ^ d) ^ N (48 * M))⁻¹ by positivity)
    (show 1 - (2 ^ d : ℝ)⁻¹ * M⁻¹ < 1 by linarith)
  refine ⟨max n₀ (max ⌈2 * M + 1⌉₊ (N (48 * M) + 2)), ?_, ?_, ?_⟩
  · exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _))
  · exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
  · exact (pow_le_pow_of_le_one (by linarith) (by linarith) (le_max_left _ _)).trans hn₀.le

variable {D : Set (E d)} {P : E d} {r M : ℝ} {N : ℝ → ℕ}

/-- **De Silva–Savin, Step 1, in an NTA patch.** See the module docstring. -/
theorem boundaryHarnack_step (hd : 1 ≤ d) (h : IsNTAPatch D P r M N) (hM : 1 ≤ M) (hP : P ∉ D)
    {k : ℕ} (hk1 : 2 * M + 1 ≤ k) (hk2 : (N (48 * M) : ℝ) + 2 ≤ k)
    (hka : (1 - (2 ^ d)⁻¹ * M⁻¹) ^ k ≤ (2 * ((6 : ℝ) ^ d) ^ N (48 * M))⁻¹)
    {w : E d → ℝ} (hwc : ContinuousOn w (ball P r)) (hw : IsViscSuperharmonicOn w (D ∩ ball P r))
    (hw0 : ∀ x ∈ ball P r \ D, 0 ≤ w x)
    (hwA : ∀ x ∈ D ∩ ball P r, r / (4 * k) < infDist x Dᶜ → 2 * ((6 : ℝ) ^ d) ^ N (48 * M) ≤ w x)
    (hw1 : ∀ x ∈ D ∩ ball P r, -1 ≤ w x) :
    (∀ x ∈ D ∩ ball P (r / 2), r / 2 / (4 * k) < infDist x Dᶜ → 1 ≤ w x) ∧
      ∀ x ∈ D ∩ ball P (r / 2), -(2 * ((6 : ℝ) ^ d) ^ N (48 * M))⁻¹ ≤ w x := by
  set H : ℝ := ((6 : ℝ) ^ d) ^ N (48 * M) with hH
  set n : ℕ := N (48 * M)
  have hH1 : 1 ≤ H := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hM0 : 0 < M := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hne : Dᶜ.Nonempty := ⟨P, hP⟩
  have hD := h.isOpen
  have hVo : IsOpen (D ∩ ball P r) := hD.inter isOpen_ball
  set θ : ℝ := (2 ^ d)⁻¹ * M⁻¹ with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    have h1 : (2 ^ d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have h2 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
    nlinarith [inv_nonneg.2 (show (0 : ℝ) ≤ 2 ^ d by positivity), inv_nonneg.2 hM0.le]
  constructor
  · ------------------------------------------------------------------ (201)
    intro x hx hdx
    have hr : 0 < r := by
      have := pos_of_mem_ball hx.2; linarith
    rcases le_or_gt (infDist x Dᶜ) (r / (4 * k)) with hsmall | hbig
    swap
    · exact le_trans (by linarith) (hwA x ⟨hx.1, ball_subset_ball (by linarith) hx.2⟩ hbig)
    set ρ := r / (4 * k) with hρ
    have hρ0 : 0 < ρ := by positivity
    have hρr : r = 4 * k * ρ := by rw [hρ]; field_simp
    have hkM : 2 * M * ρ + ρ ≤ 2 * k * ρ := by nlinarith
    have hxP : dist x P < r / 2 := hx.2
    obtain ⟨z, hzF, hxz⟩ := exists_mem_frontier_dist_eq_infDist hD hne hx.1
    have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hk3 : (n + 2) / 2 + 2 * M + 2 ≤ 2 * (k : ℝ) := by linarith
    have hbound : ((n + 2) / 2 + 2 * M + 2) * ρ ≤ r / 2 := by
      have := mul_le_mul_of_nonneg_right hk3 hρ0.le
      linarith
    have hMρ : ρ ≤ M * ρ := by nlinarith
    have hnρ : 0 ≤ n * ρ := mul_nonneg hnn hρ0.le
    have hzP2 : dist z P < ρ + r / 2 := by
      have := dist_triangle z x P; rw [dist_comm z x] at this; linarith
    have hzP : dist z P < r := by linarith
    set s := 2 * M * ρ
    have hs0 : 0 < s := by positivity
    have hsr : s < r := by linarith
    obtain ⟨y, hyz, hyD⟩ := h.corkscrew z ⟨hzF, hzP⟩ s hs0 hsr
    have hsM : s / M = 2 * ρ := by simp only [s]; field_simp
    rw [hsM] at hyD
    have hyd : 2 * ρ ≤ infDist y Dᶜ := le_infDist_compl_of_ball_subset hne hyD
    have hyz' : dist y z < s := hyz
    have hyP : dist y P < (2 * M + 1) * ρ + r / 2 := by
      have := dist_triangle y z P; linarith
    have hyPr : dist y P < r := by linarith
    -- `w ≥ 2 H` near `y`
    have hwy : ∀ q ∈ ball y ρ, 2 * H ≤ w q := by
      intro q hq
      rw [mem_ball] at hq
      have hqD : q ∈ D := hyD (mem_ball.2 (by linarith))
      have hqP : dist q P < r := by
        have := dist_triangle q y P; linarith
      refine hwA q ⟨hqD, hqP⟩ ?_
      have : 2 * ρ - dist q y ≤ infDist q Dᶜ := le_infDist_compl_of_ball_subset hne
        (fun p hp ↦ hyD (mem_ball.2 (by
          have := dist_triangle p q y; rw [mem_ball] at hp; linarith)))
      linarith
    -- the chain from `y` to `x`
    set ε := ρ / 2 with hεdef
    have hε0 : 0 < ε := by positivity
    have hdx' : ε < infDist x Dᶜ := by
      have : r / 2 / (4 * k) = ε := by rw [hεdef, hρ]; ring
      linarith
    have hxy : dist y x < 48 * M * ε := by
      have := dist_triangle y z x
      rw [dist_comm z x, hxz] at this
      have : 48 * M * ε = 24 * M * ρ := by rw [hεdef]; ring
      linarith
    have hxBr : x ∈ D ∩ ball P r := ⟨hx.1, ball_subset_ball (by linarith) hx.2⟩
    have hV : D ∩ ball y ((n + 2) * ε) ⊆ D ∩ ball P r := fun q hq ↦ ⟨hq.1, by
      have hq2 := mem_ball.1 hq.2
      rw [mem_ball]
      have := dist_triangle q y P
      have : (n + 2) * ε = (n + 2) / 2 * ρ := by rw [hεdef]; ring
      linarith⟩
    have hf : IsViscSuperharmonicOn (fun q ↦ w q + 1) (D ∩ ball P r) := hw.add_const hVo 1
    have hfc : ContinuousOn (fun q ↦ w q + 1) (D ∩ ball P r) :=
      (hwc.mono inter_subset_right).add continuousOn_const
    have hf0 : ∀ q ∈ D ∩ ball P r, 0 ≤ w q + 1 := fun q hq ↦ by linarith [hw1 q hq]
    have hε8 : ε / (8 * M) ≤ ρ := by
      rw [div_le_iff₀ (by positivity), hεdef]
      linarith
    have hstart : ∀ q ∈ ball y (ε / (8 * M)), 2 * H + 1 ≤ w q + 1 := fun q hq ↦ by
      linarith [hwy q (ball_subset_ball hε8 hq)]
    have hch := h.superharmonic_chain hd hM hε0 ⟨hyD (mem_ball_self (by positivity)), hyPr⟩ hxBr
      (by linarith) hdx' hxy hV hf hfc hf0 hstart x (mem_ball_self (by positivity))
    -- `2 H + 1 ≤ H (w x + 1)`
    have hH0 : 0 < H := by linarith
    by_contra hcon
    have : H * (w x + 1) < H * 2 := mul_lt_mul_of_pos_left (by linarith) hH0
    linarith
  · ------------------------------------------------------------------ (202)
    intro x hx
    have hr : 0 < r := by
      have := pos_of_mem_ball hx.2; linarith
    set ρ := r / (4 * k) with hρ
    have hρ0 : 0 < ρ := by positivity
    have hρr : r = 4 * k * ρ := by rw [hρ]; field_simp
    have hkρ : ρ ≤ k * ρ := by nlinarith
    set φ : E d → ℝ := fun q ↦ max ((-w) q) 0 with hφ
    have hφsub : IsViscSubharmonicOn φ (ball P r) :=
      IsViscSubharmonicOn.max_zero isOpen_ball hw.neg fun q hq ↦ by
        simp only [Pi.neg_apply, neg_nonpos]; exact hw0 q hq
    have hφc : ContinuousOn φ (ball P r) :=
      ContinuousOn.sup (ContinuousOn.neg hwc) continuousOn_const
    have hφD : ∀ q ∈ ball P r, q ∉ D → φ q = 0 := fun q hq hqD ↦
      max_eq_right (by simp only [Pi.neg_apply, neg_nonpos]; exact hw0 q ⟨hq, hqD⟩)
    have hH0 : 0 < H := by linarith
    have hφA : ∀ q ∈ D ∩ ball P r, ρ < infDist q Dᶜ → φ q = 0 := fun q hq hqd ↦
      max_eq_right (by simp only [Pi.neg_apply, neg_nonpos]; linarith [hwA q hq hqd])
    have hclaim : ∀ j : ℕ, j ≤ k → ∀ q ∈ ball P (r - 2 * j * ρ), φ q ≤ (1 - θ) ^ j := by
      intro j
      induction j with
      | zero =>
        intro _ q hq
        simp only [CharP.cast_eq_zero, mul_zero, zero_mul, sub_zero, pow_zero] at hq ⊢
        by_cases hqD : q ∈ D
        · exact max_le (by simp only [Pi.neg_apply]; linarith [hw1 q ⟨hqD, hq⟩]) zero_le_one
        · rw [hφD q hq hqD]; exact zero_le_one
      | succ j ih =>
        intro hj q hq
        have hpow : 0 ≤ (1 - θ) ^ (j + 1) := pow_nonneg (by linarith) _
        have hqP := mem_ball.1 hq
        push_cast at hqP
        have hjρ : 0 ≤ (j : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg _) hρ0.le
        have hqr : q ∈ ball P r := mem_ball.2 (by linarith)
        by_cases hqD : q ∉ D
        · rw [hφD q hqr hqD]; exact hpow
        push Not at hqD
        rcases lt_or_ge ρ (infDist q Dᶜ) with hbig | hsmall
        · rw [hφA q ⟨hqD, hqr⟩ hbig]; exact hpow
        obtain ⟨z, hzF, hqz⟩ := exists_mem_frontier_dist_eq_infDist hD hne hqD
        have hzP : dist z P < r := by
          have := dist_triangle z q P; rw [dist_comm z q] at this; linarith
        have hB : closedBall q (2 * ρ) ⊆ ball P r := fun p hp ↦ by
          rw [mem_closedBall] at hp; rw [mem_ball]
          have := dist_triangle p q P; linarith
        have hle : ∀ p ∈ ball q (2 * ρ), φ p ≤ (1 - θ) ^ j := fun p hp ↦ by
          refine ih (by omega) p (mem_ball.2 ?_)
          rw [mem_ball] at hp
          have := dist_triangle p q P; linarith
        have hAB : ball z ρ \ D ⊆ ball q (2 * ρ) := fun p hp ↦ by
          have := mem_ball.1 hp.1; rw [mem_ball]
          have := dist_triangle p z q; rw [dist_comm z q] at this; linarith
        have hA0 : ∀ p ∈ ball z ρ \ D, φ p ≤ 0 := fun p hp ↦
          (hφD p (hB (ball_subset_closedBall (hAB hp))) hp.2).le
        have hden := h.density_real hM0 ⟨hzF, hzP⟩ hρ0 (by linarith)
        have hθA : θ * volume.real (ball q (2 * ρ)) ≤ volume.real (ball z ρ \ D) := by
          refine le_trans (le_of_eq ?_) hden
          rw [volume_real_ball hd q (by positivity), volume_real_ball hd z hρ0.le, hθ, mul_pow]
          field_simp
        have := hφsub.le_of_le_of_nonpos_on hd hφc (by positivity) hB
          (pow_nonneg (by linarith) _) hle (measurableSet_ball.diff hD.measurableSet) hAB hA0 hθA
        rw [pow_succ]; linarith
    have hk2ρ : r - 2 * (k : ℕ) * ρ = r / 2 := by rw [hρr]; ring
    have hφx := hclaim k le_rfl x (by rw [hk2ρ]; exact hx.2)
    have : -w x ≤ φ x := le_max_left _ _
    linarith

/-- **Positivity up to the boundary** (De Silva–Savin, Step 1 iterated). Under the hypotheses of
`boundaryHarnack_step`, `w > 0` at every `x ∈ D ∩ ball P r` with
`2 |x - P| / (4 k) < dist(x, Dᶜ)`. -/
theorem boundaryHarnack_pos (hd : 1 ≤ d) (h : IsNTAPatch D P r M N) (hM : 1 ≤ M) (hP : P ∉ D)
    {k : ℕ} (hk1 : 2 * M + 1 ≤ k) (hk2 : (N (48 * M) : ℝ) + 2 ≤ k)
    (hka : (1 - (2 ^ d)⁻¹ * M⁻¹) ^ k ≤ (2 * ((6 : ℝ) ^ d) ^ N (48 * M))⁻¹)
    {w : E d → ℝ} (hwc : ContinuousOn w (ball P r)) (hw : IsViscSuperharmonicOn w (D ∩ ball P r))
    (hw0 : ∀ x ∈ ball P r \ D, 0 ≤ w x)
    (hwA : ∀ x ∈ D ∩ ball P r, r / (4 * k) < infDist x Dᶜ → 2 * ((6 : ℝ) ^ d) ^ N (48 * M) ≤ w x)
    (hw1 : ∀ x ∈ D ∩ ball P r, -1 ≤ w x) :
    ∀ x ∈ D ∩ ball P r, 2 * dist x P / (4 * k) < infDist x Dᶜ → 0 < w x := by
  set H : ℝ := ((6 : ℝ) ^ d) ^ N (48 * M) with hH
  have hH1 : 1 ≤ H := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hH0 : 0 < 2 * H := by linarith
  intro x hx hdx
  have hr : 0 < r := pos_of_mem_ball hx.2
  -- the hypotheses at scale `ρ`, for `v`
  let Hyp : (E d → ℝ) → ℝ → Prop := fun v ρ ↦ IsNTAPatch D P ρ M N ∧
    ContinuousOn v (ball P ρ) ∧ IsViscSuperharmonicOn v (D ∩ ball P ρ) ∧
    (∀ x ∈ ball P ρ \ D, 0 ≤ v x) ∧
    (∀ x ∈ D ∩ ball P ρ, ρ / (4 * k) < infDist x Dᶜ → 2 * H ≤ v x) ∧
    (∀ x ∈ D ∩ ball P ρ, -1 ≤ v x)
  have hstep : ∀ v ρ, 0 < ρ → Hyp v ρ → Hyp (fun x ↦ 2 * H * v x) (ρ / 2) := by
    intro v ρ hρ ⟨hv1, hv2, hv3, hv4, hv5, hv6⟩
    obtain ⟨h201, h202⟩ := boundaryHarnack_step hd hv1 hM hP hk1 hk2 hka hv2 hv3 hv4 hv5 hv6
    have hsub : ball P (ρ / 2) ⊆ ball P ρ := ball_subset_ball (by linarith)
    refine ⟨hv1.mono (by simp; linarith), (continuousOn_const.mul hv2).mono hsub,
      (hv3.const_mul hH0).mono (hv1.isOpen.inter isOpen_ball)
        (inter_subset_inter_right _ hsub), fun x hx ↦ ?_, fun x hx hxd ↦ ?_, fun x hx ↦ ?_⟩
    · exact mul_nonneg hH0.le (hv4 x ⟨hsub hx.1, hx.2⟩)
    · have := h201 x hx hxd
      nlinarith
    · have := h202 x hx
      have : 2 * H * -(2 * H)⁻¹ = -1 := by field_simp
      nlinarith
  have hall : ∀ j : ℕ, Hyp (fun x ↦ (2 * H) ^ j * w x) (r / 2 ^ j) := by
    intro j
    induction j with
    | zero => simpa using ⟨h, hwc, hw, hw0, hwA, hw1⟩
    | succ j ih =>
      have := hstep _ _ (by positivity) ih
      have e1 : (fun x ↦ (2 * H) ^ (j + 1) * w x) = fun x ↦ 2 * H * ((2 * H) ^ j * w x) := by
        funext x; ring
      have e2 : r / 2 ^ (j + 1) = r / 2 ^ j / 2 := by ring
      rw [e1, e2]; exact this
  -- choose the scale of `x`: `dist x P < r / 2 ^ j ≤ 2 dist x P`
  have hxP : 0 < dist x P := dist_pos.2 fun hxP ↦ hP (hxP ▸ hx.1)
  have hxr : dist x P < r := mem_ball.1 hx.2
  have hscale : ∃ j : ℕ, dist x P < r / 2 ^ j ∧ r / 2 ^ j ≤ 2 * dist x P := by
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := r / dist x P) (y := (2 : ℝ))
      (by rw [le_div_iff₀ hxP, one_mul]; exact hxr.le) (by norm_num)
    rw [le_div_iff₀ hxP] at hj1
    rw [div_lt_iff₀ hxP, pow_succ] at hj2
    rcases hj1.lt_or_eq with hlt | heq
    · refine ⟨j, ?_, ?_⟩
      · rw [lt_div_iff₀ (by positivity)]; linarith
      · rw [div_le_iff₀ (by positivity)]; linarith
    · rcases j with _ | j
      · simp at heq; linarith
      · refine ⟨j, ?_, ?_⟩ <;> rw [pow_succ] at heq
        · rw [lt_div_iff₀ (by positivity)]; nlinarith [pow_pos (two_pos (α := ℝ)) j]
        · rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨j, hj1, hj2⟩ := hscale
  have hxj : x ∈ D ∩ ball P (r / 2 ^ j) := ⟨hx.1, mem_ball.2 hj1⟩
  have hk0 : (0 : ℝ) < 4 * k := by
    have : (0 : ℝ) < k := by linarith
    linarith
  have hdj : r / 2 ^ j / (4 * k) < infDist x Dᶜ :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right hj2 hk0.le) hdx
  have := (hall j).2.2.2.2.1 x hxj hdj
  have hpos : 0 < (2 * H) ^ j := by positivity
  by_contra hcon
  push Not at hcon
  nlinarith

end EllipticBernoulli
