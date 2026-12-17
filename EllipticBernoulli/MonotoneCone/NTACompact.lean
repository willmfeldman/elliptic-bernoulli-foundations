/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.MonotoneCone.NTAChain
public import EllipticBernoulli.Defs.Variational
import EllipticBernoulli.Defs.Regularity
import EllipticBernoulli.MonotoneCone.Toolkit
import EllipticBernoulli.Singular.Lipschitz
import EllipticBernoulli.Singular.Connected.Main
import EllipticBernoulli.Singular.Compactness.Stability
import EllipticBernoulli.Singular.Compactness.Blowup
import EllipticBernoulli.Classical.BlowupExtraction
import EllipticBernoulli.Viscosity.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Harnack chains at bounded ratio for minimizers, by compactness

Let `d ≥ 2`. `exists_tubePolygon`: for every `C₀ ≥ 1` there are `M₀, N₀, Λ` depending on
`d, C₀` only such that, if `u ≥ 0` is a continuous local minimizer of
`J(v, B) = ∫_B |∇v|² + |{v > 0} ∩ B|` in `U`, `B_s(x₁), B_s(x₂) ⊆ {u > 0}`,
`|x₁ - x₂| ≤ C₀ s` and `B̄_{Λ s}(x₁) ⊆ U`, then `x₁` and `x₂` are joined by a polygon with `N₀`
sides of length `≤ N₀ s` whose `s / M₀`-neighbourhood lies in `{u > 0}`.

This is the Harnack chain condition at a bounded ratio. The proof is by compactness: rescaled
counterexamples converge to a global minimizer (Alt–Caffarelli 1981, §4), whose positive phase is
connected; a polygon in it has a compact tube on which the limit is bounded below, hence the
rescaled minimizers are positive there for large indices. In D. De Silva, *Existence and
regularity of monotone solutions to a free boundary problem*, Amer. J. Math. 131 (2009),
Lemma 5.5, the Harnack chain condition is proved for viscosity solutions with the
Alt–Caffarelli–Friedman monotonicity formula; for minimizers the compactness argument above
suffices, at the price of non-explicit constants.
-/

open Set Metric Filter Topology
open scoped NNReal

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- The positive set of a rescaling is the preimage of the positive set. -/
private theorem posSet_blowup {U : Set (E d)} {u : E d → ℝ} {x : E d} {s : ℝ} (hs : 0 < s) :
    posSet (blowup u x s) ((fun y ↦ x + s • y) ⁻¹' U) =
      (fun y ↦ x + s • y) ⁻¹' posSet u U := by
  ext y; simp [posSet, blowup, div_pos_iff_of_pos_right hs]

/-- Rescaling preserves Lipschitz bounds. -/
private theorem lipschitzOnWith_blowup {u : E d → ℝ} {x : E d} {s R : ℝ} {C : ℝ≥0} (hs : 0 < s)
    (h : LipschitzOnWith C u (ball x (s * R))) : LipschitzOnWith C (blowup u x s) (ball 0 R) := by
  have hmap : ∀ y : E d, y ∈ ball (0 : E d) R → x + s • y ∈ ball x (s * R) := fun y hy ↦ by
    rw [mem_ball, dist_zero_right] at hy
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_lt_mul_of_pos_left hy hs
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  have h' := h.dist_le_mul _ (hmap a ha) _ (hmap b hb)
  rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hs.le] at h'
  simp only [blowup, Real.dist_eq]
  rw [← sub_div, abs_div, abs_of_pos hs, div_le_iff₀ hs, ← Real.dist_eq]
  calc dist (u (x + s • a)) (u (x + s • b)) ≤ C * (s * dist a b) := h'
    _ = C * dist a b * s := by ring

/-- **Harnack chains at a bounded ratio, by compactness.** For `2 ≤ d` and `C₀ ≥ 1` there are
`M₀ ≥ 1`, `N₀ > 0` and `Λ ≥ 1` such that: if `u ≥ 0` is a continuous local minimizer (`Q ≡ 1`)
in the open set `U`, `s > 0`, `B_s(x₁) ⊆ {u > 0}`, `B_s(x₂) ⊆ {u > 0}`, `|x₁ - x₂| ≤ C₀ s` and
`B̄_{Λ s}(x₁) ⊆ U`, then there is a polygon `x₁ = p 0, …, p N₀ = x₂` with sides of length
`≤ N₀ s` whose `s / M₀`-neighbourhood lies in `{u > 0}`. -/
theorem exists_tubePolygon (hd : 2 ≤ d) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ Λ : ℝ, 1 ≤ Λ ∧
      ∀ (U : Set (E d)) (u : E d → ℝ) (x₁ x₂ : E d) (s : ℝ), IsOpen U → ContinuousOn u U →
        (∀ y ∈ U, 0 ≤ u y) → IsLocalEnergyMinimizer U (fun _ ↦ 1) u → 0 < s →
        ball x₁ s ⊆ posSet u U → ball x₂ s ⊆ posSet u U → dist x₁ x₂ ≤ C₀ * s →
        closedBall x₁ (Λ * s) ⊆ U →
        ∃ p : ℕ → E d, p 0 = x₁ ∧ p N₀ = x₂ ∧
          IsTubePolygon (posSet u U) (s / M₀) (N₀ * s) N₀ p := by
  obtain ⟨CL, hCL, hLipT⟩ :=
    IsLocalEnergyMinimizer.lipschitzOnWith_of_exists_zero (d := d) (by omega)
  obtain ⟨c, hc, hnd⟩ := exists_mul_le_of_ball_subset_posSet hd
  set K₀ : ℕ := ⌈5 * (C₀ + 3)⌉₊ + 1 with hK₀
  have hK₀C : 5 * (C₀ + 3) ≤ K₀ := by
    rw [hK₀]; push_cast; linarith [Nat.le_ceil (5 * (C₀ + 3))]
  by_contra hcon
  -- the contradiction sequence, with `M₀ = N₀ = Λ = k + K₀`
  have key : ∀ k : ℕ, ∃ U : Set (E d), ∃ u : E d → ℝ, ∃ x₁ x₂ : E d, ∃ s : ℝ, IsOpen U ∧
      ContinuousOn u U ∧ (∀ y ∈ U, 0 ≤ u y) ∧ IsLocalEnergyMinimizer U (fun _ ↦ 1) u ∧ 0 < s ∧
      ball x₁ s ⊆ posSet u U ∧ ball x₂ s ⊆ posSet u U ∧ dist x₁ x₂ ≤ C₀ * s ∧
      closedBall x₁ (((k + K₀ : ℕ) : ℝ) * s) ⊆ U ∧ ∀ p : ℕ → E d, p 0 = x₁ → p (k + K₀) = x₂ →
        ¬ IsTubePolygon (posSet u U) (s / ((k + K₀ : ℕ) : ℝ)) (((k + K₀ : ℕ) : ℝ) * s)
          (k + K₀) p := by
    intro k
    by_contra hk
    refine hcon ⟨((k + K₀ : ℕ) : ℝ), by norm_cast; omega, k + K₀, by omega,
      ((k + K₀ : ℕ) : ℝ), by norm_cast; omega,
      fun U u x₁ x₂ s hU hcu hnn hmin hs h₁ h₂ h₁₂ hB ↦ ?_⟩
    by_contra hp
    push Not at hp
    exact hk ⟨U, u, x₁, x₂, s, hU, hcu, hnn, hmin, hs, h₁, h₂, h₁₂, hB, hp⟩
  choose U u x₁ x₂ s hU hcu hnn hmin hs hb₁ hb₂ hd₁₂ hB hno using key
  set Nk : ℕ → ℝ := fun k ↦ ((k + K₀ : ℕ) : ℝ) with hNk
  have hNkK : ∀ k : ℕ, (K₀ : ℝ) ≤ Nk k := fun k ↦ by simp [hNk]
  have hNkk : ∀ k : ℕ, (k : ℝ) ≤ Nk k := fun k ↦ by simp [hNk]
  have hNk1 : ∀ k : ℕ, 1 ≤ Nk k := fun k ↦ by
    have := hNkK k; have : (0 : ℝ) ≤ C₀ := by linarith
    linarith
  have hNkC : ∀ k : ℕ, C₀ + 3 ≤ Nk k / 5 := fun k ↦ by
    have := hNkK k; rw [le_div_iff₀ (by norm_num)]; linarith
  -- Step A: a zero of `u k` within `(C₀ + 2) s k` of `x₁ k`
  have hzero : ∀ k : ℕ, ∃ z ∈ closedBall (x₁ k) ((C₀ + 2) * s k), u k z = 0 := by
    intro k
    by_contra hz
    push Not at hz
    have hsub : closedBall (x₁ k) ((C₀ + 2) * s k) ⊆ posSet (u k) (U k) := fun z hz' ↦ by
      have hzU : z ∈ U k := hB k ((closedBall_subset_closedBall (by
        have := hNkC k; nlinarith [hs k])) hz')
      exact ⟨hzU, lt_of_le_of_ne (hnn k z hzU) (hz z hz').symm⟩
    have hseg : ∀ q ∈ segment ℝ (x₁ k) (x₂ k), ball q (s k / Nk k) ⊆ posSet (u k) (U k) := by
      intro q hq w hw
      have hq' : q ∈ closedBall (x₁ k) (C₀ * s k) :=
        (convex_closedBall _ _).segment_subset (mem_closedBall_self (by nlinarith [hs k]))
          (by rw [mem_closedBall, dist_comm]; exact hd₁₂ k) hq
      have hsk : s k / Nk k ≤ s k := div_le_self (hs k).le (hNk1 k)
      refine hsub ?_
      rw [mem_closedBall] at hq' ⊢
      linarith [dist_triangle w q (x₁ k), mem_ball.1 hw, hs k]
    have hpoly := (IsTubePolygon.single (D := posSet (u k) (U k)) (r := s k / Nk k)
      (ℓ := Nk k * s k) ((hd₁₂ k).trans (by nlinarith [hNkC k, hs k])) hseg).pad
      (by nlinarith [hNk1 k, hs k]) one_pos (k + K₀)
    exact hno k _ (by simp) (by simp) hpoly
  choose z hz hz0 using hzero
  -- Step B: universal Lipschitz bound and rescaling
  have hLip : ∀ k : ℕ, LipschitzOnWith CL.toNNReal (u k) (ball (x₁ k) (s k * (Nk k / 5))) := by
    intro k
    refine (hLipT (U k) (u k) (x₁ k) (s k * (Nk k / 5)) (hU k) (hcu k) (hnn k) (hmin k)
      (by have := hNk1 k; have := hs k; positivity) ⟨z k, ?_, hz0 k⟩ ?_).1
    · exact closedBall_subset_closedBall (by nlinarith [hNkC k, hs k]) (hz k)
    · convert hB k using 2; ring
  set f : ℕ → E d → ℝ := fun k ↦ blowup (u k) (x₁ k) (s k) with hf
  set V : ℕ → Set (E d) := fun k ↦ (fun y ↦ x₁ k + s k • y) ⁻¹' U k with hV
  set q : ℕ → E d := fun k ↦ (s k)⁻¹ • (x₂ k - x₁ k) with hq
  have hqx : ∀ k : ℕ, x₁ k + s k • q k = x₂ k := fun k ↦ by
    simp [hq, smul_inv_smul₀ (hs k).ne']
  have hqC : ∀ k : ℕ, q k ∈ closedBall (0 : E d) C₀ := fun k ↦ by
    rw [mem_closedBall, dist_zero_right, hq, norm_smul, Real.norm_of_nonneg (inv_pos.2 (hs k)).le,
      ← dist_eq_norm', inv_mul_le_iff₀ (hs k), mul_comm]
    exact hd₁₂ k
  have hVo : ∀ k : ℕ, IsOpen (V k) := fun k ↦ (hU k).preimage (by fun_prop)
  have hVB : ∀ k : ℕ, closedBall (0 : E d) (Nk k) ⊆ V k := fun k y hy ↦ by
    refine hB k ?_
    rw [mem_closedBall, dist_zero_right] at hy
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hs k).le, mul_comm]
    exact mul_le_mul_of_nonneg_right hy (hs k).le
  have hfc : ∀ k : ℕ, ContinuousOn (f k) (V k) := fun k ↦ by
    have h1 : ContinuousOn (fun y ↦ u k (x₁ k + s k • y)) (V k) :=
      (hcu k).comp (f := fun y ↦ x₁ k + s k • y) (Continuous.continuousOn (by fun_prop))
        (fun y hy ↦ hy)
    exact h1.div_const _
  have hfnn : ∀ k : ℕ, ∀ y ∈ V k, 0 ≤ f k y := fun k y hy ↦ div_nonneg (hnn k _ hy) (hs k).le
  have hfmin : ∀ k : ℕ, IsLocalEnergyMinimizer (V k) (fun _ ↦ 1) (f k) := fun k ↦
    blowup_isLocalEnergyMinimizer (hU k) (hmin k) (x₁ k) (hs k)
  have hfpos : ∀ k : ℕ, posSet (f k) (V k) = (fun y ↦ x₁ k + s k • y) ⁻¹' posSet (u k) (U k) :=
    fun k ↦ posSet_blowup (hs k)
  have hfL : ∀ k : ℕ, LipschitzOnWith CL.toNNReal (f k) (ball 0 (Nk k / 5)) := fun k ↦
    lipschitzOnWith_blowup (hs k) (hLip k)
  have hball : ∀ k : ℕ, ∀ {w : E d} {ρ : ℝ}, ball (x₁ k + s k • w) (s k * ρ) ⊆ posSet (u k) (U k) →
      ball w ρ ⊆ posSet (f k) (V k) := fun k w ρ h y hy ↦ by
    rw [hfpos k]
    refine h ?_
    rw [mem_ball, dist_add_left, dist_smul₀, Real.norm_of_nonneg (hs k).le]
    exact mul_lt_mul_of_pos_left (mem_ball.1 hy) (hs k)
  have hb₁' : ∀ k : ℕ, ball (0 : E d) 1 ⊆ posSet (f k) (V k) := fun k ↦
    hball k (by simpa using hb₁ k)
  have hb₂' : ∀ k : ℕ, ball (q k) 1 ⊆ posSet (f k) (V k) := fun k ↦
    hball k (by rw [hqx, mul_one]; exact hb₂ k)
  have hf0 : ∀ k : ℕ, |f k 0| ≤ CL * (C₀ + 2) := fun k ↦ by
    have hzb : z k ∈ ball (x₁ k) (s k * (Nk k / 5)) :=
      mem_ball.2 ((mem_closedBall.1 (hz k)).trans_lt (by nlinarith [hNkC k, hs k]))
    have h := (hLip k).dist_le_mul _ (mem_ball_self (by have := hNk1 k; have := hs k; positivity))
      _ hzb
    rw [hz0 k, Real.dist_eq, sub_zero, Real.coe_toNNReal _ hCL] at h
    simp only [hf, blowup, smul_zero, add_zero]
    rw [abs_div, abs_of_pos (hs k), div_le_iff₀ (hs k)]
    calc |u k (x₁ k)| ≤ CL * dist (x₁ k) (z k) := h
      _ ≤ CL * ((C₀ + 2) * s k) := mul_le_mul_of_nonneg_left (by
          rw [dist_comm]; exact mem_closedBall.1 (hz k)) hCL
      _ = CL * (C₀ + 2) * s k := by ring
  -- Step C: subsequences
  obtain ⟨a, -, ψ, hψ, hqa⟩ := (isCompact_closedBall (0 : E d) C₀).tendsto_subseq hqC
  have hNψ : Tendsto (fun k ↦ Nk (ψ k) / 5) atTop atTop := by
    refine Tendsto.atTop_div_const (by norm_num) (tendsto_atTop_mono (fun k ↦ ?_)
      (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop))
    exact hNkk (ψ k)
  obtain ⟨φ, hφ, f₀, hf₀L, hconv⟩ := exists_blowup_subseq hNψ
    (fun k ↦ by have := hNk1 (ψ k); positivity) (fun k ↦ hfL (ψ k)) (fun k ↦ hf0 (ψ k))
  set θ : ℕ → ℕ := fun k ↦ ψ (φ k) with hθ
  have hθm : StrictMono θ := hψ.comp hφ
  have hNθ : Tendsto (fun k ↦ Nk (θ k) / 5) atTop atTop := hNψ.comp hφ.tendsto_atTop
  have hsub : ∀ (y : E d) (r : ℝ), ∀ᶠ k in atTop, closedBall y r ⊆ ball 0 (Nk (θ k) / 5) := by
    intro y r
    filter_upwards [hNθ.eventually_gt_atTop (‖y‖ + r)] with k hk w hw
    rw [mem_ball, dist_zero_right]
    rw [mem_closedBall, dist_eq_norm] at hw
    linarith [norm_le_norm_add_norm_sub' w y]
  have hsubV : ∀ (y : E d) (r : ℝ), ∀ᶠ k in atTop, closedBall y r ⊆ V (θ k) := fun y r ↦ by
    filter_upwards [hsub y r] with k hk
    refine hk.trans (ball_subset_closedBall.trans ((closedBall_subset_closedBall ?_).trans
      (hVB _)))
    have := hNk1 (θ k); linarith
  have hconvU : TendstoLocallyUniformlyOn (fun k ↦ f (θ k)) f₀ atTop univ :=
    tendstoLocallyUniformlyOn_univ.2 hconv
  have hpt : ∀ y, Tendsto (fun k ↦ f (θ k) y) atTop (𝓝 (f₀ y)) := fun y ↦
    hconvU.tendsto_at (mem_univ y)
  -- Step D: the limit is a global minimizer, positive at `0` and at `a`
  have hmin₀ : IsLocalEnergyMinimizer univ (fun _ ↦ 1) f₀ :=
    isLocalEnergyMinimizer_of_tendstoLocallyUniformlyOn isOpen_univ (fun k ↦ hVo (θ k))
      (fun k ↦ hfmin (θ k)) (fun y r _ ↦ hsubV y r)
      (fun y r _ ↦ ⟨CL.toNNReal, by
        filter_upwards [hsub y r] with k hk; exact (hfL (θ k)).mono hk⟩) hconvU
  have hf₀c : Continuous f₀ := hf₀L.continuous
  have hf₀nn : ∀ y, 0 ≤ f₀ y := fun y ↦ by
    refine ge_of_tendsto (hpt y) ?_
    filter_upwards [hsubV y 0] with k hk
    exact hfnn _ _ (hk (mem_closedBall_self le_rfl))
  have hNkC1 : ∀ k : ℕ, C₀ + 1 ≤ Nk k := fun k ↦ by have := hNkC k; linarith
  have hlow : ∀ k : ℕ, ∀ w ∈ closedBall (0 : E d) C₀, ball w 1 ⊆ posSet (f k) (V k) →
      c ≤ f k w := fun k w hw hwb ↦ by
    have hcl : closedBall w 1 ⊆ V k := fun y hy ↦ hVB k (by
      rw [mem_closedBall, dist_zero_right] at hw ⊢
      rw [mem_closedBall, dist_eq_norm] at hy
      linarith [norm_le_norm_add_norm_sub' y w, hNkC1 k])
    simpa using hnd (V k) (f k) w 1 (hVo k) (hfc k) (hfnn k) (hfmin k) one_pos hwb hcl
  have hpos0 : 0 < f₀ 0 := hc.trans_le (ge_of_tendsto (hpt 0) (Eventually.of_forall fun k ↦
    hlow _ 0 (mem_closedBall_self (by linarith)) (hb₁' _)))
  have hposa : 0 < f₀ a := by
    have ht : Tendsto (fun k ↦ f (θ k) (q (θ k))) atTop (𝓝 (f₀ a)) :=
      hconv.tendsto_comp hf₀c.continuousAt (hqa.comp hφ.tendsto_atTop)
    exact hc.trans_le (ge_of_tendsto ht (Eventually.of_forall fun k ↦
      hlow _ _ (hqC _) (hb₂' _)))
  -- Step E: a polygon in `{f₀ > 0}` with a compact tube
  have hΩo : IsOpen {y | 0 < f₀ y} := isOpen_lt continuous_const hf₀c
  have hΩc : IsPreconnected {y | 0 < f₀ y} := posSetPreconnected hd hf₀c hf₀nn hmin₀
  obtain ⟨n, P, hP0, hPn, hPΩ⟩ := exists_polygon_of_isPreconnected hΩo hΩc hpos0 hposa
  obtain ⟨r, hr, Kc, hKc, hKcΩ, hKr⟩ := exists_tube_of_polygon hΩo hPΩ
  obtain ⟨m, hm, hmK⟩ : ∃ m > 0, ∀ y ∈ Kc, m ≤ f₀ y := by
    rcases Kc.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨y₀, hy₀, hmin'⟩ := hKc.exists_isMinOn hne hf₀c.continuousOn
    exact ⟨f₀ y₀, hKcΩ hy₀, fun y hy ↦ hmin' hy⟩
  obtain ⟨ρ, hρ⟩ := hKc.isBounded.subset_closedBall 0
  set ℓ₀ : ℝ := ∑ i ∈ Finset.range n, dist (P i) (P (i + 1)) + 1 with hℓ₀
  have hside : ∀ i < n, dist (P i) (P (i + 1)) ≤ ℓ₀ := fun i hi ↦ by
    have := Finset.single_le_sum (f := fun i ↦ dist (P i) (P (i + 1)))
      (fun _ _ ↦ dist_nonneg) (Finset.mem_range.2 hi)
    linarith
  have hℓ₀1 : 1 ≤ ℓ₀ := by
    have := Finset.sum_nonneg (s := Finset.range n) fun i _ ↦ dist_nonneg (x := P i)
      (y := P (i + 1))
    linarith
  set r' : ℝ := min r (1 / 2) with hr'
  have hr'0 : 0 < r' := lt_min hr (by norm_num)
  have hNθ' : Tendsto (fun k ↦ Nk (θ k)) atTop atTop := by
    have := hNθ.atTop_mul_const (show (0 : ℝ) < 5 by norm_num)
    simpa [div_mul_cancel₀ _ (show (5 : ℝ) ≠ 0 by norm_num)] using this
  have hunif := Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformly_iff_forall_isCompact.1 hconv) Kc hKc) m hm
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := (hunif.and ((hsubV 0 ρ).and
    ((Metric.tendsto_nhds.1 (hqa.comp hφ.tendsto_atTop) (1 / 2) (by norm_num)).and
      (hNθ'.eventually_ge_atTop (max ((n : ℝ) + 1) (max (1 / r') ℓ₀)))))).exists
  set j := θ k with hj
  have hNj : 0 < Nk j := lt_of_lt_of_le one_pos (hNk1 j)
  have hnj : n + 1 ≤ j + K₀ := by
    have : ((n : ℝ) + 1) ≤ Nk j := (le_max_left _ _).trans hk4
    simp only [hNk] at this; exact_mod_cast this
  have hrj : 1 / Nk j ≤ r' :=
    (one_div_le hr'0 hNj).1 ((le_max_left _ _).trans ((le_max_right _ _).trans hk4))
  have hℓj : ℓ₀ ≤ Nk j := (le_max_right _ _).trans ((le_max_right _ _).trans hk4)
  -- Step F: the polygon for `f j`, then for `u j`
  have hKpos : Kc ⊆ posSet (f j) (V j) := fun y hy ↦ by
    refine ⟨hk2 (hρ hy), ?_⟩
    have h1 := hk1 y hy
    have h2 := hmK y hy
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.1 h1).2]
  have hPt : IsTubePolygon (posSet (f j) (V j)) r' ℓ₀ n P := fun i hi ↦
    ⟨hside i hi, fun w hw ↦ (ball_subset_ball (min_le_left _ _)).trans
      (ball_subset_closedBall.trans ((hKr i hi w hw).trans hKpos))⟩
  have hqa' : dist (q j) a < 1 / 2 := hk3
  have hlast : IsTubePolygon (posSet (f j) (V j)) r' ℓ₀ 1
      (fun i ↦ if i = 0 then a else q j) := by
    refine IsTubePolygon.single (by rw [dist_comm]; linarith) fun w hw y hy ↦ hb₂' j ?_
    have hw' : w ∈ closedBall (q j) (dist a (q j)) :=
      (convex_closedBall (q j) _).segment_subset (mem_closedBall.2 le_rfl)
        (mem_closedBall_self dist_nonneg) hw
    rw [mem_ball]
    have h1 := mem_closedBall.1 hw'
    have h2 : dist y w < 1 / 2 := (mem_ball.1 hy).trans_le (min_le_right _ _)
    rw [dist_comm a] at h1
    linarith [dist_triangle y w (q j)]
  set last : ℕ → E d := fun i ↦ if i = 0 then a else q j with hlastdef
  have hl0 : last 0 = P n := by simp [hlastdef, hPn]
  have hpad := ((hPt.cat hlast hl0).pad (by linarith) (Nat.succ_pos n) (j + K₀)).mono le_rfl
    hrj hℓj
  rw [hfpos j] at hpad
  have hres := hpad.rescale (hs j)
  rw [mul_one_div, mul_comm (s j)] at hres
  refine hno j _ ?_ ?_ hres
  · simp [catSeq_of_le (Nat.zero_le n), hP0]
  · simp only [min_eq_right hnj]
    rw [catSeq_add hl0 1]
    simpa [hlastdef] using hqx j

end EllipticBernoulli
