/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.MonotoneCone.ComparisonHarmonic
import EllipticBernoulli.Singular.Replacement
import EllipticBernoulli.Variational.EnergyMinimizer
import EllipticBernoulli.Regularity.Representative
import EllipticBernoulli.Regularity.InteriorOscillation
import EllipticBernoulli.Harmonic.GradientEstimate

/-!
# The comparison function: a continuous representative, harmonic between the obstacles

Let `B` be a bounded open set with `closure B ⊆ U`, and let `ψ₁ ≤ g ≤ ψ₂` on `U`, with
`0 ≤ ψ₁`. Let `O ⊆ B` be open, such that `ψ₁` is weakly subharmonic and `ψ₂` weakly superharmonic
in every ball `D ⊂⊂ O`, and `ψ₁ = ψ₂` on `B \ O`. Then (`exists_comparison`) there is a minimizer
`w` of `∫_B |∇φ|²` among `φ ∈ H¹_loc(U)` with `φ = g` off `B` and `ψ₁ ≤ φ ≤ ψ₂`, which is
continuous on `B` and harmonic in `O`.

In the application to De Silva–Jerison, Theorem 1.3, Step 2a, `O = B ∩ {u > 0}`, the upper
obstacle is the minimizer `u` (superharmonic, indeed harmonic, in `{u > 0}`) and the lower one is
its translate `v` (subharmonic): `w` replaces the solution of the Dirichlet problem in `B ∩ {u > 0}`
used there (`ComparisonObstacle.lean` for the obstacles).

* `IsObstacleMinimizer.exists_continuous_harmonic`: the representative
  `w' = lim ⨍_{B̄_s(x)} w` on `B` (`ballLimit`): the essential oscillation of `w` vanishes in `O`
  (a.e. harmonic on small balls, `IsObstacleMinimizer.exists_harmonic_ae_eq_ball`) and on `B \ O`
  (squeezed between the continuous obstacles, which agree there).
* `exists_comparison`: existence (`exists_isObstacleMinimizer_of_isBounded`) plus the above.
* `norm_gradient_le_of_le_obstacle`: the interior gradient bound `|∇w(x)| ≤ C K` when
  `0 ≤ w ≤ ψ₂ ≤ K r` on `B̄_r(x) ⊆ O` (De Silva–Jerison, Step 2b).

## References

* D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
  (2011), 538–555; arXiv:1009.4694.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped ENNReal Gradient

namespace EllipticBernoulli

variable {d : ℕ}

public section

/-- **The continuous representative.** Under the hypotheses of `exists_comparison`, every
minimizer `w` has an a.e.-equal representative which is still a minimizer (same gradient), is
continuous on `B`, and is harmonic in `O`. -/
theorem IsObstacleMinimizer.exists_continuous_harmonic (hd : 1 ≤ d) {U B O : Set (E d)}
    (hU : IsOpen U) (hBo : IsOpen B) (hBb : Bornology.IsBounded B) (hBU : closure B ⊆ U)
    (hO : IsOpen O) (hOB : O ⊆ B) {g ψ₁ ψ₂ w : E d → ℝ} {Gw G₁ G₂ : E d → E d}
    (hw : IsObstacleMinimizer U B (fun _ ↦ 0) g (fun y ↦ Icc (ψ₁ y) (ψ₂ y)) w Gw)
    (hψ₁ : MemH1Loc U ψ₁ G₁) (hψ₂ : MemH1Loc U ψ₂ G₂) (hψ₁0 : ∀ y ∈ U, 0 ≤ ψ₁ y)
    (hc₁ : ContinuousOn ψ₁ B) (hc₂ : ContinuousOn ψ₂ B)
    (hsub : ∀ z r, 0 < r → closedBall z r ⊆ O → IsWeakSubharmonicIn U (ball z r) ψ₁ G₁)
    (hsup : ∀ z r, 0 < r → closedBall z r ⊆ O → IsWeakSuperharmonicIn U (ball z r) ψ₂ G₂)
    (heq : ∀ x ∈ B \ O, ψ₁ x = ψ₂ x) :
    ∃ w' : E d → ℝ, (∀ᵐ y ∂volume.restrict U, w' y = w y) ∧
      IsObstacleMinimizer U B (fun _ ↦ 0) g (fun y ↦ Icc (ψ₁ y) (ψ₂ y)) w' Gw ∧
      ContinuousOn w' B ∧ HarmonicOnNhd w' O := by
  classical
  have hBU' : B ⊆ U := subset_closure.trans hBU
  have hK := hw.2.2.1
  -- local harmonic representatives in `O`
  have hloc : ∀ x ∈ O, ∃ r > 0, ∃ h : E d → ℝ, ball x r ⊆ O ∧ HarmonicOnNhd h (ball x r) ∧
      ∀ᵐ y ∂(volume.restrict (ball x r)), w y = h y := by
    intro x hx
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO x hx
    have hcl : closedBall x (ε / 2) ⊆ O := (closedBall_subset_ball (by linarith)).trans hεO
    obtain ⟨h, hh, hae⟩ := hw.exists_harmonic_ae_eq_ball hd hU hBo.measurableSet hBb hBU hψ₁ hψ₂
      hψ₁0 (by positivity) (hcl.trans hOB) (hsub x _ (by positivity) hcl)
      (hsup x _ (by positivity) hcl)
    exact ⟨ε / 2, by positivity, h, ball_subset_closedBall.trans hcl, hh, hae⟩
  -- vanishing essential oscillation on `B`
  have hosc : ∀ x ∈ B, EssOscVanishes w x := by
    intro x hx ε hε
    by_cases hxO : x ∈ O
    · obtain ⟨r, hr, h, -, hh, hae⟩ := hloc x hxO
      have hca : ContinuousAt h x :=
        hh.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))
      obtain ⟨δ, hδ, hδh⟩ := Metric.continuousAt_iff.1 hca (ε / 2) (by positivity)
      refine ⟨min δ r, lt_min hδ hr, h x - ε / 2, h x + ε / 2, by linarith, ?_⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (min_le_right _ _))
        hae, ae_restrict_mem measurableSet_ball] with y hy hyb
      have := hδh (lt_of_lt_of_le hyb (min_le_left _ _))
      rw [Real.dist_eq, abs_lt] at this
      rw [hy]; constructor <;> linarith
    · have hxB := heq x ⟨hx, hxO⟩
      obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.1
        (hc₁.continuousAt (hBo.mem_nhds hx)) (ε / 2) (by positivity)
      obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.1
        (hc₂.continuousAt (hBo.mem_nhds hx)) (ε / 2) (by positivity)
      obtain ⟨δ₃, hδ₃, h₃⟩ := Metric.isOpen_iff.1 hBo x hx
      refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), ψ₁ x - ε / 2, ψ₁ x + ε / 2,
        by linarith, ?_⟩
      rw [ae_restrict_iff' measurableSet_ball]
      refine ae_of_all _ fun y hy ↦ ?_
      rw [mem_ball] at hy
      have a1 := h₁ (lt_of_lt_of_le hy (min_le_left _ _))
      have a2 := h₂ (lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_left _ _)))
      have hyB : y ∈ B := h₃ (lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_right _ _)))
      have hyK := hK y (hBU' hyB)
      rw [Real.dist_eq, abs_lt] at a1 a2
      exact ⟨by linarith [hyK.1], by linarith [hyK.2]⟩
  have hint : IntegrableOn w B := by
    have hKc := hBb.isCompact_closure
    have : IsFiniteMeasure (volume.restrict (closure B)) :=
      isFiniteMeasure_restrict.2 hKc.measure_lt_top.ne
    have h : IntegrableOn w (closure B) := (hw.1.2 _ hBU hKc).1.integrable (by norm_num)
    exact h.mono_set subset_closure
  set w' : E d → ℝ := fun x ↦ if x ∈ B then ballLimit w x else w x with hw'def
  have hcont : ContinuousOn w' B :=
    (continuousOn_ballLimit hBo hint hosc).congr fun y hy ↦ by simp [hw'def, hy]
  have hae : ∀ᵐ y ∂volume.restrict U, w' y = w y := by
    have h1 := (ae_restrict_iff' hBo.measurableSet).1 (ballLimit_ae_eq hBo hint)
    rw [ae_restrict_iff' hU.measurableSet]
    filter_upwards [h1] with y hy _
    by_cases hyB : y ∈ B
    · simp only [hw'def, hyB, ↓reduceIte]; exact hy hyB
    · simp only [hw'def, hyB, ↓reduceIte]
  have hK' : ∀ y ∈ U, w' y ∈ Icc (ψ₁ y) (ψ₂ y) := by
    intro y hy
    by_cases hyB : y ∈ B
    · simp only [hw'def, hyB, ↓reduceIte]
      have key : ∀ η > 0, ballLimit w y ∈ Icc (ψ₁ y - η) (ψ₂ y + η) := by
        intro η hη
        obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.1
          (hc₁.continuousAt (hBo.mem_nhds hyB)) η hη
        obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.1
          (hc₂.continuousAt (hBo.mem_nhds hyB)) η hη
        obtain ⟨δ₃, hδ₃, h₃⟩ := Metric.isOpen_iff.1 hBo y hyB
        set ρ := min δ₁ (min δ₂ δ₃)
        have hρ : 0 < ρ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
        have hρB : ball y ρ ⊆ B := (ball_subset_ball ((min_le_right _ _).trans
          (min_le_right _ _))).trans h₃
        refine ballLimit_mem (ball_mem_nhds y hρ) (hint.mono_set hρB) (hosc y hyB)
          (convex_Icc _ _) isClosed_Icc ?_
        rw [ae_restrict_iff' measurableSet_ball]
        refine ae_of_all _ fun z hz ↦ ?_
        rw [mem_ball] at hz
        have a1 := h₁ (lt_of_lt_of_le hz (min_le_left _ _))
        have a2 := h₂ (lt_of_lt_of_le hz ((min_le_right _ _).trans (min_le_left _ _)))
        have hzK := hK z (hBU' (hρB (mem_ball.2 hz)))
        rw [Real.dist_eq, abs_lt] at a1 a2
        exact ⟨by linarith [hzK.1], by linarith [hzK.2]⟩
      refine ⟨le_of_forall_pos_le_add fun η hη ↦ ?_, le_of_forall_pos_le_add fun η hη ↦ ?_⟩
      · linarith [(key η hη).1]
      · exact (key η hη).2
    · simp only [hw'def, hyB, ↓reduceIte]; exact hK y hy
  have hmin : IsObstacleMinimizer U B (fun _ ↦ 0) g (fun y ↦ Icc (ψ₁ y) (ψ₂ y)) w' Gw := by
    refine ⟨hw.1.congr_ae hae, fun y hy ↦ ?_, hK', fun v Gv hv hb hKv ↦ ?_⟩
    · simp only [hw'def, hy.2, ↓reduceIte]; exact hw.2.1 y hy
    · have := hw.2.2.2 v Gv hv hb hKv
      rw [energyJ_zero, energyJ_zero] at this
      rwa [energyJ_zero, energyJ_zero]
  refine ⟨w', hae, hmin, hcont, fun x hx ↦ ?_⟩
  obtain ⟨r, hr, h, hrO, hh, hae'⟩ := hloc x hx
  have hEq : EqOn w' h (ball x r) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_ball
      (hcont.mono (hrO.trans hOB)) hh.continuousOn
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hrO.trans (hOB.trans hBU')) hae, hae']
      with y h1 h2
    rw [h1, h2]
  exact (harmonicAt_congr_nhds (eventually_of_mem (ball_mem_nhds x hr) hEq)).2
    (hh x (mem_ball_self hr))

/-- **The comparison function** (constrained Dirichlet minimization). Let `1 ≤ d`, `U` open,
`B` bounded open with `closure B ⊆ U`, `O ⊆ B` open; `ψ₁, g, ψ₂ ∈ H¹_loc(U)` with
`0 ≤ ψ₁ ≤ g ≤ ψ₂` on `U`, `ψ₁, ψ₂` continuous on `B`, `ψ₁` weakly subharmonic and `ψ₂` weakly
superharmonic in every ball `D ⊂⊂ O`, and `ψ₁ = ψ₂` on `B \ O`. Then there is `w ∈ H¹_loc(U)`
minimizing `∫_B |∇φ|²` among `φ ∈ H¹_loc(U)` with `φ = g` a.e. off `B` and `ψ₁ ≤ φ ≤ ψ₂` a.e.,
with `w = g` on `U \ B`, `ψ₁ ≤ w ≤ ψ₂` on `U`, `w` continuous on `B` and harmonic in `O`. -/
theorem exists_comparison (hd : 1 ≤ d) {U B O : Set (E d)} (hU : IsOpen U) (hBo : IsOpen B)
    (hBb : Bornology.IsBounded B) (hBU : closure B ⊆ U) (hO : IsOpen O) (hOB : O ⊆ B)
    {g ψ₁ ψ₂ : E d → ℝ} {Gg G₁ G₂ : E d → E d} (hg : MemH1Loc U g Gg)
    (hψ₁ : MemH1Loc U ψ₁ G₁) (hψ₂ : MemH1Loc U ψ₂ G₂) (hψ₁0 : ∀ y ∈ U, 0 ≤ ψ₁ y)
    (hg₁ : ∀ y ∈ U, ψ₁ y ≤ g y) (hg₂ : ∀ y ∈ U, g y ≤ ψ₂ y)
    (hc₁ : ContinuousOn ψ₁ B) (hc₂ : ContinuousOn ψ₂ B)
    (hsub : ∀ z r, 0 < r → closedBall z r ⊆ O → IsWeakSubharmonicIn U (ball z r) ψ₁ G₁)
    (hsup : ∀ z r, 0 < r → closedBall z r ⊆ O → IsWeakSuperharmonicIn U (ball z r) ψ₂ G₂)
    (heq : ∀ x ∈ B \ O, ψ₁ x = ψ₂ x) :
    ∃ (w : E d → ℝ) (Gw : E d → E d),
      IsObstacleMinimizer U B (fun _ ↦ 0) g (fun y ↦ Icc (ψ₁ y) (ψ₂ y)) w Gw ∧
      ContinuousOn w B ∧ HarmonicOnNhd w O := by
  obtain ⟨w, Gw, hw⟩ := exists_isObstacleMinimizer_of_isBounded hd (Q := fun _ ↦ 0)
    (K := fun y ↦ Icc (ψ₁ y) (ψ₂ y)) hU ⟨0, fun _ _ ↦ by simp⟩ measurable_const hg
    hBo.measurableSet hBb hBU (fun _ ↦ isClosed_Icc) fun y hy ↦ ⟨hg₁ y hy, hg₂ y hy⟩
  obtain ⟨w', -, hmin, hcont, hharm⟩ := hw.exists_continuous_harmonic hd hU hBo hBb hBU hO hOB
    hψ₁ hψ₂ hψ₁0 hc₁ hc₂ hsub hsup heq
  exact ⟨w', Gw, hmin, hcont, hharm⟩

/-- **Interior gradient bound for the comparison function** (De Silva–Jerison, Theorem 1.3,
Step 2b). For `1 ≤ d` there is `C = C(d)` such that, if `w` is harmonic in `O`,
`closedBall x r ⊆ O` and `0 ≤ w ≤ ψ ≤ K r` on `closedBall x r`, then `|∇w(x)| ≤ C K`. -/
theorem norm_gradient_le_of_le_obstacle (hd : 1 ≤ d) :
    ∃ C : ℝ, ∀ {O : Set (E d)} {w ψ : E d → ℝ} {x : E d} {r K : ℝ}, 0 < r →
      closedBall x r ⊆ O → HarmonicOnNhd w O →
      (∀ y ∈ closedBall x r, 0 ≤ w y ∧ w y ≤ ψ y) → (∀ y ∈ closedBall x r, ψ y ≤ K * r) →
      ‖∇ w x‖ ≤ C * K := by
  obtain ⟨C, hC⟩ := norm_gradient_le_of_harmonic hd
  refine ⟨C, fun {O w ψ x r K} hr hxO hw hwψ hψK ↦ ?_⟩
  have h := hC w x r (K * r) hr (hw.mono hxO) fun y hy ↦ by
    rw [abs_of_nonneg (hwψ y hy).1]; exact (hwψ y hy).2.trans (hψK y hy)
  rwa [mul_div_assoc, mul_div_cancel_right₀ _ hr.ne'] at h

end

end EllipticBernoulli
