/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.MonotoneCone.ComparisonRegular
import EllipticBernoulli.Singular.Replacement
import EllipticBernoulli.Sobolev.IBP
import EllipticBernoulli.Sobolev.L2Inner
import EllipticBernoulli.Sobolev.Lattice
import EllipticBernoulli.Sobolev.Lipschitz

/-!
# Obstacles for the comparison function

* Minimizers are weakly subharmonic (`IsObstacleMinimizer.isWeakSubharmonicIn`), and weakly
  superharmonic in balls inside their positive phase (`IsObstacleMinimizer.isWeakSuperharmonicIn`):
  one-sided first variation, using that the positivity term of `J_Q` does not increase under
  `u ↦ u − tη` and does not change under `u ↦ u + tη` inside `{u > 0}`. Packaged for local energy
  minimizers in `IsLocalEnergyMinimizer.exists_weakHarmonic`.
* Adding `a ζ` with `ζ` smooth, `Δζ ≥ 0`, `a ≥ 0` preserves weak subharmonicity, and subtracting it
  preserves weak superharmonicity (`IsWeakSubharmonicIn.add_smul`,
  `IsWeakSuperharmonicIn.sub_smul`; integration by parts).
* `exists_comparison_of_minimizers`: for local minimizers `0 ≤ v ≤ u` of `J` and a smooth
  subharmonic `ζ ≥ 0`, the comparison function `w` between the obstacles `v + a ζ ≤ w ≤ u − a ζ`
  (any boundary data `g` in between): continuous in `B`, harmonic in `B ∩ {u > 0}`, `w = 0` where
  `u = 0`, and `w − v ≥ a ζ`, `u − w ≥ a ζ` (the quantitative gaps near the top in De Silva–Jerison,
  Theorem 1.3, Step 2a, are obtained by choosing `ζ` positive only near the top).

## References

* D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
  (2011), 538–555; arXiv:1009.4694.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped ENNReal Gradient Laplacian ContDiff

namespace EllipticBernoulli

variable {d : ℕ}

public section

section Algebra

variable {X : Type*} [MeasurableSpace X]

/-- **One-sided first variation.** If `∫ |A|² ≤ ∫ |A − t V|²` for every `t > 0` (`A, V ∈ L²`),
then `∫ ⟪A, V⟫ ≤ 0`. -/
theorem integral_inner_nonpos_of_forall_le {μ : Measure X} {A V : X → E d}
    (hA : MemLp A 2 μ) (hV : MemLp V 2 μ)
    (h : ∀ t : ℝ, 0 < t → ∫⁻ x, ENNReal.ofReal (‖A x‖ ^ 2) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (‖A x - t • V x‖ ^ 2) ∂μ) :
    ∫ x, inner ℝ (A x) (V x) ∂μ ≤ 0 := by
  set a := ∫ x, inner ℝ (A x) (V x) ∂μ
  set K := ∫ x, ‖V x‖ ^ 2 ∂μ
  have hK : 0 ≤ K := integral_nonneg fun _ ↦ sq_nonneg _
  have hIA := hA.norm.integrable_sq
  have hIV := hV.norm.integrable_sq
  have hIAV := integrable_inner_of_memLp hA hV
  have key : ∀ t : ℝ, 0 < t → 2 * t * a ≤ t ^ 2 * K := by
    intro t ht
    have ht' := h t ht
    rw [lintegral_norm_sq_eq_ofReal hA,
      lintegral_norm_sq_eq_ofReal (A := fun x ↦ A x - t • V x) (hA.sub (hV.const_smul t)),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)] at ht'
    have hexp : ∀ x, ‖A x - t • V x‖ ^ 2 =
        ‖A x‖ ^ 2 + (-2 * t) * inner ℝ (A x) (V x) + t ^ 2 * ‖V x‖ ^ 2 := by
      intro x
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [hexp] at ht'
    rw [integral_add (f := fun x ↦ ‖A x‖ ^ 2 + (-2 * t) * inner ℝ (A x) (V x))
      (hIA.add (hIAV.const_mul _)) (hIV.const_mul _), integral_add hIA (hIAV.const_mul _),
      integral_const_mul, integral_const_mul] at ht'
    linarith
  by_contra hpos
  push Not at hpos
  have hK1 : 0 < K + 1 := by linarith
  set t := a / (K + 1) with ht
  have htpos : 0 < t := div_pos hpos hK1
  have h1 := key t htpos
  have h2 : 2 * a ≤ t * K := by nlinarith
  have h3 : t * K < a := by
    rw [ht, div_mul_eq_mul_div, div_lt_iff₀ hK1]; nlinarith
  linarith

end Algebra

/-- **From energy to Dirichlet energy.** If `J_Q(ψ; D) ≤ J_Q(φ; D)`, `|Q| ≤ C` on `D` (finite
measure) and `{φ > 0} ⊆ {ψ > 0}` in `D`, then `∫_D |∇ψ|² ≤ ∫_D |∇φ|²`. -/
theorem lintegral_norm_sq_le_of_energyJ_le {D : Set (E d)} (hDm : MeasurableSet D)
    (hDf : volume D ≠ ⊤) {Q ψ φ : E d → ℝ} {G Gφ : E d → E d} {C : ℝ}
    (hQ : ∀ x ∈ D, |Q x| ≤ C) (hpos : ∀ x ∈ D, 0 < φ x → 0 < ψ x)
    (hG : AEStronglyMeasurable G (volume.restrict D))
    (hGφ : AEStronglyMeasurable Gφ (volume.restrict D))
    (hE : energyJ D Q ψ G ≤ energyJ D Q φ Gφ) :
    ∫⁻ x in D, ENNReal.ofReal (‖G x‖ ^ 2) ≤ ∫⁻ x in D, ENNReal.ofReal (‖Gφ x‖ ^ 2) := by
  set P := ∫⁻ x in D, ENNReal.ofReal (Q x ^ 2 * (posSet ψ D).indicator 1 x) with hPdef
  have hind : ∀ (u : E d → ℝ) x, (posSet u D).indicator (1 : E d → ℝ) x ≤ 1 := fun u x ↦ by
    by_cases hx : x ∈ posSet u D <;> simp [hx]
  have hind0 : ∀ (u : E d → ℝ) x, 0 ≤ (posSet u D).indicator (1 : E d → ℝ) x := fun u x ↦
    indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hP : P ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in D, ENNReal.ofReal (C ^ 2)) ?_ ?_
    · rw [setLIntegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDf
    · refine setLIntegral_mono' hDm fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
      have hQ2 : Q x ^ 2 ≤ C ^ 2 := by
        have := hQ x hx
        nlinarith [abs_nonneg (Q x), sq_abs (Q x)]
      nlinarith [hind ψ x, hind0 ψ x, sq_nonneg (Q x)]
  have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (‖G x‖ ^ 2)) (volume.restrict D) :=
    (hG.norm.aemeasurable.pow_const 2).ennreal_ofReal
  have hmφ : AEMeasurable (fun x ↦ ENNReal.ofReal (‖Gφ x‖ ^ 2)) (volume.restrict D) :=
    (hGφ.norm.aemeasurable.pow_const 2).ennreal_ofReal
  have h1 : energyJ D Q ψ G = (∫⁻ x in D, ENNReal.ofReal (‖G x‖ ^ 2)) + P := by
    unfold energyJ
    rw [hPdef, ← lintegral_add_left' hm]
    refine lintegral_congr fun x ↦ ENNReal.ofReal_add (sq_nonneg _)
      (mul_nonneg (sq_nonneg _) (hind0 ψ x))
  have h2 : energyJ D Q φ Gφ ≤ (∫⁻ x in D, ENNReal.ofReal (‖Gφ x‖ ^ 2)) + P := by
    unfold energyJ
    rw [hPdef, ← lintegral_add_left' hmφ]
    refine setLIntegral_mono' hDm fun x hx ↦ ?_
    rw [← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hind0 ψ x))]
    refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
      (sq_nonneg _)))
    by_cases hφx : 0 < φ x
    · have : x ∈ posSet ψ D := ⟨hx, hpos x hx hφx⟩
      rw [indicator_of_mem this]; exact hind φ x
    · have : x ∉ posSet φ D := fun h ↦ hφx h.2
      rw [indicator_of_notMem this]; exact hind0 ψ x
  rw [h1] at hE
  exact (ENNReal.add_le_add_iff_right hP).1 (hE.trans h2)

/-- **Minimizers are weakly subharmonic.** If `ψ` minimizes `J_Q(·; ball z r)` with its own
boundary values (unconstrained), `closedBall z r ⊆ U` and `|Q| ≤ C` on the ball, then `ψ` is
weakly subharmonic in the ball. -/
theorem IsObstacleMinimizer.isWeakSubharmonicIn {U : Set (E d)} (hU : IsOpen U)
    {Q ψ : E d → ℝ} {G : E d → E d} {z : E d} {r : ℝ} (hB : closedBall z r ⊆ U) {C : ℝ}
    (hQ : ∀ x ∈ ball z r, |Q x| ≤ C)
    (hmin : IsObstacleMinimizer U (ball z r) Q ψ (fun _ ↦ univ) ψ G) :
    IsWeakSubharmonicIn U (ball z r) ψ G := by
  unfold IsWeakSubharmonicIn
  intro η Gη hη hη0 hηout
  refine integral_inner_nonpos_of_forall_le (hmin.1.memLp_grad_ball hB)
    (hη.memLp_grad_ball hB) fun t ht ↦ ?_
  have hφ := hmin.1.sub (hη.const_mul t)
  have hE := hmin.2.2.2 _ _ hφ
    ((ae_restrict_iff' (hU.measurableSet.diff measurableSet_ball)).2
      (ae_of_all _ fun y hy ↦ by simp [hηout y hy]))
    (ae_of_all _ fun _ ↦ mem_univ _)
  refine lintegral_norm_sq_le_of_energyJ_le measurableSet_ball measure_ball_lt_top.ne hQ
    (fun x hx hφx ↦ ?_) (hmin.1.memLp_grad_ball hB).aestronglyMeasurable
    (hφ.memLp_grad_ball hB).aestronglyMeasurable hE
  have := hη0 x (hB (ball_subset_closedBall hx))
  have h2 : 0 < ψ x - t * η x := hφx
  nlinarith

/-- **Minimizers are weakly superharmonic in their positive phase.** As
`IsObstacleMinimizer.isWeakSubharmonicIn`, for a ball on which `ψ > 0`. -/
theorem IsObstacleMinimizer.isWeakSuperharmonicIn {U : Set (E d)} (hU : IsOpen U)
    {Q ψ : E d → ℝ} {G : E d → E d} {z : E d} {r : ℝ} (hB : closedBall z r ⊆ U) {C : ℝ}
    (hQ : ∀ x ∈ ball z r, |Q x| ≤ C) (hψ : ∀ x ∈ ball z r, 0 < ψ x)
    (hmin : IsObstacleMinimizer U (ball z r) Q ψ (fun _ ↦ univ) ψ G) :
    IsWeakSuperharmonicIn U (ball z r) ψ G := by
  unfold IsWeakSuperharmonicIn
  intro η Gη hη hη0 hηout
  have hneg : MemH1Loc U (fun x ↦ -η x) (fun x ↦ -Gη x) := hη.neg
  have key := integral_inner_nonpos_of_forall_le (hmin.1.memLp_grad_ball hB)
    (hneg.memLp_grad_ball hB) fun t ht ↦ ?_
  · have e : ∀ x, inner ℝ (G x) (-Gη x) = -inner ℝ (G x) (Gη x) := fun x ↦ inner_neg_right _ _
    simp_rw [e] at key
    rw [integral_neg] at key
    linarith
  have hφ := hmin.1.sub (hneg.const_mul t)
  have hE := hmin.2.2.2 _ _ hφ
    ((ae_restrict_iff' (hU.measurableSet.diff measurableSet_ball)).2
      (ae_of_all _ fun y hy ↦ by simp [hηout y hy]))
    (ae_of_all _ fun _ ↦ mem_univ _)
  exact lintegral_norm_sq_le_of_energyJ_le measurableSet_ball measure_ball_lt_top.ne hQ
    (fun x hx _ ↦ hψ x hx) (hmin.1.memLp_grad_ball hB).aestronglyMeasurable
    (hφ.memLp_grad_ball hB).aestronglyMeasurable hE

/-- **Local energy minimizers are weakly subharmonic, and weakly superharmonic in their positive
phase**, for bounded `Q`. -/
theorem IsLocalEnergyMinimizer.exists_weakHarmonic {U : Set (E d)} (hU : IsOpen U)
    {Q u : E d → ℝ} (hQ : ∃ C, ∀ x ∈ U, |Q x| ≤ C) (hmin : IsLocalEnergyMinimizer U Q u) :
    ∃ Gu : E d → E d, MemH1Loc U u Gu ∧
      (∀ z r, 0 < r → closedBall z r ⊆ U → IsWeakSubharmonicIn U (ball z r) u Gu) ∧
      (∀ z r, 0 < r → closedBall z r ⊆ U → (∀ x ∈ ball z r, 0 < u x) →
        IsWeakSuperharmonicIn U (ball z r) u Gu) := by
  obtain ⟨C, hC⟩ := hQ
  obtain ⟨Gu, hGu, hball⟩ := hmin
  have hQ' : ∀ z r, closedBall z r ⊆ U → ∀ x ∈ ball z r, |Q x| ≤ C :=
    fun z r hB x hx ↦ hC x (hB (ball_subset_closedBall hx))
  exact ⟨Gu, hGu, fun z r hr hB ↦ (hball z r hr hB).isWeakSubharmonicIn hU hB (hQ' z r hB),
    fun z r hr hB hpos ↦ (hball z r hr hB).isWeakSuperharmonicIn hU hB (hQ' z r hB) hpos⟩

/-- `ψ + a ζ ∈ H¹_loc` for smooth `ζ`. -/
theorem MemH1Loc.add_smul_smooth {U : Set (E d)} (hU : IsOpen U) {ψ ζ : E d → ℝ}
    {G : E d → E d} (hψ : MemH1Loc U ψ G) (hζ : ContDiff ℝ 1 ζ) (a : ℝ) :
    MemH1Loc U (fun x ↦ ψ x + a * ζ x) (fun x ↦ G x + a • ∇ ζ x) :=
  hψ.add ((memH1Loc_gradient_of_contDiff hU hζ).const_mul a)

/-- `ψ − a ζ ∈ H¹_loc` for smooth `ζ`. -/
theorem MemH1Loc.sub_smul_smooth {U : Set (E d)} (hU : IsOpen U) {ψ ζ : E d → ℝ}
    {G : E d → E d} (hψ : MemH1Loc U ψ G) (hζ : ContDiff ℝ 1 ζ) (a : ℝ) :
    MemH1Loc U (fun x ↦ ψ x - a * ζ x) (fun x ↦ G x - a • ∇ ζ x) :=
  hψ.sub ((memH1Loc_gradient_of_contDiff hU hζ).const_mul a)

/-- `∫_D ⟪∇ζ, ∇η⟫ ≤ 0` for smooth `ζ` with `Δζ ≥ 0` on `D = ball z r` and `η ≥ 0` vanishing off
`D` (integration by parts). -/
theorem integral_inner_gradient_nonpos {U : Set (E d)} (hU : IsOpen U) {z : E d} {r : ℝ}
    (hB : closedBall z r ⊆ U) {ζ : E d → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hΔ : ∀ x ∈ ball z r, 0 ≤ Δ ζ x) {η : E d → ℝ} {Gη : E d → E d} (hη : MemH1Loc U η Gη)
    (hη0 : ∀ y ∈ U, 0 ≤ η y) (hηout : ∀ y ∈ U \ ball z r, η y = 0) :
    ∫ y in ball z r, inner ℝ (∇ ζ y) (Gη y) ≤ 0 := by
  have hDU : ball z r ⊆ U := ball_subset_closedBall.trans hB
  have hη0' : ∀ᵐ y ∂(volume.restrict (U \ ball z r)), η y = 0 :=
    (ae_restrict_iff' (hU.measurableSet.diff measurableSet_ball)).2 (ae_of_all _ hηout)
  have hibp := hη.1.integral_inner_gradient_eq_neg hU (isCompact_closedBall z r) hB
    (ae_restrict_of_ae_restrict_of_subset (sdiff_subset_sdiff_right ball_subset_closedBall) hη0')
    hζ
  have hG0 := (ae_restrict_iff' (hU.measurableSet.diff measurableSet_ball)).1
    (hη.1.ae_eq_zero_off hU hη0')
  have e1 : ∫ y in U, inner ℝ (Gη y) (∇ ζ y) = ∫ y in ball z r, inner ℝ (Gη y) (∇ ζ y) :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hU.measurableSet.nullMeasurableSet hDU
      (by filter_upwards [hG0] with y hy hyU; rw [hy hyU, inner_zero_left])
  have e2 : ∫ y in U, η y * Δ ζ y = ∫ y in ball z r, η y * Δ ζ y :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hU.measurableSet.nullMeasurableSet hDU
      (ae_of_all _ fun y hy ↦ by rw [hηout y hy, zero_mul])
  have hnn : 0 ≤ ∫ y in ball z r, η y * Δ ζ y :=
    setIntegral_nonneg measurableSet_ball fun y hy ↦ mul_nonneg (hη0 y (hDU hy)) (hΔ y hy)
  have e3 : ∫ y in ball z r, inner ℝ (∇ ζ y) (Gη y) =
      ∫ y in ball z r, inner ℝ (Gη y) (∇ ζ y) :=
    integral_congr_ae (ae_of_all _ fun y ↦ real_inner_comm _ _)
  rw [e3, ← e1, hibp, e2]
  linarith

/-- **Adding a subharmonic smooth function** preserves weak subharmonicity. -/
theorem IsWeakSubharmonicIn.add_smul {U : Set (E d)} (hU : IsOpen U) {ψ ζ : E d → ℝ}
    {G : E d → E d} (hψ : MemH1Loc U ψ G) {z : E d} {r : ℝ} (hB : closedBall z r ⊆ U)
    (hsub : IsWeakSubharmonicIn U (ball z r) ψ G) (hζ : ContDiff ℝ ∞ ζ)
    (hΔ : ∀ x ∈ ball z r, 0 ≤ Δ ζ x) {a : ℝ} (ha : 0 ≤ a) :
    IsWeakSubharmonicIn U (ball z r) (fun x ↦ ψ x + a * ζ x) (fun x ↦ G x + a • ∇ ζ x) := by
  unfold IsWeakSubharmonicIn
  intro η Gη hη hη0 hηout
  have hζL := (memH1Loc_gradient_of_contDiff hU (hζ.of_le (by simp))).memLp_grad_ball hB
  have hGη := hη.memLp_grad_ball hB
  have e : ∫ y in ball z r, inner ℝ (G y + a • ∇ ζ y) (Gη y) =
      (∫ y in ball z r, inner ℝ (G y) (Gη y)) + a * ∫ y in ball z r, inner ℝ (∇ ζ y) (Gη y) := by
    simp_rw [inner_add_left, real_inner_smul_left]
    rw [integral_add (integrable_inner_of_memLp (hψ.memLp_grad_ball hB) hGη)
      ((integrable_inner_of_memLp hζL hGη).const_mul a), integral_const_mul]
  rw [e]
  have h1 := hsub η Gη hη hη0 hηout
  have h2 := integral_inner_gradient_nonpos hU hB hζ hΔ hη hη0 hηout
  nlinarith

/-- **Subtracting a subharmonic smooth function** preserves weak superharmonicity. -/
theorem IsWeakSuperharmonicIn.sub_smul {U : Set (E d)} (hU : IsOpen U) {ψ ζ : E d → ℝ}
    {G : E d → E d} (hψ : MemH1Loc U ψ G) {z : E d} {r : ℝ} (hB : closedBall z r ⊆ U)
    (hsup : IsWeakSuperharmonicIn U (ball z r) ψ G) (hζ : ContDiff ℝ ∞ ζ)
    (hΔ : ∀ x ∈ ball z r, 0 ≤ Δ ζ x) {a : ℝ} (ha : 0 ≤ a) :
    IsWeakSuperharmonicIn U (ball z r) (fun x ↦ ψ x - a * ζ x) (fun x ↦ G x - a • ∇ ζ x) := by
  unfold IsWeakSuperharmonicIn
  intro η Gη hη hη0 hηout
  have hζL := (memH1Loc_gradient_of_contDiff hU (hζ.of_le (by simp))).memLp_grad_ball hB
  have hGη := hη.memLp_grad_ball hB
  have e : ∫ y in ball z r, inner ℝ (G y - a • ∇ ζ y) (Gη y) =
      (∫ y in ball z r, inner ℝ (G y) (Gη y)) - a * ∫ y in ball z r, inner ℝ (∇ ζ y) (Gη y) := by
    simp_rw [inner_sub_left, real_inner_smul_left]
    rw [integral_sub (integrable_inner_of_memLp (hψ.memLp_grad_ball hB) hGη)
      ((integrable_inner_of_memLp hζL hGη).const_mul a), integral_const_mul]
  rw [e]
  have h1 := hsup η Gη hη hη0 hηout
  have h2 := integral_inner_gradient_nonpos hU hB hζ hΔ hη hη0 hηout
  nlinarith

/-- **The comparison function of De Silva–Jerison** (Theorem 1.3, Step 2a), by constrained
Dirichlet minimization. Let `1 ≤ d`, `U` open, `B` bounded open with `closure B ⊆ U`; `u, v`
continuous local minimizers of `J_{Q_u}`, `J_{Q_v}` in `U` (bounded `Q_u, Q_v`) with
`0 ≤ v ≤ u`; `ζ ≥ 0` smooth with `Δζ ≥ 0` on `U`, `a ≥ 0`; and boundary data `g ∈ H¹_loc(U)` with
`v + a ζ ≤ g ≤ u − a ζ` on `U`. Then there is a minimizer `w` of `∫_B |∇φ|²` among
`φ ∈ H¹_loc(U)` with `φ = g` a.e. off `B` and `v + a ζ ≤ φ ≤ u − a ζ` a.e., such that `w = g` on
`U \ B`, `v + a ζ ≤ w ≤ u − a ζ` on `U`, `w` is continuous on `B` and harmonic in
`B ∩ {u > 0}`. -/
theorem exists_comparison_of_minimizers (hd : 1 ≤ d) {U B : Set (E d)} (hU : IsOpen U)
    (hBo : IsOpen B) (hBb : Bornology.IsBounded B) (hBU : closure B ⊆ U)
    {Qu Qv u v ζ g : E d → ℝ} {Gg : E d → E d}
    (hQu : ∃ C, ∀ x ∈ U, |Qu x| ≤ C) (hQv : ∃ C, ∀ x ∈ U, |Qv x| ≤ C)
    (hu : IsLocalEnergyMinimizer U Qu u) (hv : IsLocalEnergyMinimizer U Qv v)
    (hcu : ContinuousOn u U) (hcv : ContinuousOn v U) (hv0 : ∀ y ∈ U, 0 ≤ v y)
    (hζ : ContDiff ℝ ∞ ζ) (hζ0 : ∀ y ∈ U, 0 ≤ ζ y) (hΔ : ∀ y ∈ U, 0 ≤ Δ ζ y) {a : ℝ}
    (ha : 0 ≤ a) (hg : MemH1Loc U g Gg) (hg₁ : ∀ y ∈ U, v y + a * ζ y ≤ g y)
    (hg₂ : ∀ y ∈ U, g y ≤ u y - a * ζ y) :
    ∃ (w : E d → ℝ) (Gw : E d → E d),
      IsObstacleMinimizer U B (fun _ ↦ 0) g
        (fun y ↦ Icc (v y + a * ζ y) (u y - a * ζ y)) w Gw ∧
      ContinuousOn w B ∧ HarmonicOnNhd w {x ∈ B | 0 < u x} := by
  have hBU' : B ⊆ U := subset_closure.trans hBU
  obtain ⟨Gu, hGu, -, hsupu⟩ := hu.exists_weakHarmonic hU hQu
  obtain ⟨Gv, hGv, hsubv, -⟩ := hv.exists_weakHarmonic hU hQv
  have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le (by simp)
  have hO : IsOpen {x ∈ B | 0 < u x} := by
    have := (hcu.mono hBU').isOpen_inter_preimage hBo (isOpen_Ioi (a := (0 : ℝ)))
    simpa [Set.inter_def] using this
  have hcζ : ContinuousOn ζ B := hζ.continuous.continuousOn
  refine exists_comparison hd hU hBo hBb hBU hO (fun x hx ↦ hx.1) hg
    (hGv.add_smul_smooth hU hζ1 a) (hGu.sub_smul_smooth hU hζ1 a)
    (fun y hy ↦ add_nonneg (hv0 y hy) (mul_nonneg ha (hζ0 y hy))) hg₁ hg₂
    ((hcv.mono hBU').add (continuousOn_const.mul hcζ))
    ((hcu.mono hBU').sub (continuousOn_const.mul hcζ)) ?_ ?_ ?_
  · intro z r hr hzO
    have hB : closedBall z r ⊆ U := hzO.trans fun x hx ↦ hBU' hx.1
    exact (hsubv z r hr hB).add_smul hU hGv hB hζ
      (fun x hx ↦ hΔ x (hB (ball_subset_closedBall hx))) ha
  · intro z r hr hzO
    have hB : closedBall z r ⊆ U := hzO.trans fun x hx ↦ hBU' hx.1
    exact (hsupu z r hr hB fun x hx ↦ (hzO (ball_subset_closedBall hx)).2).sub_smul hU hGu hB
      hζ (fun x hx ↦ hΔ x (hB (ball_subset_closedBall hx))) ha
  · intro x hx
    have hxU := hBU' hx.1
    have hux : u x ≤ 0 := not_lt.1 fun h ↦ hx.2 ⟨hx.1, h⟩
    have h1 := (hg₁ x hxU).trans (hg₂ x hxU)
    have h2 := mul_nonneg ha (hζ0 x hxU)
    have h3 := hv0 x hxU
    linarith

end

end EllipticBernoulli
