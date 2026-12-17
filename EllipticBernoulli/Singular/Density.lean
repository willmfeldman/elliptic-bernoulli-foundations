/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Variational
public import EllipticBernoulli.Basic.Setting
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import EllipticBernoulli.Singular.Lipschitz
import EllipticBernoulli.Singular.Replacement
import EllipticBernoulli.QuantChart.LocalChart
import EllipticBernoulli.Harmonic.MeanValue
import EllipticBernoulli.Sobolev.Energy
import EllipticBernoulli.Sobolev.Lattice
import EllipticBernoulli.Sobolev.Poincare
import EllipticBernoulli.Viscosity.Basic
import EllipticBernoulli.Viscosity.Local

/-!
# Density of the zero phase at free-boundary points (Alt–Caffarelli, Lemma 3.7 type)

For `2 ≤ d` there is `c = c(d) > 0` such that, if `u ≥ 0` is a continuous local minimizer
(`Q ≡ 1`) in the open set `U`, `x ∈ freeBoundary u U` and `B̄_{2r}(x) ⊆ U`, then
`|{u = 0} ∩ B_r(x)| ≥ c rᵈ` (`exists_volume_zero_inter_ball_ge`).

## Proof

Put `R = r/2`, `x₀ = x + (3R/4) e` for a unit vector `e`, `B = B_R(x₀) ⊆ B_r(x)` and `ρ = R/5`, so
that `B̄_ρ(x) ⊆ B_R(x₀) \ B_{R/2}(x₀)`. Let `h` be the harmonic replacement of `u` in `B`
(`exists_harmonicReplacement`) and `w = u − h`.
* Minimality of `u` against `h` and the Pythagoras identity give
  `∫_B |∇w|² ≤ |B \ {u > 0}| ≤ |{u = 0} ∩ B_r(x)|` (`dirichlet_sub_le_volume_zero`).
* The Poincaré inequality on the annulus `B_R(x₀) \ B_{R/2}(x₀)` (where `w` has zero outer trace)
  bounds `∫_{B_ρ(x)} w²` by `C R² ∫_B |∇w|²`.
* Non-degeneracy and the universal Lipschitz bound give `∫_{B_ρ(x)} u ≥ 2 a |B_ρ|` with `a = θ r`,
  and `u ≤ L |· − x|` near `x`. By the mean value property of `h`, either `h(x) ≤ a`, and then
  `∫_{B_ρ(x)} (u − h) ≥ a |B_ρ|`, or `h(x) > a`, and then `∫_{B_κ(x)} (h − u) ≥ (a/2) |B_κ|` for
  `κ = min(ρ, a/(2L))`. Cauchy–Schwarz gives `∫_{B_ρ(x)} w² ≥ a² |B_κ| / 4`
  (`le_integral_sq_sub_of_harmonic`).

No maximum principle, Harnack inequality or full-ball Poincaré inequality is used.

Dimension: `2 ≤ d` (non-degeneracy).
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped ENNReal NNReal

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- The volume of a ball: `|B_r(x)| = rᵈ |B_1|`. -/
theorem volume_real_ball_eq (hd : 1 ≤ d) (x : E d) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = r ^ d * volume.real (ball (0 : E d) 1) := by
  have : Nontrivial (E d) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  rw [measureReal_def, Measure.addHaar_ball volume x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]

/-- **Cauchy–Schwarz on a set of finite measure:** `(∫_S f)² ≤ |S| ∫_S f²`. -/
theorem sq_setIntegral_le {S : Set (E d)} (hS : volume S ≠ ∞) {f : E d → ℝ}
    (hf : IntegrableOn f S) (hf2 : IntegrableOn (fun x ↦ f x ^ 2) S) :
    (∫ x in S, f x) ^ 2 ≤ volume.real S * ∫ x in S, f x ^ 2 := by
  set V := volume.real S
  set I := ∫ x in S, f x
  set J := ∫ x in S, f x ^ 2
  rcases (measureReal_nonneg : 0 ≤ V).lt_or_eq with hV | hV
  · -- `0 ≤ ∫_S (f − c)² = J − 2 c I + c² V` with `c = I / V`
    have hV0 : V ≠ 0 := hV.ne'
    set c := I / V
    have hc : IntegrableOn (fun _ ↦ c) S := integrableOn_const hS
    have h0 : 0 ≤ ∫ x in S, (f x - c) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ x in S, (f x - c) ^ 2 = J - 2 * c * I + c ^ 2 * V := by
      have : ∀ x, (f x - c) ^ 2 = f x ^ 2 - 2 * c * f x + c ^ 2 := fun x ↦ by ring
      simp_rw [this]
      rw [integral_add, integral_sub, integral_const_mul, integral_const, smul_eq_mul,
        measureReal_restrict_apply_univ]
      · ring
      · exact hf2
      · exact hf.const_mul _
      · exact hf2.sub (hf.const_mul _)
      · exact integrableOn_const hS
    rw [hexp] at h0
    have : c ^ 2 * V = I * c := by
      simp only [c]; field_simp
    have : I ^ 2 = V * (I * c) := by simp only [c]; field_simp
    nlinarith
  · -- `|S| = 0`: both integrals vanish
    have hS0 : volume S = 0 := by
      rw [measureReal_def, eq_comm, ENNReal.toReal_eq_zero_iff] at hV
      exact hV.resolve_right hS
    have : I = 0 := by simp [I, Measure.restrict_eq_zero.2 hS0]
    have hV' : V = 0 := hV.symm
    rw [this, hV']; simp

/-- **The lower bound for `∫ (u − h)²`.** Let `h` be harmonic near `B̄_ρ(x)`, `u` continuous on
`B̄_ρ(x)` with `u ≤ L |· − x|` on `B_ρ(x)` and `∫_{B_ρ(x)} u ≥ 2 a |B_ρ|`, `a, L > 0`. Then
`∫_{B_ρ(x)} (u − h)² ≥ a² |B_κ| / 4` with `κ = min(ρ, a/(2L))`. -/
theorem le_integral_sq_sub_of_harmonic {u h : E d → ℝ} {x : E d} {ρ a L : ℝ} (hρ : 0 < ρ)
    (ha : 0 < a) (hL : 0 < L) (hu : ContinuousOn u (closedBall x ρ))
    (hh : HarmonicOnNhd h (closedBall x ρ)) (hLip : ∀ z ∈ ball x ρ, u z ≤ L * dist z x)
    (hmass : 2 * a * volume.real (ball x ρ) ≤ ∫ z in ball x ρ, u z) :
    a ^ 2 * volume.real (ball x (min ρ (a / (2 * L)))) / 4 ≤
      ∫ z in ball x ρ, (u z - h z) ^ 2 := by
  set κ := min ρ (a / (2 * L)) with hκdef
  have hκ : 0 < κ := lt_min hρ (by positivity)
  have hκρ : κ ≤ ρ := min_le_left _ _
  have hLκ : L * κ ≤ a / 2 := by
    have := min_le_right ρ (a / (2 * L))
    rw [← hκdef] at this
    calc L * κ ≤ L * (a / (2 * L)) := mul_le_mul_of_nonneg_left this hL.le
      _ = a / 2 := by field_simp
  have hhc : ContinuousOn h (closedBall x ρ) := hh.contDiffOn.continuousOn
  have hcomp := isCompact_closedBall x ρ
  have hint : ∀ {f : E d → ℝ}, ContinuousOn f (closedBall x ρ) → ∀ t ≤ ρ,
      IntegrableOn f (ball x t) := fun hf t ht ↦
    (hf.integrableOn_compact hcomp).mono_set (ball_subset_closedBall.trans
      (closedBall_subset_closedBall ht))
  have hwc : ContinuousOn (fun z ↦ u z - h z) (closedBall x ρ) := hu.sub hhc
  have hw2c : ContinuousOn (fun z ↦ (u z - h z) ^ 2) (closedBall x ρ) := hwc.pow 2
  have hVρ : 0 < volume.real (ball x ρ) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ hρ).ne' measure_ball_lt_top.ne
  have hVκ : 0 < volume.real (ball x κ) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ hκ).ne' measure_ball_lt_top.ne
  have hVκρ : volume.real (ball x κ) ≤ volume.real (ball x ρ) :=
    measureReal_mono (ball_subset_ball hκρ) measure_ball_lt_top.ne
  have hMVρ : ∫ z in ball x ρ, h z = volume.real (ball x ρ) * h x :=
    HarmonicOnNhd.setIntegral_ball_eq hh
  have hMVκ : ∫ z in ball x κ, h z = volume.real (ball x κ) * h x :=
    HarmonicOnNhd.setIntegral_ball_eq (hh.mono (closedBall_subset_closedBall hκρ))
  by_cases hcase : h x ≤ a
  · -- `∫_{B_ρ} (u − h) ≥ a |B_ρ|`
    have hI : a * volume.real (ball x ρ) ≤ ∫ z in ball x ρ, (u z - h z) := by
      rw [integral_sub (hint hu ρ le_rfl) (hint hhc ρ le_rfl), hMVρ]
      nlinarith
    have hCS := sq_setIntegral_le measure_ball_lt_top.ne (hint hwc ρ le_rfl) (hint hw2c ρ le_rfl)
    have h1 : (a * volume.real (ball x ρ)) ^ 2 ≤ (∫ z in ball x ρ, (u z - h z)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hI 2
    have h2 : a ^ 2 * volume.real (ball x ρ) ≤ ∫ z in ball x ρ, (u z - h z) ^ 2 := by
      have := h1.trans hCS
      have h3 : volume.real (ball x ρ) * (a ^ 2 * volume.real (ball x ρ)) ≤
          volume.real (ball x ρ) * ∫ z in ball x ρ, (u z - h z) ^ 2 := by nlinarith
      exact le_of_mul_le_mul_left h3 hVρ
    nlinarith [sq_nonneg a]
  · -- `∫_{B_κ} (h − u) ≥ (a/2) |B_κ|`
    push Not at hcase
    have hub : ∫ z in ball x κ, u z ≤ ∫ z in ball x κ, (a / 2) := by
      refine setIntegral_mono_on (hint hu κ hκρ) (integrableOn_const measure_ball_lt_top.ne)
        measurableSet_ball fun z hz ↦ ?_
      have := hLip z (ball_subset_ball hκρ hz)
      have hz' : dist z x < κ := mem_ball.1 hz
      nlinarith
    rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at hub
    have hI : a / 2 * volume.real (ball x κ) ≤ -∫ z in ball x κ, (u z - h z) := by
      rw [integral_sub (hint hu κ hκρ) (hint hhc κ hκρ), hMVκ]
      nlinarith
    have hCS := sq_setIntegral_le measure_ball_lt_top.ne (hint hwc κ hκρ) (hint hw2c κ hκρ)
    have h1 : (a / 2 * volume.real (ball x κ)) ^ 2 ≤ (∫ z in ball x κ, (u z - h z)) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hI 2
      rwa [neg_sq] at this
    have h2 : a ^ 2 * volume.real (ball x κ) / 4 ≤ ∫ z in ball x κ, (u z - h z) ^ 2 := by
      have := h1.trans hCS
      have h3 : volume.real (ball x κ) * (a ^ 2 * volume.real (ball x κ) / 4) ≤
          volume.real (ball x κ) * ∫ z in ball x κ, (u z - h z) ^ 2 := by nlinarith
      exact le_of_mul_le_mul_left h3 hVκ
    refine h2.trans (setIntegral_mono_set (hint hw2c ρ le_rfl)
      (ae_of_all _ fun _ ↦ sq_nonneg _) (ae_of_all _ (ball_subset_ball hκρ)))

/-- **Energy bound for the harmonic replacement.** If `u ≥ 0` is continuous on `U` and minimizes
`J_1(·; B)` on `B = B_R(x₀)`, `B̄ ⊆ U`, and `h` is a competitor with `∫_B |Gu|² = ∫_B |Gh|² +
∫_B |Gu − Gh|²`, then `∫_B |Gu − Gh|² ≤ |{u = 0} ∩ S|` for every `S ⊇ B`. -/
theorem dirichlet_sub_le_volume_zero {U : Set (E d)} {u h : E d → ℝ} {Gu Gh : E d → E d}
    {x₀ : E d} {R : ℝ} {S : Set (E d)} (hU : IsOpen U) (hc : ContinuousOn u U)
    (hnn : ∀ y ∈ U, 0 ≤ u y) (hGu : MemH1Loc U u Gu) (hB : closedBall x₀ R ⊆ U)
    (hm : ∀ (v : E d → ℝ) (Gv : E d → E d), MemH1Loc U v Gv →
      (∀ᵐ y ∂(volume.restrict (U \ ball x₀ R)), v y = u y) →
      (∀ᵐ y ∂(volume.restrict U), v y ∈ (univ : Set ℝ)) →
      energyJ (ball x₀ R) (fun _ ↦ 1) u Gu ≤ energyJ (ball x₀ R) (fun _ ↦ 1) v Gv)
    (hGh : MemH1Loc U h Gh) (hout : ∀ y ∈ U \ ball x₀ R, h y = u y)
    (hpyth : ∫⁻ y in ball x₀ R, ENNReal.ofReal (‖Gu y‖ ^ 2) =
      (∫⁻ y in ball x₀ R, ENNReal.ofReal (‖Gh y‖ ^ 2)) +
        ∫⁻ y in ball x₀ R, ENNReal.ofReal (‖Gu y - Gh y‖ ^ 2))
    (hBS : ball x₀ R ⊆ S) :
    ∫⁻ y in ball x₀ R, ENNReal.ofReal (‖Gu y - Gh y‖ ^ 2) ≤ volume ({y | u y = 0} ∩ S) := by
  set B := ball x₀ R with hBdef
  have hBU : B ⊆ U := ball_subset_closedBall.trans hB
  have hle := hm h Gh hGh (by
    rw [ae_restrict_iff' (hU.measurableSet.diff measurableSet_ball)]
    exact ae_of_all _ fun y hy ↦ hout y hy) (ae_of_all _ fun _ ↦ mem_univ _)
  have hGuB : MemLp Gu 2 (volume.restrict B) :=
    (hGu.2 _ hB (isCompact_closedBall x₀ R)).2.mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)
  have hGhB : MemLp Gh 2 (volume.restrict B) :=
    (hGh.2 _ hB (isCompact_closedBall x₀ R)).2.mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)
  rw [energyJ_eq_add _ _ hGuB.aestronglyMeasurable,
    energyJ_eq_add _ _ hGhB.aestronglyMeasurable, hpyth] at hle
  -- the positivity terms
  have hPopen : IsOpen (posSet u B) := isOpen_posSet isOpen_ball (hc.mono hBU)
  have hPsub : posSet u B ⊆ B := fun y hy ↦ hy.1
  have hPu : ∫⁻ y in B, ENNReal.ofReal ((fun _ ↦ (1 : ℝ)) y ^ 2 * (posSet u B).indicator 1 y) =
      volume (posSet u B) := by
    have : ∀ y, ENNReal.ofReal ((fun _ ↦ (1 : ℝ)) y ^ 2 * (posSet u B).indicator 1 y) =
        (posSet u B).indicator 1 y := fun y ↦ by
      by_cases hy : y ∈ posSet u B <;> simp [hy]
    simp_rw [this]
    rw [lintegral_indicator_one hPopen.measurableSet, Measure.restrict_apply hPopen.measurableSet,
      inter_eq_left.2 hPsub]
  have hPh : ∫⁻ y in B, ENNReal.ofReal ((fun _ ↦ (1 : ℝ)) y ^ 2 * (posSet h B).indicator 1 y) ≤
      volume B := by
    calc _ ≤ ∫⁻ _ in B, (1 : ℝ≥0∞) := lintegral_mono fun y ↦ by
            by_cases hy : y ∈ posSet h B <;> simp [hy]
      _ = volume B := by rw [setLIntegral_const, one_mul]
  rw [hPu] at hle
  have hDh : ∫⁻ y in B, ENNReal.ofReal (‖Gh y‖ ^ 2) ≠ ⊤ := by
    rw [lintegral_norm_sq_eq_ofReal hGhB]; exact ENNReal.ofReal_ne_top
  have h1 : (∫⁻ y in B, ENNReal.ofReal (‖Gu y - Gh y‖ ^ 2)) + volume (posSet u B) ≤ volume B := by
    have := hle.trans (add_le_add_right hPh _)
    rw [add_assoc] at this
    exact (ENNReal.add_le_add_iff_left hDh).1 this
  -- `B ⊆ {u > 0} ∪ ({u = 0} ∩ S)`
  have h2 : volume B ≤ volume (posSet u B) + volume ({y | u y = 0} ∩ S) := by
    refine (measure_mono fun y hy ↦ ?_).trans (measure_union_le _ _)
    rcases (hnn y (hBU hy)).lt_or_eq with hpos | hzero
    · exact Or.inl ⟨hy, hpos⟩
    · exact Or.inr ⟨hzero.symm, hBS hy⟩
  have hPfin : volume (posSet u B) ≠ ⊤ :=
    ((measure_mono hPsub).trans_lt measure_ball_lt_top).ne
  have := h1.trans h2
  rw [add_comm (volume (posSet u B))] at this
  exact (ENNReal.add_le_add_iff_right hPfin).1 this

/-- **Density of the zero phase** (Alt–Caffarelli, Lemma 3.7 type). For `2 ≤ d` there is
`c = c(d) > 0` such that: if `u ≥ 0` is a continuous local minimizer (`Q ≡ 1`) in the open set
`U`, `x ∈ freeBoundary u U` and `B̄_{2r}(x) ⊆ U`, then `|{u = 0} ∩ B_r(x)| ≥ c rᵈ`. -/
theorem exists_volume_zero_inter_ball_ge (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (U : Set (E d)) (u : E d → ℝ) (x : E d) (r : ℝ), IsOpen U →
      ContinuousOn u U → (∀ y ∈ U, 0 ≤ u y) → IsLocalEnergyMinimizer U (fun _ ↦ 1) u →
      x ∈ freeBoundary u U → 0 < r → closedBall x (2 * r) ⊆ U →
      ENNReal.ofReal (c * r ^ d) ≤ volume ({y | u y = 0} ∩ ball x r) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨CL, hCL, hLipThm⟩ := IsLocalEnergyMinimizer.lipschitzOnWith_of_eq_zero (d := d) hd1
  obtain ⟨CP, hCP, hPoinc⟩ := poincare_annulus_zero_outer d
  set L := max CL 1 with hLdef
  have hL1 : 1 ≤ L := le_max_right _ _
  have hL0 : 0 < L := by linarith
  set cn := ndConst d with hcn
  have hcn0 : 0 < cn := ndConst_pos hd
  have hcn1 : cn ≤ 1 := ndConst_le_one hd
  set ω := volume.real (ball (0 : E d) 1) with hω
  have hω0 : 0 < ω := by
    rw [hω, measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set θ := cn * (cn / (4 * L)) ^ d / 160 with hθ
  have hθ0 : 0 < θ := by positivity
  set κ₀ := min (1 / 10 : ℝ) (θ / (2 * L)) with hκ₀
  have hκ₀0 : 0 < κ₀ := lt_min (by norm_num) (by positivity)
  set K := θ ^ 2 * κ₀ ^ d * ω / 4 with hK
  refine ⟨K * 16 / (CP + 1), by positivity, ?_⟩
  intro U u x r hU hc hnn hmin hx hr hB
  have hx0 : u x = 0 := eq_zero_of_mem_freeBoundary hU hc hnn hx
  obtain ⟨hLipB, -⟩ := hLipThm U u x r hU hc hnn hmin hr hx0 hB
  have hLip : ∀ y ∈ ball x (r / 2), ∀ z ∈ ball x (r / 2), |u z - u y| ≤ L * dist z y := by
    intro y hy z hz
    have := hLipB.dist_le_mul z hz y hy
    rw [Real.dist_eq, Real.coe_toNNReal _ hCL] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  have hxr : x ∈ ball x (r / 2) := mem_ball_self (by positivity)
  -- geometry
  set e : E d := EuclideanSpace.single (⟨0, hd1⟩ : Fin d) (1 : ℝ) with he
  have he1 : ‖e‖ = 1 := by simp [he]
  set R := r / 2 with hRdef
  have hR : 0 < R := by positivity
  set x₀ := x + (3 * r / 8) • e with hx₀
  have hxx₀ : dist x x₀ = 3 * r / 8 := by
    rw [hx₀, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, he1, mul_one,
      Real.norm_of_nonneg (by positivity)]
  set ρ := r / 10 with hρdef
  have hρ : 0 < ρ := by positivity
  have hB₀ : closedBall x₀ R ⊆ U := fun z hz ↦ hB (by
    rw [mem_closedBall] at hz ⊢
    linarith [dist_triangle z x₀ x, dist_comm x x₀])
  have hB₀x : ball x₀ R ⊆ ball x r := fun z hz ↦ by
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z x₀ x, dist_comm x x₀]
  have hρB₀ : closedBall x ρ ⊆ ball x₀ R := fun z hz ↦ by
    rw [mem_closedBall] at hz
    rw [mem_ball]
    linarith [dist_triangle z x x₀]
  have hρann : ball x ρ ⊆ ball x₀ R \ ball x₀ (R / 2) := fun z hz ↦ by
    refine ⟨hρB₀ (ball_subset_closedBall hz), fun hz' ↦ ?_⟩
    rw [mem_ball] at hz hz'
    linarith [dist_triangle x z x₀, dist_comm x z]
  have hρhalf : ball x ρ ⊆ ball x (r / 2) := ball_subset_ball (by linarith)
  -- harmonic replacement
  obtain ⟨Gu, hGu, hm⟩ := hmin
  obtain ⟨h, Gh, hGh, hout, hharm, hpyth⟩ :=
    exists_harmonicReplacement hd1 hU hGu hnn hR hB₀
  have hZ := dirichlet_sub_le_volume_zero hU hc hnn hGu hB₀ (hm x₀ R hR hB₀).2.2.2 hGh hout
    hpyth hB₀x
  -- Poincaré on the annulus
  have hP := hPoinc U (fun y ↦ u y - h y) (fun y ↦ Gu y - Gh y) x₀ R (R / 2) hU (hGu.sub hGh)
    hR hB₀ le_rfl (by linarith) (by
      rw [ae_restrict_iff' (hU.measurableSet.diff measurableSet_ball)]
      exact ae_of_all _ fun y hy ↦ by simp [hout y hy])
  -- the mass of `u` in `B_ρ(x)`
  set σ := r / 20 with hσdef
  have hσ : 0 < σ := by positivity
  obtain ⟨y, hy, huy⟩ := nondegenerate_of_isLocalEnergyMinimizer hd hU hc hnn ⟨Gu, hGu, hm⟩ x
    (frontier_subset_closure hx.1) σ hσ ((closedBall_subset_closedBall (by linarith)).trans hB)
  set δ := cn * σ / (2 * L) with hδdef
  have hδ : 0 < δ := by positivity
  have hδσ : δ ≤ σ / 2 := by
    rw [hδdef, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hyx : dist y x ≤ σ := mem_closedBall.1 hy
  have hδρ : ball y δ ⊆ ball x ρ := fun z hz ↦ by
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z y x]
  have hyhalf : y ∈ ball x (r / 2) := mem_ball.2 (by linarith)
  have hulow : ∀ z ∈ ball y δ, cn * σ / 2 ≤ u z := by
    intro z hz
    have h1 := hLip y hyhalf z (hρhalf (hδρ hz))
    have h2 : L * dist z y ≤ L * δ := mul_le_mul_of_nonneg_left (mem_ball.1 hz).le hL0.le
    have h3 : L * δ = cn * σ / 2 := by rw [hδdef]; field_simp
    linarith [(abs_le.1 h1).1]
  have hρU : closedBall x ρ ⊆ U := hρB₀.trans (ball_subset_closedBall.trans hB₀)
  have huρ : IntegrableOn u (ball x ρ) :=
    ((hc.mono hρU).integrableOn_compact (isCompact_closedBall x ρ)).mono_set
      ball_subset_closedBall
  have hmass₁ : cn * σ / 2 * volume.real (ball y δ) ≤ ∫ z in ball x ρ, u z := by
    calc cn * σ / 2 * volume.real (ball y δ) = ∫ _ in ball y δ, cn * σ / 2 := by
          rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, mul_comm]
      _ ≤ ∫ z in ball y δ, u z :=
          setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) (huρ.mono_set hδρ)
            measurableSet_ball hulow
      _ ≤ ∫ z in ball x ρ, u z :=
          setIntegral_mono_set huρ ((ae_restrict_iff' measurableSet_ball).2
            (ae_of_all _ fun z hz ↦ hnn z (hρU (ball_subset_closedBall hz))))
            (ae_of_all _ hδρ)
  set a := θ * r with ha
  have ha0 : 0 < a := by positivity
  have hmass : 2 * a * volume.real (ball x ρ) ≤ ∫ z in ball x ρ, u z := by
    refine le_trans ?_ hmass₁
    rw [volume_real_ball_eq hd1 x hρ.le, volume_real_ball_eq hd1 y hδ.le]
    have hδeq : δ = cn / (4 * L) * ρ := by rw [hδdef, hσdef, hρdef]; field_simp; ring
    rw [hδeq, mul_pow, ha, hθ, hσdef, hρdef]
    have hpos : 0 ≤ cn * r * ((cn / (4 * L)) ^ d * (r / 10) ^ d * ω) := by positivity
    nlinarith
  have hw := le_integral_sq_sub_of_harmonic hρ ha0 hL0 (hc.mono hρU)
    (hharm.mono hρB₀) (fun z hz ↦ by
      have := hLip x hxr z (hρhalf hz)
      rw [hx0, sub_zero] at this
      exact (le_abs_self _).trans this) hmass
  have hκ : min ρ (a / (2 * L)) = κ₀ * r := by
    rw [hκ₀, min_mul_of_nonneg _ _ hr.le, hρdef, ha]
    congr 1 <;> ring
  rw [hκ, volume_real_ball_eq hd1 x (by positivity)] at hw
  -- assemble
  have hwint : IntegrableOn (fun z ↦ (u z - h z) ^ 2) (ball x ρ) :=
    ((((hc.mono hρU).sub ((hharm.mono hρB₀).contDiffOn.continuousOn)).pow 2).integrableOn_compact
      (isCompact_closedBall x ρ)).mono_set ball_subset_closedBall
  have hchain : ENNReal.ofReal (K * r ^ (d + 2)) ≤
      ENNReal.ofReal ((CP + 1) * r ^ 2 / 16) * volume ({y | u y = 0} ∩ ball x r) := by
    calc ENNReal.ofReal (K * r ^ (d + 2))
        ≤ ENNReal.ofReal (∫ z in ball x ρ, (u z - h z) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hw)
          rw [hK, mul_pow]; ring
      _ = ∫⁻ z in ball x ρ, ENNReal.ofReal ((u z - h z) ^ 2) :=
          ofReal_integral_eq_lintegral_ofReal hwint (ae_of_all _ fun _ ↦ sq_nonneg _)
      _ ≤ ∫⁻ z in ball x₀ R \ ball x₀ (R / 2), ENNReal.ofReal ((u z - h z) ^ 2) :=
          lintegral_mono_set hρann
      _ ≤ ENNReal.ofReal (CP * (R - R / 2) ^ 2) *
            ∫⁻ z in ball x₀ R \ ball x₀ (R / 2), ENNReal.ofReal (‖Gu z - Gh z‖ ^ 2) := hP
      _ ≤ ENNReal.ofReal ((CP + 1) * r ^ 2 / 16) *
            ∫⁻ z in ball x₀ R, ENNReal.ofReal (‖Gu z - Gh z‖ ^ 2) := by
          gcongr
          · rw [hRdef]; nlinarith [sq_nonneg r]
          · exact sdiff_subset
      _ ≤ _ := by gcongr
  have hM0 : ENNReal.ofReal ((CP + 1) * r ^ 2 / 16) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  refine (ENNReal.mul_le_mul_iff_right hM0 ENNReal.ofReal_ne_top).1 ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine le_trans (le_of_eq ?_) hchain
  congr 1
  field_simp
  ring

end EllipticBernoulli
