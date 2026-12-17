/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Basic.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import EllipticBernoulli.Regularity.InteriorFree
import EllipticBernoulli.Regularity.InteriorObstacle
import EllipticBernoulli.Regularity.ObstacleBoundary
import EllipticBernoulli.Sobolev.SobolevOne
import EllipticBernoulli.Regularity.Representative
import EllipticBernoulli.Variational.Existence
import EllipticBernoulli.Variational.Continuity
import EllipticBernoulli.Variational.EnergyMinimizer
import EllipticBernoulli.Sobolev.Energy
import EllipticBernoulli.Sobolev.Lattice
import EllipticBernoulli.Sobolev.Lipschitz
import EllipticBernoulli.Sobolev.L2Inner
import EllipticBernoulli.Sobolev.Uniqueness
import EllipticBernoulli.Harmonic.Basic
import EllipticBernoulli.Harmonic.WeylWeakGradient
import EllipticBernoulli.QuantChart.Restrict

/-!
# Harmonic replacement on a ball

Let `u ∈ H¹_loc(U)`, `u ≥ 0` on `U`, and `B̄_R(x₀) ⊆ U`. The Dirichlet minimizer `h` on
`B = B_R(x₀)` with `h = u` off `B` (`exists_localMinimizer_ball` with `Q = 0`) has a
representative which is harmonic in `B`, and the Dirichlet energies satisfy the Pythagoras identity
`∫_B |∇u|² = ∫_B |∇h|² + ∫_B |∇(u − h)|²` (`exists_harmonicReplacement`).

The steps are:
* `integral_inner_eq_zero_of_forall_le`: the first variation of the Dirichlet energy;
* the positive part of the Dirichlet minimizer is again a minimizer, so `h ≥ 0`;
* minimality on `B` implies minimality on every ball `B̄_s(y) ⊆ B`;
* De Giorgi (`essOscVanishes_of_free`, proof repeated with minimality only on balls inside `B`)
  and the `ballLimit` representative give a representative continuous on `B`;
* Weyl's lemma (`harmonic_of_hasWeakGradient`) makes it harmonic in `B`.

Dimension: `1 ≤ d`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped ContDiff ENNReal NNReal Gradient

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-! ### The first variation of the Dirichlet energy -/

/-- `∫⁻ ‖A‖²` as the real integral, for `A ∈ L²`. -/
theorem lintegral_norm_sq_eq_ofReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : X → E d} (hA : MemLp A 2 μ) :
    ∫⁻ x, ENNReal.ofReal (‖A x‖ ^ 2) ∂μ = ENNReal.ofReal (∫ x, ‖A x‖ ^ 2 ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal hA.norm.integrable_sq
    (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm

/-- **First variation.** If `∫ ‖A‖² ≤ ∫ ‖A + t V‖²` for every `t ∈ ℝ`, with `A, V ∈ L²`, then
`∫ ⟪A, V⟫ = 0`. -/
theorem integral_inner_eq_zero_of_forall_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A V : X → E d} (hA : MemLp A 2 μ) (hV : MemLp V 2 μ)
    (h : ∀ t : ℝ, ∫⁻ x, ENNReal.ofReal (‖A x‖ ^ 2) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (‖A x + t • V x‖ ^ 2) ∂μ) :
    ∫ x, inner ℝ (A x) (V x) ∂μ = 0 := by
  set a := ∫ x, inner ℝ (A x) (V x) ∂μ
  set K := ∫ x, ‖V x‖ ^ 2 ∂μ
  have hK : 0 ≤ K := integral_nonneg fun _ ↦ sq_nonneg _
  have hIA := hA.norm.integrable_sq
  have hIV := hV.norm.integrable_sq
  have hIAV := integrable_inner_of_memLp hA hV
  have key : ∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * K := by
    intro t
    have ht := h t
    rw [lintegral_norm_sq_eq_ofReal hA,
      lintegral_norm_sq_eq_ofReal (A := fun x ↦ A x + t • V x) (hA.add (hV.const_smul t)),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)] at ht
    have hexp : ∀ x, ‖A x + t • V x‖ ^ 2 =
        ‖A x‖ ^ 2 + (2 * t) * inner ℝ (A x) (V x) + t ^ 2 * ‖V x‖ ^ 2 := by
      intro x
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [hexp] at ht
    have hsplit : ∫ x, ‖A x‖ ^ 2 + 2 * t * inner ℝ (A x) (V x) + t ^ 2 * ‖V x‖ ^ 2 ∂μ =
        ∫ x, ‖A x‖ ^ 2 ∂μ + 2 * t * a + t ^ 2 * K := by
      rw [integral_add, integral_add, integral_const_mul, integral_const_mul]
      · exact hIA
      · exact hIAV.const_mul _
      · exact hIA.add (hIAV.const_mul _)
      · exact hIV.const_mul _
    rw [hsplit] at ht
    linarith
  have h1 := key (-a / (K + 1))
  have hK1 : 0 < K + 1 := by linarith
  have h2 : 0 ≤ -a ^ 2 * (K + 2) / (K + 1) ^ 2 := by
    have : 2 * (-a / (K + 1)) * a + (-a / (K + 1)) ^ 2 * K = -a ^ 2 * (K + 2) / (K + 1) ^ 2 := by
      field_simp
      ring
    linarith
  have h3 : a ^ 2 * (K + 2) ≤ 0 := by
    have := div_nonneg_iff.1 h2
    rcases this with ⟨h, -⟩ | ⟨-, h⟩
    · linarith
    · nlinarith [sq_nonneg (K + 1), pow_pos hK1 2]
  have : a ^ 2 ≤ 0 := by nlinarith [sq_nonneg a]
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg a))

/-! ### Dirichlet energy and minimality on sub-balls -/

/-- With `Q = 0`, `energyJ` is the Dirichlet energy. -/
theorem energyJ_zero (V : Set (E d)) (f : E d → ℝ) (G : E d → E d) :
    energyJ V (fun _ ↦ 0) f G = ∫⁻ x in V, ENNReal.ofReal (‖G x‖ ^ 2) := by
  unfold energyJ
  simp

/-- `H¹_loc` is closed under multiplication by constants. -/
theorem MemH1Loc.const_mul {U : Set (E d)} {f : E d → ℝ} {G : E d → E d}
    (hf : MemH1Loc U f G) (c : ℝ) : MemH1Loc U (fun x ↦ c * f x) (fun x ↦ c • G x) :=
  ⟨hf.1.const_smul c, fun K hK hKc ↦
    ⟨(hf.2 K hK hKc).1.const_mul c, (hf.2 K hK hKc).2.const_smul c⟩⟩

/-- **Minimality on sub-balls.** A Dirichlet minimizer on `B = B_R(x₀)` minimizes the Dirichlet
energy on every ball `B̄_s(y) ⊆ B`, among competitors agreeing with it off `B_s(y)`. -/
private theorem dirichlet_le_of_subBall (hd : 1 ≤ d) {U : Set (E d)} {h u : E d → ℝ}
    {Gh : E d → E d} (hU : IsOpen U) (hh : MemH1Loc U h Gh) {x₀ : E d} {R : ℝ}
    (hB : closedBall x₀ R ⊆ U) (hout : ∀ y ∈ U \ ball x₀ R, h y = u y)
    (hmin : ∀ (v : E d → ℝ) (Gv : E d → E d), MemH1Loc U v Gv →
      (∀ᵐ y ∂(volume.restrict (U \ ball x₀ R)), v y = u y) →
      energyJ (ball x₀ R) (fun _ ↦ 0) h Gh ≤ energyJ (ball x₀ R) (fun _ ↦ 0) v Gv)
    (y : E d) (s : ℝ) (hys : closedBall y s ⊆ ball x₀ R)
    (v : E d → ℝ) (Gv : E d → E d) (hv : MemH1Loc U v Gv)
    (hvout : ∀ᵐ z ∂(volume.restrict (U \ ball y s)), v z = h z) :
    energyJ (ball y s) (fun _ ↦ 0) h Gh ≤ energyJ (ball y s) (fun _ ↦ 0) v Gv := by
  have : Nontrivial (E d) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hBU : ball x₀ R ⊆ U := ball_subset_closedBall.trans hB
  have hsub : ball y s ⊆ ball x₀ R := ball_subset_closedBall.trans hys
  -- the competitor agrees with `u` off `B`
  have hvu : ∀ᵐ z ∂(volume.restrict (U \ ball x₀ R)), v z = u z := by
    have h1 := ae_restrict_of_ae_restrict_of_subset (sdiff_subset_sdiff_right hsub) hvout
    rw [ae_restrict_iff' (hU.measurableSet.diff measurableSet_ball)] at h1 ⊢
    filter_upwards [h1] with z hz hzU
    rw [hz hzU, hout z hzU]
  have hle := hmin v Gv hv hvu
  rw [energyJ_split measurableSet_ball measurableSet_ball hsub,
    energyJ_split measurableSet_ball measurableSet_ball hsub] at hle
  -- the two energies agree on `B \ B_s(y)`
  set W := ball x₀ R \ closedBall y s
  have hW : IsOpen W := isOpen_ball.sdiff isClosed_closedBall
  have hWU : W ⊆ U := sdiff_subset.trans hBU
  have hvhW : ∀ᵐ z ∂(volume.restrict W), v z = h z :=
    ae_restrict_of_ae_restrict_of_subset
      (sdiff_subset_sdiff hBU ball_subset_closedBall) hvout
  have hGW := hv.1.ae_eq_of_ae_eq_on hW hWU hh.1 hvhW
  have hsph : ∀ᵐ z ∂(volume : Measure (E d)), z ∉ sphere y s :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume y s)
  have hann : MeasurableSet (ball x₀ R \ ball y s) := measurableSet_ball.diff measurableSet_ball
  have hGann : ∀ᵐ z ∂(volume.restrict (ball x₀ R \ ball y s)), Gh z = Gv z := by
    rw [ae_restrict_iff' hann]
    rw [ae_restrict_iff' hW.measurableSet] at hGW
    filter_upwards [hGW, hsph] with z hz hzs hzann
    refine (hz ⟨hzann.1, fun hzc ↦ ?_⟩).symm
    rcases (mem_closedBall.1 hzc).lt_or_eq with hlt | heq
    · exact hzann.2 (mem_ball.2 hlt)
    · exact hzs (mem_sphere.2 heq)
  have hfann : ∀ᵐ z ∂(volume.restrict (ball x₀ R \ ball y s)), h z = v z :=
    (ae_restrict_of_ae_restrict_of_subset (sdiff_subset_sdiff_left hBU) hvout).mono
      fun _ hz ↦ hz.symm
  rw [energyJ_congr_ae hann hfann hGann] at hle
  have hfin : energyJ (ball x₀ R \ ball y s) (fun _ ↦ 0) v Gv ≠ ⊤ := by
    have hcl : closure (ball x₀ R \ ball y s) ⊆ closedBall x₀ R :=
      (closure_mono sdiff_subset).trans (closure_ball_subset_closedBall)
    exact (energyJ_lt_top hv ((isCompact_closedBall x₀ R).of_isClosed_subset isClosed_closure hcl)
      (hcl.trans hB) (CQ := 0) fun _ _ ↦ by simp).ne
  exact (ENNReal.add_le_add_iff_right hfin).1 hle

/-- `essOscVanishes_of_free` with minimality only on balls inside an open `W ⊆ U` (same proof). -/
private theorem essOscVanishes_of_free_on (hd : 1 ≤ d) {U W : Set (E d)} {Q u : E d → ℝ}
    {Gu : E d → E d} (hU : IsOpen U) (hW : IsOpen W) (hWU : W ⊆ U) {Cq : ℝ} (hCq : 0 ≤ Cq)
    (hQ : ∀ x ∈ U, Q x ^ 2 ≤ Cq) (hGu : MemH1Loc U u Gu) (hu0 : ∀ y ∈ U, 0 ≤ u y)
    (hmin : ∀ (x : E d) (r : ℝ), 0 < r → closedBall x r ⊆ W →
      ∀ (v : E d → ℝ) (Gv : E d → E d), MemH1Loc U v Gv →
      (∀ᵐ y ∂(volume.restrict (U \ ball x r)), v y = u y) →
      energyJ (ball x r) Q u Gu ≤ energyJ (ball x r) Q v Gv)
    {y : E d} (hy : y ∈ W) : EssOscVanishes u y := by
  obtain ⟨CS, hS⟩ := exists_sobolevSupport hd
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW y hy
  set R₁ := ε / 2 with hR₁def
  have hR₁ : 0 < R₁ := by positivity
  have hyW : closedBall y R₁ ⊆ W := (closedBall_subset_ball (by linarith)).trans hεW
  have hyU : closedBall y R₁ ⊆ U := hyW.trans hWU
  obtain ⟨M₀, hM₀⟩ := exists_ae_le_of_isDeGiorgiAt hd hS hU hGu hR₁ hyU
    (isDeGiorgiAt_above_of_free hU hCq hQ hGu hu0 hyU (hmin y R₁ hR₁ hyW) le_rfl)
    caccConst_pos.le le_rfl
  set R₀ := R₁ / 2 with hR₀def
  have hR₀ : 0 < R₀ := by positivity
  have hR₀R₁ : R₀ ≤ R₁ := by linarith
  set n := oscNI d CS caccConst with hn
  set θ : ℝ := 1 / 2 ^ (n + 2) with hθ
  have hp : (0 : ℝ) < 2 ^ (n + 2) := by positivity
  have hθ0 : 0 < θ := by positivity
  have hθ2 : θ ≤ 1 / 2 := by
    rw [hθ, div_le_div_iff₀ hp (by norm_num)]
    simp only [one_mul]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hC₁ : (0 : ℝ) ≤ 128 * Cq := by positivity
  set C : ℝ := 2 ^ n * √(128 * Cq) with hC
  have hC0 : 0 ≤ C := by positivity
  have huU : ∀ x ∈ ball y R₁, x ∈ U := fun x hx ↦ hyU (ball_subset_closedBall hx)
  refine essOscVanishes_of_step hR₀ hθ0 hθ2 hC0 (fun m ↦ 0 ≤ m) (m₀ := 0) (M₀ := M₀)
    le_rfl ?_ ?_
  · filter_upwards [hM₀, (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall
      fun x (hx : x ∈ ball y R₀) ↦ hx)] with x hx1 hx2
    exact ⟨hu0 x (huU x (ball_subset_ball hR₀R₁ hx2)), hx1⟩
  intro R hR hRR₀ m M hm hb
  have hRR₁ : R ≤ R₁ := hRR₀.trans hR₀R₁
  have hmM : m ≤ M := le_of_ae_bounds hR hb
  set k₀ := (m + M) / 2 with hk₀
  have hk₀0 : 0 ≤ k₀ := by rw [hk₀]; linarith
  have hyRW : closedBall y R ⊆ W := (closedBall_subset_closedBall hRR₁).trans hyW
  have hyR : closedBall y R ⊆ U := hyRW.trans hWU
  have hup : IsDeGiorgiAt u Gu y R k₀ caccConst (128 * Cq) ∨
      ∀ᵐ x ∂(volume.restrict (ball y R)), k₀ - 0 ≤ u x :=
    Or.inl (IsDeGiorgiAt.mono_const
      (isDeGiorgiAt_above_of_free hU hCq hQ hGu hu0 hyR (hmin y R hR hyRW) hk₀0) hC₁)
  have hdn : IsDeGiorgiAt (fun x ↦ -u x) (fun x ↦ -Gu x) y R (-k₀) caccConst (128 * Cq) ∨
      ∀ᵐ x ∂(volume.restrict (ball y R)), u x ≤ k₀ + 0 :=
    Or.inl (isDeGiorgiAt_below_of_free hU hCq hQ hGu hyR (hmin y R hR hyRW) _)
  obtain ⟨m', M', hmm', -, hb', hM'⟩ := osc_step_interior hd hS hU hGu hR hyR caccConst_pos.le
    hC₁ le_rfl hmM hb hup hdn
  refine ⟨m', M', hm.trans hmm', hb', ?_⟩
  rw [hθ]
  have : 2 ^ n * √(128 * Cq) * R = C * R := by rw [hC]
  linarith

/-- **Harmonic replacement.** Let `1 ≤ d`, `u ∈ H¹_loc(U)` with weak gradient `Gu`, `u ≥ 0` on the
open set `U`, and `B̄_R(x₀) ⊆ U`. There is `h ∈ H¹_loc(U)` (weak gradient `Gh`) with `h = u` on
`U \ B_R(x₀)`, harmonic in `B_R(x₀)`, such that
`∫_B |Gu|² = ∫_B |Gh|² + ∫_B |Gu − Gh|²` on `B = B_R(x₀)`. -/
theorem exists_harmonicReplacement (hd : 1 ≤ d) {U : Set (E d)} {u : E d → ℝ}
    {Gu : E d → E d} (hU : IsOpen U) (hGu : MemH1Loc U u Gu) (hu0 : ∀ y ∈ U, 0 ≤ u y)
    {x₀ : E d} {R : ℝ} (hR : 0 < R) (hB : closedBall x₀ R ⊆ U) :
    ∃ (h : E d → ℝ) (Gh : E d → E d), MemH1Loc U h Gh ∧ (∀ y ∈ U \ ball x₀ R, h y = u y) ∧
      HarmonicOnNhd h (ball x₀ R) ∧
      ∫⁻ y in ball x₀ R, ENNReal.ofReal (‖Gu y‖ ^ 2) =
        (∫⁻ y in ball x₀ R, ENNReal.ofReal (‖Gh y‖ ^ 2)) +
          ∫⁻ y in ball x₀ R, ENNReal.ofReal (‖Gu y - Gh y‖ ^ 2) := by
  classical
  set B := ball x₀ R with hBdef
  have hBU : B ⊆ U := ball_subset_closedBall.trans hB
  -- the Dirichlet minimizer and its positive part
  obtain ⟨h₀, G₀, hm₀⟩ := exists_localMinimizer_ball (Q := fun _ ↦ (0 : ℝ)) hU
    continuousOn_const ⟨0, fun _ _ ↦ by simp⟩ hGu hR hB
  set h₁ : E d → ℝ := fun y ↦ max (h₀ y) 0 with hh₁
  set G₁ : E d → E d := {y | 0 < h₀ y}.indicator G₀ with hG₁def
  have hG₁ : MemH1Loc U h₁ G₁ := memH1Loc_posPart hU hm₀.1
  have hout₁ : ∀ y ∈ U \ B, h₁ y = u y := fun y hy ↦ by
    simp only [hh₁, hm₀.2.1 y hy, max_eq_left (hu0 y hy.1)]
  have hmin₁ : ∀ (v : E d → ℝ) (Gv : E d → E d), MemH1Loc U v Gv →
      (∀ᵐ y ∂(volume.restrict (U \ B)), v y = u y) →
      energyJ B (fun _ ↦ 0) h₁ G₁ ≤ energyJ B (fun _ ↦ 0) v Gv := fun v Gv hv hvo ↦
    (energyJ_posPart_le _ _ _ _).trans (hm₀.2.2.2 v Gv hv hvo (ae_of_all _ fun _ ↦ mem_univ _))
  -- continuity in `B`
  have hosc : ∀ y ∈ B, EssOscVanishes h₁ y := fun y hy ↦
    essOscVanishes_of_free_on hd hU isOpen_ball hBU le_rfl (Q := fun _ ↦ 0) (fun _ _ ↦ by simp)
      hG₁ (fun y _ ↦ le_max_right _ _)
      (fun z s _ hzs v Gv hv hvo ↦ dirichlet_le_of_subBall hd hU hG₁ hB hout₁ hmin₁ z s hzs v Gv
        hv hvo) hy
  have hint : IntegrableOn h₁ B := integrableOn_ball_of_memH1Loc hG₁ hB
  set h₂ : E d → ℝ := fun y ↦ if y ∈ B then ballLimit h₁ y else h₁ y with hh₂
  have hae₂ : ∀ᵐ y ∂volume.restrict U, h₂ y = h₁ y := by
    have h1 := (ae_restrict_iff' measurableSet_ball).1 (ballLimit_ae_eq isOpen_ball hint)
    rw [ae_restrict_iff' hU.measurableSet]
    filter_upwards [h1] with y hy _
    by_cases hyB : y ∈ B
    · simp only [hh₂, hyB, ↓reduceIte]; exact hy hyB
    · simp only [hh₂, hyB, ↓reduceIte]
  have hc₂ : ContinuousOn h₂ B :=
    (continuousOn_ballLimit isOpen_ball hint hosc).congr fun y hy ↦ by
      simp only [hh₂, show y ∈ B from hy, ↓reduceIte]
  have hG₂ : MemH1Loc U h₂ G₁ := hG₁.congr_ae hae₂
  have hout₂ : ∀ y ∈ U \ B, h₂ y = u y := fun y hy ↦ by
    simp only [hh₂, hy.2, ↓reduceIte]; exact hout₁ y hy
  have hJ₂ : energyJ B (fun _ ↦ 0) h₂ G₁ = energyJ B (fun _ ↦ 0) h₁ G₁ :=
    energyJ_congr_ae measurableSet_ball (ae_restrict_of_ae_restrict_of_subset hBU hae₂)
      (ae_of_all _ fun _ ↦ rfl)
  have hmin₂ : ∀ (v : E d → ℝ) (Gv : E d → E d), MemH1Loc U v Gv →
      (∀ᵐ y ∂(volume.restrict (U \ B)), v y = u y) →
      ∫⁻ y in B, ENNReal.ofReal (‖G₁ y‖ ^ 2) ≤ ∫⁻ y in B, ENNReal.ofReal (‖Gv y‖ ^ 2) := by
    intro v Gv hv hvo
    have h1 := hmin₁ v Gv hv hvo
    rw [← hJ₂, energyJ_zero, energyJ_zero] at h1
    exact h1
  have hG₁B : MemLp G₁ 2 (volume.restrict B) :=
    (hG₁.2 _ hB (isCompact_closedBall x₀ R)).2.mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)
  have hGuB : MemLp Gu 2 (volume.restrict B) :=
    (hGu.2 _ hB (isCompact_closedBall x₀ R)).2.mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)
  -- weak harmonicity and Weyl's lemma
  have hweak : ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      ∫ x in B, inner ℝ (G₁ x) (∇ φ x) = 0 := by
    intro φ hφ hφc hφB
    have hφH : MemH1Loc U φ (∇ φ) := memH1Loc_gradient_of_contDiff hU (hφ.of_le (by simp))
    have hφL : MemLp (∇ φ) 2 (volume.restrict B) :=
      (hφH.2 _ hB (isCompact_closedBall x₀ R)).2.mono_measure
        (Measure.restrict_mono ball_subset_closedBall le_rfl)
    refine integral_inner_eq_zero_of_forall_le hG₁B hφL fun t ↦ ?_
    refine hmin₂ _ _ (hG₂.add (hφH.const_mul t)) ?_
    rw [ae_restrict_iff' (hU.measurableSet.diff measurableSet_ball)]
    refine ae_of_all _ fun y hy ↦ ?_
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy.2 (hφB h), mul_zero, add_zero, hout₂ y hy]
  have hharm : HarmonicOnNhd h₂ B := by
    obtain ⟨hcd, hΔ⟩ := harmonic_of_hasWeakGradient isOpen_ball hc₂
      (HasWeakGradient.mono_set hBU hG₂.1) hweak
    exact (harmonicOnNhd_iff_contDiffOn_laplacian_eq_zero isOpen_ball).2
      ⟨hcd.of_le (by simp), hΔ⟩
  -- Pythagoras
  have hVB : MemLp (fun y ↦ Gu y - G₁ y) 2 (volume.restrict B) := hGuB.sub hG₁B
  have horth : ∫ x in B, inner ℝ (G₁ x) (Gu x - G₁ x) = 0 := by
    refine integral_inner_eq_zero_of_forall_le hG₁B hVB fun t ↦ ?_
    refine hmin₂ _ _ (hG₂.add ((hGu.sub hG₂).const_mul t)) ?_
    rw [ae_restrict_iff' (hU.measurableSet.diff measurableSet_ball)]
    refine ae_of_all _ fun y hy ↦ ?_
    simp only [hout₂ y hy, sub_self, mul_zero, add_zero]
  refine ⟨h₂, G₁, hG₂, hout₂, hharm, ?_⟩
  rw [lintegral_norm_sq_eq_ofReal hGuB, lintegral_norm_sq_eq_ofReal hG₁B,
    lintegral_norm_sq_eq_ofReal hVB, ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)]
  congr 1
  have hexp : ∀ x, ‖Gu x‖ ^ 2 =
      ‖G₁ x‖ ^ 2 + 2 * inner ℝ (G₁ x) (Gu x - G₁ x) + ‖Gu x - G₁ x‖ ^ 2 := by
    intro x
    have := norm_add_sq_real (G₁ x) (Gu x - G₁ x)
    rw [add_sub_cancel] at this
    exact this
  simp_rw [hexp]
  have hI1 := hG₁B.norm.integrable_sq
  have hI2 := (integrable_inner_of_memLp hG₁B hVB).const_mul 2
  have hI3 := hVB.norm.integrable_sq
  rw [integral_add, integral_add, integral_const_mul, horth]
  · ring
  · exact hI1
  · exact hI2
  · exact hI1.add hI2
  · exact hI3

end EllipticBernoulli
