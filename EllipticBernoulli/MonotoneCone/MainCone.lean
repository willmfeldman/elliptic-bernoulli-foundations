/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Statements.MonotoneCone
import EllipticBernoulli.MonotoneCone.Graph
import EllipticBernoulli.MonotoneCone.GradientBound
import EllipticBernoulli.MonotoneCone.MainLocal
import EllipticBernoulli.MonotoneCone.LipschitzCone
import EllipticBernoulli.Singular.Regular.Basic
import EllipticBernoulli.Flatness.TestCalculus
import EllipticBernoulli.Flatness.Barriers
import EllipticBernoulli.QuantChart.Restrict
import EllipticBernoulli.Viscosity.Basic

/-!
# Monotone one-homogeneous minimizers are half-plane solutions

`monotoneConeFlat : MonotoneConeFlatStatement`: a one-homogeneous global minimizer `U ≥ 0` of
`J(v; B) = ∫_B |∇v|² + 1_{v>0}`, non-decreasing along a unit vector `e`, with `U e > 0` and
`-e ∉ closure {U > 0}`, is a half-plane solution `(x · ν)₊`, and the origin is a regular
free-boundary point.

## Proof

* By homogeneity, `U > 0` on a cone around `e` and `U = 0` on a cone around `-e`; so in the
  cylinder `C = cylinder e 1 (κ + 2)` the free boundary lies in `cylinder e 1 (κ + 1)`, and it
  contains the origin.
* The graph property (De Silva (2009), Theorem 6.3, `monotoneGraph`) writes `{U > 0} ∩ C` as the
  strict supergraph of a function `φ` constant along `e`, and the gradient bound (De Silva–Jerison
  (2011), Theorem 1.3, `deSilvaJerisonLipschitz`) makes `φ` `M`-Lipschitz on
  `cylinder e (1/2) (κ + 2)`.
* By homogeneity, `{U > 0}` is invariant under translations by the open convex cone
  `Γ = {a : M |a - (a · e) e| < a · e} ∋ e` (rescale `x` and `x + a` into the half cylinder).
* The classification of Lipschitz cones (`exists_flat_inner_pos`) gives `U = (x · ν)₊`, and the
  chart `F = ⟪·, ν⟫` makes the origin regular.

## References

* D. De Silva, *Existence and regularity of monotone solutions to a free boundary problem*, Amer. J.
  Math. 131 (2009), no. 2, 351–378.
* D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
  (2011), no. 4, 538–555.
-/

open Set Filter Topology Metric InnerProductSpace
open scoped ContDiff Gradient Laplacian RealInnerProductSpace

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-! ### Auxiliary lemmas -/

/-- If `U 0 = 0` and `U > 0` on the open ray `{t v : t > 0}`, the origin is a free-boundary point
of `U` in every open set containing it. -/
theorem zero_mem_freeBoundary_of_pos_smul {U : E d → ℝ} {S : Set (E d)} {v : E d}
    (hS : IsOpen S) (h0 : (0 : E d) ∈ S) (hU0 : U 0 = 0)
    (hpos : ∀ t : ℝ, 0 < t → 0 < U (t • v)) : (0 : E d) ∈ freeBoundary U S := by
  have ht : Tendsto (fun t : ℝ ↦ t • v) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine ⟨⟨mem_closure_of_tendsto ht ?_, fun h ↦ ?_⟩, h0⟩
  · filter_upwards [ht (hS.mem_nhds h0), self_mem_nhdsWithin] with t h1 h2
    exact ⟨h1, hpos t h2⟩
  · have := (interior_subset h).2
    rw [hU0] at this
    exact lt_irrefl _ this

/-- The horizontal part of `t⁻¹ x` relative to the vertical point `(t⁻¹ ⟪x, e⟫) e`. -/
private theorem norm_inv_smul_sub (x e : E d) {t : ℝ} (ht : 0 < t) :
    ‖t⁻¹ • x - (t⁻¹ * inner ℝ x e) • e‖ = t⁻¹ * ‖x - inner ℝ x e • e‖ := by
  rw [← smul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]

/-! ### The theorem -/

/-- **Monotone one-homogeneous minimizers are half-plane solutions** (a consequence of De
Silva–Jerison (2011), Theorem 1.1, with the classification of Lipschitz cones). -/
theorem monotoneConeFlat : MonotoneConeFlatStatement := by
  intro d hd U e hc hnn hmin hhom he hmono hUe hcl
  have hU0 : U 0 = 0 := by
    have := hhom 2 two_pos 0
    rw [smul_zero] at this
    linarith
  have hpose : ∀ t : ℝ, 0 < t → 0 < U (t • e) := fun t ht ↦ by
    rw [hhom t ht]; exact mul_pos ht hUe
  -- `U > 0` near `e`, `U = 0` near `-e`
  obtain ⟨δ₁, hδ₁, hδ₁U⟩ := Metric.eventually_nhds_iff.1
    (hc.continuousAt.eventually (lt_mem_nhds hUe))
  obtain ⟨δ₂, hδ₂, hδ₂U⟩ : ∃ δ₂ > 0, ∀ y, dist y (-e) < δ₂ → U y = 0 := by
    have h := hcl
    rw [Metric.mem_closure_iff] at h
    push Not at h
    obtain ⟨δ₂, hδ₂, hb⟩ := h
    refine ⟨δ₂, hδ₂, fun y hy ↦ le_antisymm ?_ (hnn y)⟩
    by_contra hy'
    push Not at hy'
    have := hb y hy'
    rw [dist_comm] at hy
    linarith
  set δ := min δ₁ δ₂ with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ hδ₂
  set κ := δ⁻¹ with hκ
  have hκ0 : 0 < κ := inv_pos.2 hδ0
  -- top and bottom of the unit cylinder
  have htop : ∀ x : E d, ‖x - inner ℝ x e • e‖ < 1 → κ ≤ inner ℝ x e → 0 < U x := by
    intro x hx hxκ
    set t := inner ℝ x e with ht
    have ht0 : 0 < t := hκ0.trans_le hxκ
    have hxt : x = t • (t⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    have hdist : dist (t⁻¹ • x) e < δ₁ := by
      rw [dist_eq_norm]
      have h := norm_inv_smul_sub x e ht0
      rw [← ht, inv_mul_cancel₀ ht0.ne', one_smul] at h
      rw [h]
      calc t⁻¹ * ‖x - t • e‖ < t⁻¹ * 1 := mul_lt_mul_of_pos_left hx (inv_pos.2 ht0)
        _ ≤ κ⁻¹ := by rw [mul_one]; exact inv_anti₀ hκ0 hxκ
        _ = δ := by rw [hκ, inv_inv]
        _ ≤ δ₁ := min_le_left _ _
    rw [hxt, hhom t ht0]
    exact mul_pos ht0 (hδ₁U hdist)
  have hbot : ∀ x : E d, ‖x - inner ℝ x e • e‖ < 1 → inner ℝ x e ≤ -κ → U x = 0 := by
    intro x hx hxκ
    set t := -inner ℝ x e with ht
    have htκ : κ ≤ t := by rw [ht]; linarith
    have ht0 : 0 < t := hκ0.trans_le htκ
    have hxt : x = t • (t⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    have hdist : dist (t⁻¹ • x) (-e) < δ₂ := by
      rw [dist_eq_norm, sub_neg_eq_add]
      have h := norm_inv_smul_sub x e ht0
      have hm : t⁻¹ * inner ℝ x e = -1 := by
        rw [show inner ℝ x e = -t by rw [ht, neg_neg], mul_neg, inv_mul_cancel₀ ht0.ne']
      rw [hm, neg_one_smul, sub_neg_eq_add] at h
      rw [h]
      calc t⁻¹ * ‖x - inner ℝ x e • e‖ < t⁻¹ * 1 := mul_lt_mul_of_pos_left hx (inv_pos.2 ht0)
        _ ≤ κ⁻¹ := by rw [mul_one]; exact inv_anti₀ hκ0 htκ
        _ = δ := by rw [hκ, inv_inv]
        _ ≤ δ₂ := min_le_right _ _
    rw [hxt, hhom t ht0, hδ₂U _ hdist, mul_zero]
  -- the cylinder
  set L := κ + 2 with hL
  set C := cylinder e 1 L with hCdef
  have hCo : IsOpen C := isOpen_cylinder e 1 L
  have h0C : (0 : E d) ∈ C := ⟨by simp, by simp only [inner_zero_left, abs_zero]; linarith⟩
  have hminC : IsLocalEnergyMinimizer C (fun _ ↦ 1) U :=
    hmin.mono isOpen_univ hCo (subset_univ _)
  have hmonoC : ∀ x ∈ C, ∀ s : ℝ, 0 ≤ s → x + s • e ∈ C → U x ≤ U (x + s • e) :=
    fun x _ s hs _ ↦ hmono x s hs
  have hfb0 : (0 : E d) ∈ freeBoundary U C := zero_mem_freeBoundary_of_pos_smul hCo h0C hU0 hpose
  have hfbsub : freeBoundary U C ⊆ cylinder e 1 (L - 1) := by
    intro x hx
    refine ⟨hx.2.1, ?_⟩
    rw [abs_lt]
    constructor
    · by_contra hlt
      push Not at hlt
      set W := C ∩ {y | inner ℝ y e < -κ} with hW
      have hWo : IsOpen W :=
        hCo.inter (isOpen_lt (continuous_id.inner continuous_const) continuous_const)
      have hxW : x ∈ W := ⟨hx.2, show inner ℝ x e < -κ by linarith⟩
      obtain ⟨y, hyW, hyP⟩ := mem_closure_iff.1 (frontier_subset_closure hx.1) W hWo hxW
      have := hyP.2
      rw [hbot y hyW.1.1 hyW.2.le] at this
      exact lt_irrefl _ this
    · by_contra hlt
      push Not at hlt
      have hxU : 0 < U x := htop x hx.2.1 (by linarith)
      have hint : x ∈ interior (posSet U C) :=
        (EllipticBernoulli.isOpen_posSet hCo hc.continuousOn).interior_eq.symm ▸ ⟨hx.2, hxU⟩
      exact hx.1.2 hint
  -- graph property and the gradient bound
  obtain ⟨φ, hφc, hφe, hφabs, -, hposφ⟩ := monotoneGraph hd one_pos (by linarith : (1 : ℝ) < L)
    he hc.continuousOn (fun x _ ↦ hnn x) hminC hmonoC ⟨0, hfb0⟩ hfbsub
  obtain ⟨M, hM, hDSJ⟩ := deSilvaJerisonLipschitz hd (by linarith : (2 : ℝ) ≤ L)
  have hlip := hDSJ he hc.continuousOn (fun x _ ↦ hnn x) hminC hmonoC hφc hφe
    (fun x hx ↦ (hφabs x hx).le) hposφ
  have hpos := pos_iff_of_setOf_eq hposφ
  -- small points lie in the half cylinder
  have hsmall : ∀ z : E d, ‖z‖ < 1 / 2 → z ∈ cylinder e (1 / 2) L := by
    intro z hz
    refine ⟨(norm_sub_inner_smul_le he z).trans_lt hz, ?_⟩
    have h1 : |inner ℝ z e| ≤ ‖z‖ := by
      have := abs_real_inner_le_norm z e
      rwa [he, mul_one] at this
    linarith
  have hhalf : cylinder e (1 / 2) L ⊆ C := fun z hz ↦ ⟨hz.1.trans (by norm_num), hz.2⟩
  -- the cone of invariance
  set Γ := {a : E d | M * ‖a - inner ℝ a e • e‖ < inner ℝ a e} with hΓ
  have hinv : ∀ x, 0 < U x → ∀ a ∈ Γ, 0 < U (x + a) := by
    intro x hx a ha
    have ha' : M * ‖a - inner ℝ a e • e‖ < inner ℝ a e := ha
    set N := ‖x‖ + 2 * ‖a‖ + 1 with hN
    have hN0 : 0 < N := by positivity
    set t := (4 * N)⁻¹ with htdef
    have ht0 : 0 < t := by positivity
    have htN : t * N = 1 / 4 := by rw [htdef]; field_simp
    have hae : |inner ℝ a e| ≤ ‖a‖ := by
      have := abs_real_inner_le_norm a e
      rwa [he, mul_one] at this
    have hxa : ‖x + a‖ ≤ ‖x‖ + ‖a‖ := norm_add_le _ _
    have hw : ‖x + a - inner ℝ a e • e‖ ≤ ‖x‖ + 2 * ‖a‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, he, mul_one, Real.norm_eq_abs]
      linarith
    have hsm : ∀ z : E d, ‖z‖ ≤ ‖x‖ + 2 * ‖a‖ → t • z ∈ cylinder e (1 / 2) L := by
      intro z hz
      refine hsmall _ ?_
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
      have : t * ‖z‖ ≤ t * (N - 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
      nlinarith
    have h1 := hsm x (by linarith [norm_nonneg a])
    have h2 := hsm (x + a) (by linarith [norm_nonneg a])
    have h3 := hsm _ hw
    -- `φ (t x) < ⟪t x, e⟫`
    have hφx : φ (t • x) < inner ℝ (t • x) e := by
      refine (hpos _ (hhalf h1)).1 ?_
      rw [hhom t ht0]; exact mul_pos ht0 hx
    -- `φ (t (x + a)) = φ (t (x + a - ⟪a, e⟫ e))`
    have hφw : φ (t • (x + a)) = φ (t • (x + a - inner ℝ a e • e)) := by
      rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul, hφe]
    have hdist : dist (t • (x + a - inner ℝ a e • e)) (t • x) = t * ‖a - inner ℝ a e • e‖ := by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg ht0.le]
      congr 2
      abel
    have hL' := hlip.dist_le_mul _ h3 _ h1
    rw [Real.coe_toNNReal _ hM.le, hdist, Real.dist_eq] at hL'
    have hlt : φ (t • (x + a)) < inner ℝ (t • (x + a)) e := by
      rw [hφw]
      have := (abs_le.1 hL').2
      rw [smul_add, inner_add_left, real_inner_smul_left, real_inner_smul_left] at *
      nlinarith [mul_lt_mul_of_pos_left ha' ht0]
    have := (hpos _ (hhalf h2)).2 hlt
    rw [hhom t ht0] at this
    exact pos_of_mul_pos_right this ht0.le
  have heΓ : e ∈ Γ := by
    change M * ‖e - inner ℝ e e • e‖ < inner ℝ e e
    rw [real_inner_self_eq_norm_sq, he]
    simp
  have hΓs : ∀ t : ℝ, 0 < t → ∀ a ∈ Γ, t • a ∈ Γ := by
    intro t ht a ha
    have ha' : M * ‖a - inner ℝ a e • e‖ < inner ℝ a e := ha
    change M * ‖t • a - inner ℝ (t • a) e • e‖ < inner ℝ (t • a) e
    rw [real_inner_smul_left, ← smul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le]
    nlinarith [mul_lt_mul_of_pos_left ha' ht]
  obtain ⟨ν, hν, hflat, -⟩ := exists_flat_inner_pos hc hnn hmin hhom ⟨e, by simpa using hpose 1⟩
    (isOpen_verticalCone e M) (convex_verticalCone e hM.le) hΓs heΓ hinv hmono
  refine ⟨?_, ν, hν, hflat⟩
  refine isRegularFreeBoundaryPoint_of_chart (F := fun y ↦ ⟪y, ν⟫) isOpen_univ subset_rfl
    (contDiff_id.inner ℝ contDiff_const).contDiffOn (fun y _ ↦ hflat y) ?_ ?_ (mem_univ _)
    (zero_mem_freeBoundary_of_pos_smul isOpen_univ (mem_univ _) hU0 hpose)
  · intro y _ _
    rw [gradient_inner_const, hν]
  · intro y _ _
    have := laplacian_mul_inner_add ν 1 0 y
    simpa using this

end EllipticBernoulli
