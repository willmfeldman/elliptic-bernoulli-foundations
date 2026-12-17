/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Variational
public import EllipticBernoulli.Basic.Setting
import EllipticBernoulli.MonotoneCone.ToolkitExterior
import EllipticBernoulli.MonotoneCone.Toolkit
import EllipticBernoulli.MonotoneCone.NTA
import EllipticBernoulli.Harmonic.BoundaryHarnack
import EllipticBernoulli.Harmonic.StrongMax
import EllipticBernoulli.Singular.Density
import EllipticBernoulli.Singular.Connected.Main
import EllipticBernoulli.Variational.OneSided
import EllipticBernoulli.Viscosity.Harmonic
import EllipticBernoulli.Viscosity.Local
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Rigidity of ordered homogeneous minimizers

Let `d ≥ 2` and let `U, V ≥ 0` be continuous, one-homogeneous global minimizers of
`J(v, B) = ∫_B |∇v|² + |{v > 0} ∩ B|` with `0 ∈ F(V)`.

* `exists_ball_eq_zero_of_mem_freeBoundary`: the zero phase of a nonnegative continuous global
  minimizer with a free-boundary point has nonempty interior.
* `false_of_le_mul_of_homogeneous`: `U ≥ (1 + c) V` with `c > 0` is impossible.

These are steps 3–4 of the proof of the graph property in D. De Silva, *Existence and regularity
of monotone solutions to a free boundary problem*, Amer. J. Math. 131 (2009), Theorem 6.3.

## Proof

*Zero ball.* If `{V = 0}` had empty interior, every zero of `V` would be a free-boundary point.
The zero phase has positive measure near `0` (`exists_volume_zero_inter_ball_ge`), so it has a
Lebesgue density point `z`; but the corkscrew condition at `z` (`exists_corkscrew`) bounds the
density of `{V = 0}` at `z` by `1 - cᵈ < 1`.

*Rigidity.* Let `λ = sup {t : U ≥ t V} ≥ 1 + c`. Then `Z = U - λ V ≥ 0` is harmonic in the
connected set `{V > 0}` (Edelen–Spolaor–Velichkov). If `Z > 0` there, the boundary Harnack
principle for nonnegative harmonic functions (`IsNTAPatch.le_mul_of_harmonic_nonneg`, in the NTA
patch `{V > 0}` of `exists_isNTAPatch`) gives `Z ≥ c' V` near `0`, hence everywhere by
homogeneity, contradicting the choice of `λ`. So `U = λ V` on `{V > 0}`; then
`{U > 0} = {V > 0}` (connectedness of `{U > 0}`), `U = λ V` everywhere, and `λ = 1` by
`eq_one_of_eq_mul`: a contradiction. Compared with De Silva's proof, no Dirichlet problem in
`{V > 0}` and no asymptotic expansion at regular points are needed.
-/

open Set Filter Topology Metric MeasureTheory InnerProductSpace Module

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- **The zero phase has interior.** If `V ≥ 0` is a continuous global minimizer (`Q ≡ 1`,
`d ≥ 2`) with a free-boundary point, then `V` vanishes on some ball. -/
theorem exists_ball_eq_zero_of_mem_freeBoundary (hd : 2 ≤ d) {V : E d → ℝ} (hVc : Continuous V)
    (hVnn : ∀ x, 0 ≤ V x) (hVmin : IsLocalEnergyMinimizer univ (fun _ ↦ 1) V) {Q : E d}
    (hQ : Q ∈ freeBoundary V univ) : ∃ w, ∃ ε > 0, ∀ z ∈ ball w ε, V z = 0 := by
  by_contra hno
  push Not at hno
  set S : Set (E d) := {x | V x = 0} with hSdef
  have hScl : ∀ z ∈ S, z ∈ closure (posSet V univ) := by
    intro z _
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, hy, hy0⟩ := hno z ε hε
    exact ⟨y, ⟨mem_univ _, lt_of_le_of_ne (hVnn y) (Ne.symm hy0)⟩, by
      rw [dist_comm]; exact hy⟩
  have hS : MeasurableSet S := (isClosed_eq hVc continuous_const).measurableSet
  obtain ⟨c₀, hc₀, hdens⟩ := exists_volume_zero_inter_ball_ge hd
  have hSpos : volume S ≠ 0 := by
    have h1 := hdens univ V Q 1 isOpen_univ hVc.continuousOn (fun y _ ↦ hVnn y) hVmin hQ
      one_pos (subset_univ _)
    intro h0
    have h2 : volume ({y | V y = 0} ∩ ball Q 1) = 0 := measure_mono_null inter_subset_left h0
    rw [h2] at h1
    have h3 : (0 : ENNReal) < ENNReal.ofReal (c₀ * 1 ^ d) := ENNReal.ofReal_pos.2 (by simpa)
    exact absurd h1 (not_le.2 h3)
  have hne : volume.restrict S ≠ 0 := by rwa [Ne, Measure.restrict_eq_zero]
  have : (ae (volume.restrict S)).NeBot := ae_neBot.2 hne
  obtain ⟨z, hz, hzS⟩ := ((Besicovitch.ae_tendsto_measure_inter_div
    (volume : Measure (E d)) S).and (ae_restrict_mem hS)).exists
  obtain ⟨c, hc, hcork⟩ := exists_corkscrew hd
  set a : ENNReal := ENNReal.ofReal (c ^ d) with hadef
  have ha : a ≠ 0 := by rw [hadef, Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hle : ∀ r : ℝ, 0 < r →
      volume (S ∩ closedBall z r) / volume (closedBall z r) ≤ 1 - a := by
    intro r hr
    obtain ⟨y, hy, -⟩ := hcork univ V z r isOpen_univ hVc.continuousOn (fun y _ ↦ hVnn y) hVmin
      (hScl z hzS) hr (subset_univ _)
    have hdisj : Disjoint (S ∩ closedBall z r) (ball y (c * r)) := by
      rw [disjoint_left]
      intro x hx hx'
      have h1 := (hy hx').1.2
      rw [hx.1] at h1
      exact lt_irrefl _ h1
    have hsub : (S ∩ closedBall z r) ∪ ball y (c * r) ⊆ closedBall z r :=
      union_subset inter_subset_right fun x hx ↦ ball_subset_closedBall (hy hx).2
    have h1 := measure_mono (μ := (volume : Measure (E d))) hsub
    rw [measure_union hdisj measurableSet_ball,
      Measure.addHaar_ball_of_pos _ _ (by positivity), Measure.addHaar_closedBall _ _ hr.le,
      finrank_euclideanSpace_fin, mul_pow, ENNReal.ofReal_mul (by positivity), ← hadef,
      mul_assoc] at h1
    rw [Measure.addHaar_closedBall _ _ hr.le, finrank_euclideanSpace_fin]
    set A : ENNReal := ENNReal.ofReal (r ^ d) * volume (ball (0 : E d) 1) with hA
    have hA0 : A ≠ 0 := by
      rw [hA]
      refine mul_ne_zero ?_ (measure_ball_pos _ _ one_pos).ne'
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hAt : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
    have h2 : volume (S ∩ closedBall z r) ≤ A - a * A :=
      ENNReal.le_sub_of_add_le_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAt) h1
    refine ENNReal.div_le_of_le_mul ?_
    rwa [ENNReal.sub_mul (fun _ _ ↦ hAt), one_mul]
  have h1 : (1 : ENNReal) ≤ 1 - a :=
    le_of_tendsto hz (eventually_nhdsWithin_of_forall fun r hr ↦ hle r hr)
  exact absurd h1 (not_le.2 (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ha))

/-- The positive phase of a continuous global minimizer is open, and `V` is harmonic there. -/
private theorem harmonicOnNhd_posSet_univ {V : E d → ℝ} (hVc : Continuous V)
    (hVnn : ∀ x, 0 ≤ V x) (hVmin : IsLocalEnergyMinimizer univ (fun _ ↦ 1) V) :
    HarmonicOnNhd V {x | 0 < V x} := by
  have hvisc : IsViscSolution univ (fun _ ↦ 1) V :=
    IsLocalEnergyMinimizer.isViscSolution isOpen_univ continuousOn_const
      (fun _ _ ↦ zero_le_one) hVc.continuousOn (fun y _ ↦ hVnn y) hVmin
  have h := IsViscSolution.harmonicOnNhd_posSet isOpen_univ hvisc
  have hpos : posSet V univ = {x | 0 < V x} := by ext; simp [posSet]
  rwa [hpos] at h

/-- **Ordered homogeneous minimizers** (De Silva (2009), Theorem 6.3, steps 3–4). Let `d ≥ 2` and
let `U, V ≥ 0` be continuous, one-homogeneous global minimizers (`Q ≡ 1`) with
`0 ∈ freeBoundary V univ`. Then `U ≥ (1 + c) V` with `c > 0` is impossible. -/
theorem false_of_le_mul_of_homogeneous (hd : 2 ≤ d) {U V : E d → ℝ} (hUc : Continuous U)
    (hVc : Continuous V) (hUnn : ∀ x, 0 ≤ U x) (hVnn : ∀ x, 0 ≤ V x)
    (hUmin : IsLocalEnergyMinimizer univ (fun _ ↦ 1) U)
    (hVmin : IsLocalEnergyMinimizer univ (fun _ ↦ 1) V)
    (hUhom : ∀ t : ℝ, 0 < t → ∀ x, U (t • x) = t * U x)
    (hVhom : ∀ t : ℝ, 0 < t → ∀ x, V (t • x) = t * V x)
    (hV0 : 0 ∈ freeBoundary V univ) {c : ℝ} (hc : 0 < c) (hUV : ∀ x, (1 + c) * V x ≤ U x) :
    False := by
  have hd1 : 1 ≤ d := by omega
  set Ω : Set (E d) := {x | 0 < V x} with hΩ
  have hposV : posSet V univ = Ω := by ext; simp [posSet, hΩ]
  have hΩo : IsOpen Ω := isOpen_lt continuous_const hVc
  have hV00 : V 0 = 0 :=
    eq_zero_of_mem_freeBoundary isOpen_univ hVc.continuousOn (fun y _ ↦ hVnn y) hV0
  have h0Ω : (0 : E d) ∉ Ω := by simp [hΩ, hV00]
  obtain ⟨x₁, hx₁⟩ : Ω.Nonempty := by
    rw [← hposV]
    exact (Set.nonempty_of_mem (frontier_subset_closure hV0.1)).of_closure
  -- the largest `λ` with `U ≥ λ V`
  set T : Set ℝ := {t | ∀ x, t * V x ≤ U x} with hTdef
  have h1c : 1 + c ∈ T := hUV
  have hTb : BddAbove T := ⟨U x₁ / V x₁, fun t ht ↦ (le_div_iff₀ hx₁).2 (ht x₁)⟩
  set lam := sSup T with hlam
  have hlamT : lam ∈ T := fun x ↦ by
    rcases (hVnn x).lt_or_eq with hx | hx
    · have : lam ≤ U x / V x := csSup_le ⟨_, h1c⟩ fun t ht ↦ (le_div_iff₀ hx).2 (ht x)
      exact (le_div_iff₀ hx).1 this
    · rw [← hx, mul_zero]; exact hUnn x
  have hlam1 : 1 + c ≤ lam := le_csSup hTb h1c
  have hlam0 : 0 < lam := by linarith
  -- harmonicity
  have hHV := harmonicOnNhd_posSet_univ hVc hVnn hVmin
  have hHU := harmonicOnNhd_posSet_univ hUc hUnn hUmin
  have hΩU : Ω ⊆ {x | 0 < U x} := fun x hx ↦ by
    have : 0 < (1 + c) * V x := mul_pos (by linarith) hx
    exact lt_of_lt_of_le this (hUV x)
  set Z : E d → ℝ := fun x ↦ U x - lam * V x with hZdef
  have hZc : Continuous Z := hUc.sub (continuous_const.mul hVc)
  have hZ : HarmonicOnNhd Z Ω := by
    have h2 : HarmonicOnNhd (lam • V) Ω := hHV.const_smul
    have := (hHU.mono hΩU).sub h2
    convert this using 1
  have hZnn : ∀ x, 0 ≤ Z x := fun x ↦ sub_nonneg.2 (hlamT x)
  have hΩc : IsPreconnected Ω := posSetPreconnected hd hVc hVnn hVmin
  by_cases hcase : ∃ x ∈ Ω, Z x ≠ 0
  · obtain ⟨x₂, hx₂, hZx₂⟩ := hcase
    have hZpos := HarmonicOnNhd.pos_of_nonneg hΩo hΩc hZ (fun y _ ↦ hZnn y) hx₂ hZx₂
    obtain ⟨M, hM2, N, K, -, hNTA⟩ := exists_isNTAPatch hd
    have hM1 : 1 ≤ M := by linarith
    have hP : IsNTAPatch Ω 0 1 M N := by
      rw [← hposV]
      exact hNTA univ V 0 1 isOpen_univ hVc.continuousOn (fun y _ ↦ hVnn y) hVmin one_pos
        (subset_univ _)
    obtain ⟨k, J₀, L, g, hk1, hk2, hka, hJ₀, hL, hg⟩ := exists_boundaryHarnack_constants d hM1 N
    have hn : (0 : ℝ) ≤ N (48 * M) := Nat.cast_nonneg _
    set s : ℝ := 1 / (2 * (N (48 * M) + 6)) with hsdef
    have hs : 0 < s := by positivity
    have hsR : 2 * ((N (48 * M) + 6) * s) ≤ 1 := by
      rw [hsdef]; field_simp; rfl
    have hs1 : s < 1 := by
      rw [hsdef, div_lt_one (by positivity)]; linarith
    have h0F : (0 : E d) ∈ frontier Ω ∩ ball 0 1 :=
      ⟨by rw [← hposV]; exact hV0.1, mem_ball_self one_pos⟩
    obtain ⟨y, hy, hyD⟩ := hP.corkscrew 0 h0F s hs hs1
    have hyΩ : y ∈ Ω := hyD (mem_ball_self (by positivity))
    have hyd : s / (4 * M) < infDist y Ωᶜ := by
      have h1 : s / M ≤ infDist y Ωᶜ := (le_infDist ⟨0, h0Ω⟩).2 fun z hz ↦ by
        by_contra h
        push Not at h
        exact hz (hyD (by rw [mem_ball, dist_comm]; exact h))
      have h2 : s / (4 * M) < s / M := div_lt_div_of_pos_left hs (by positivity) (by linarith)
      linarith
    have hBH := hP.le_mul_of_harmonic_nonneg hd1 hM1 h0Ω hk1 hk2 hka hJ₀ hL hg hsR
      (Z := Z) (v := V) hZc.continuousOn (hZ.mono inter_subset_left) (fun x _ ↦ hZnn x)
      hVc.continuousOn (hHV.mono inter_subset_left) (fun x _ ↦ hVnn x)
      (fun x hx ↦ le_antisymm (not_lt.1 hx.2) (hVnn x)) ⟨hyΩ, hy⟩ hyd
    obtain ⟨C, hC, hBH'⟩ : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ω ∩ ball 0 (s / 3), Z y * V x ≤ C * Z x :=
      ⟨_, mul_pos (by positivity) (mul_pos (by positivity) hyΩ), hBH⟩
    set c' := Z y / C with hc'
    have hc'0 : 0 < c' := div_pos (hZpos y hyΩ) hC
    have hloc : ∀ x ∈ ball (0 : E d) (s / 3), c' * V x ≤ Z x := by
      intro x hx
      by_cases hxΩ : x ∈ Ω
      · rw [hc', div_mul_eq_mul_div, div_le_iff₀ hC, mul_comm (Z x)]
        exact hBH' x ⟨hxΩ, hx⟩
      · have : V x = 0 := le_antisymm (not_lt.1 hxΩ) (hVnn x)
        rw [this, mul_zero]; exact hZnn x
    have hglob : ∀ x, c' * V x ≤ Z x := by
      intro x
      set τ : ℝ := (‖x‖ + 1) * (6 / s) with hτ
      have hτ0 : 0 < τ := by positivity
      have hmem : τ⁻¹ • x ∈ ball (0 : E d) (s / 3) := by
        rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hτ0.le, inv_mul_eq_div,
          div_lt_iff₀ hτ0, hτ]
        have : ‖x‖ < ‖x‖ + 1 := by linarith
        have h6 : s / 3 * ((‖x‖ + 1) * (6 / s)) = 2 * (‖x‖ + 1) := by field_simp; ring
        rw [h6]; linarith [norm_nonneg x]
      have hx : x = τ • (τ⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hτ0.ne', one_smul]
      have h1 := hloc _ hmem
      have hZhom : Z x = τ * Z (τ⁻¹ • x) := by
        simp only [hZdef]
        conv_lhs => rw [hx]
        rw [hUhom τ hτ0, hVhom τ hτ0]; ring
      have hVx : V x = τ * V (τ⁻¹ • x) := by conv_lhs => rw [hx, hVhom τ hτ0]
      rw [hZhom, hVx]
      nlinarith
    have hT' : lam + c' ∈ T := fun x ↦ by
      have := hglob x
      simp only [hZdef] at this
      linarith
    have := le_csSup hTb hT'
    linarith
  · push Not at hcase
    have hclZ : closure Ω ⊆ {x | Z x = 0} :=
      closure_minimal (fun x hx ↦ hcase x hx) (isClosed_eq hZc continuous_const)
    have hUΩ : {x | 0 < U x} ⊆ Ω := by
      refine (posSetPreconnected hd hUc hUnn hUmin).subset_of_closure_inter_subset hΩo
        ⟨x₁, hΩU hx₁, hx₁⟩ ?_
      rintro z ⟨hzcl, hzU⟩
      have h1 : U z - lam * V z = 0 := hclZ hzcl
      have h2 : 0 < lam * V z := by
        have : (0 : ℝ) < U z := hzU
        linarith
      exact pos_of_mul_pos_right h2 hlam0.le
    have hUV' : ∀ x, U x = lam * V x := by
      intro x
      by_cases hx : x ∈ Ω
      · have := hcase x hx
        simp only [hZdef] at this
        linarith
      · have hV : V x = 0 := le_antisymm (not_lt.1 hx) (hVnn x)
        have hU : U x = 0 := le_antisymm (not_lt.1 fun h ↦ hx (hUΩ h)) (hUnn x)
        rw [hU, hV, mul_zero]
    have := eq_one_of_eq_mul hd hUc hVc hUnn hVnn hUmin hVmin hlam0 hUV' ⟨x₁, hx₁⟩
      (exists_ball_eq_zero_of_mem_freeBoundary hd hVc hVnn hVmin hV0)
    linarith

end EllipticBernoulli
