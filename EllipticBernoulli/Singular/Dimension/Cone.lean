/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Singular
public import EllipticBernoulli.Singular.Content.Basic
import EllipticBernoulli.Singular.Content.Density
import EllipticBernoulli.Singular.Dimension.Blowup
import EllipticBernoulli.Singular.Regular.Basic
import EllipticBernoulli.Singular.Reduction.Splitting
import EllipticBernoulli.Singular.Reduction.Translation
import EllipticBernoulli.Flatness.TestCalculus
import EllipticBernoulli.Viscosity.Local

/-!
# Federer's dimension reduction for cones

A *cone* here is a continuous, nonnegative, positively one-homogeneous global minimizer `W` of
`J(v, B) = ∫_B |∇v|² + |{v > 0} ∩ B|` in `ℝᵈ` with `0 ∈ ∂{W > 0}`.

* `singularSet_univ_eq_empty_of_flat`: a half-plane solution `(x · e)₊` has no singular points.
* `hausdorffMeasure_submodule_eq_zero`: `H^s(V) = 0` for a subspace `V` with `dim V < s`.
* `false_of_cone`: let `k < d`, `s > d - k - 1`, and suppose that nonzero one-homogeneous global
  minimizers in `ℝʲ` are flat for `1 ≤ j ≤ k`. Then no cone invariant along a subspace `V` has
  `H^s_∞(Sing W ∩ B̄₁) > 0`. While `dim V < d - k`, a density point of `Sing W ∖ V` gives a blow-up
  cone with positive content, invariant along a strictly larger subspace; when `dim V ≥ d - k` the
  cone factors through `ℝ^{d - dim V}` with `1 ≤ d - dim V ≤ k`, so it is flat and has no singular
  points.

## References

* G. S. Weiss, *Partial regularity for a minimum problem with free boundary*, J. Geom. Anal. 9
  (1999), no. 2, 317–326.
* B. Velichkov, *Regularity of the One-phase Free Boundaries*, Lecture Notes of the Unione
  Matematica Italiana 28, Springer, 2023, Chapter 10.
-/

open Set Filter Topology Metric MeasureTheory Module
open scoped ENNReal NNReal Gradient Laplacian

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- **Half-plane solutions have no singular points.** -/
theorem singularSet_univ_eq_empty_of_flat {W : E d → ℝ} {e : E d} (he : ‖e‖ = 1)
    (hW : ∀ x, W x = max (inner ℝ x e) 0) : singularSet univ W = ∅ := by
  have hF : (fun y : E d ↦ inner ℝ y e) = fun y ↦ innerSL ℝ e y :=
    funext fun y ↦ by rw [innerSL_apply_apply, real_inner_comm]
  have hfd : fderiv ℝ (fun y : E d ↦ inner ℝ y e) = fun _ ↦ (innerSL ℝ e : E d →L[ℝ] ℝ) := by
    rw [hF]
    funext y
    exact (innerSL ℝ e).fderiv
  refine eq_empty_iff_forall_notMem.2 fun x hx ↦ hx.2 ?_
  refine isRegularFreeBoundaryPoint_of_chart (F := fun y ↦ inner ℝ y e) isOpen_univ subset_rfl
    ?_ (fun y _ ↦ hW y) (fun y _ _ ↦ by rw [gradient_inner_const, he]) (fun y _ _ ↦ ?_)
    (mem_univ x) hx.1
  · rw [hF]
    exact (innerSL ℝ e).contDiff.contDiffOn
  · rw [laplacian_eq_sum_fderiv_fderiv, hfd]
    simp

/-- **Hausdorff measure of a subspace.** `H^s(V) = 0` when `dim V < s`. -/
theorem hausdorffMeasure_submodule_eq_zero (V : Submodule ℝ (E d)) {s : ℝ}
    (hs : (finrank ℝ V : ℝ) < s) : μH[s] (V : Set (E d)) = 0 := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg _).trans hs.le
  have hdim : dimH (V : Set (E d)) < (s.toNNReal : ℝ≥0∞) := by
    have hV : (V : Set (E d)) = ((↑) : V → E d) '' univ := by simp
    rw [hV, isometry_subtype_coe.dimH_image, Real.dimH_univ_eq_finrank]
    have : ((finrank ℝ V : ℝ≥0) : ℝ≥0∞) < s.toNNReal :=
      ENNReal.coe_lt_coe.2 (Real.lt_toNNReal_iff_coe_lt.2 (by exact_mod_cast hs))
    simpa using this
  have h := hausdorffMeasure_of_dimH_lt hdim
  rwa [Real.coe_toNNReal _ hs0] at h

/-- Positive content of a piece gives nonzero Hausdorff measure. -/
private theorem hausdorffMeasure_ne_zero_of_content {s : ℝ} (hs : 0 ≤ s) {A : Set (E d)}
    (h : 0 < hausdorffContent s (A ∩ closedBall 0 1)) : μH[s] A ≠ 0 := fun h0 ↦
  h.ne' ((hausdorffContent_eq_zero_iff hs).2 (measure_mono_null inter_subset_left h0))

/-- **Termination.** A cone invariant along `V` with `dim V ≥ d - k` (and flatness in dimensions
`1, …, k`) has no singular points. -/
private theorem singularSet_eq_empty_of_le_finrank {k : ℕ}
    (hflat : ∀ j, 1 ≤ j → j ≤ k → HomogeneousMinimizersFlatIn j) {V : Submodule ℝ (E d)}
    (hV : d - k ≤ finrank ℝ V) {W : E d → ℝ} (hc : Continuous W) (hnn : ∀ x, 0 ≤ W x)
    (hmin : IsLocalEnergyMinimizer univ (fun _ ↦ 1) W) (hfb : 0 ∈ freeBoundary W univ)
    (hhom : ∀ t : ℝ, 0 < t → ∀ y, W (t • y) = t * W y) (hinv : ∀ x, ∀ v ∈ V, W (x + v) = W x) :
    singularSet univ W = ∅ := by
  have hW0 : W 0 = 0 :=
    eq_zero_of_mem_freeBoundary isOpen_univ hc.continuousOn (fun y _ ↦ hnn y) hfb
  have hpos : ∃ y, 0 < W y := by
    obtain ⟨y, -, hy⟩ :=
      mem_closure_iff.1 (frontier_subset_closure hfb.1) univ isOpen_univ (mem_univ _)
    exact ⟨y, hy.2⟩
  have hle : finrank ℝ V ≤ d := (Submodule.finrank_le V).trans (by simp)
  have hVd : finrank ℝ V < d := by
    refine lt_of_le_of_ne hle fun h ↦ ?_
    have htop : V = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using h)
    obtain ⟨y, hy⟩ := hpos
    have := hinv 0 y (htop ▸ Submodule.mem_top)
    rw [zero_add, hW0] at this
    exact hy.ne' this
  obtain ⟨e, he, hWe⟩ :=
    flat_of_invariant_subspace V hc hnn hhom hmin hpos hinv (hflat _ (by omega) (by omega))
  exact singularSet_univ_eq_empty_of_flat he hWe

/-- **One reduction step.** A cone invariant along `V`, `dim V < s`, with `H^s(Sing W) > 0`, has a
blow-up (at a density point of `Sing W ∖ V`) that is a cone invariant along a subspace of dimension
`dim V + 1` and has positive content `H^s_∞(Sing ∩ B̄₁)`. -/
private theorem exists_cone_step (hd : 2 ≤ d) {s : ℝ} {V : Submodule ℝ (E d)}
    (hsV : (finrank ℝ V : ℝ) < s) {W : E d → ℝ} (hc : Continuous W) (hnn : ∀ x, 0 ≤ W x)
    (hmin : IsLocalEnergyMinimizer univ (fun _ ↦ 1) W)
    (hhom : ∀ t : ℝ, 0 < t → ∀ y, W (t • y) = t * W y) (hinv : ∀ x, ∀ v ∈ V, W (x + v) = W x)
    (hS : μH[s] (singularSet univ W) ≠ 0) :
    ∃ (V' : Submodule ℝ (E d)) (W' : E d → ℝ), finrank ℝ V' = finrank ℝ V + 1 ∧
      Continuous W' ∧ (∀ x, 0 ≤ W' x) ∧ IsLocalEnergyMinimizer univ (fun _ ↦ 1) W' ∧
      0 ∈ freeBoundary W' univ ∧ (∀ t : ℝ, 0 < t → ∀ y, W' (t • y) = t * W' y) ∧
      (∀ x, ∀ v ∈ V', W' (x + v) = W' x) ∧
      0 < hausdorffContent s (singularSet univ W' ∩ closedBall 0 1) := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg _) hsV
  set S := singularSet univ W
  have hSV : μH[s] (S \ V) ≠ 0 := by
    rwa [measure_sdiff_null (hausdorffMeasure_submodule_eq_zero V hsV)]
  obtain ⟨y, hy, hdens⟩ := exists_one_le_limsup_hausdorffContent hs0 hSV
  have hdens' : 0 < limsup (fun r : ℝ ↦
      hausdorffContent s (S ∩ closedBall y r) / ENNReal.ofReal r ^ s) (𝓝[>] 0) := by
    refine zero_lt_one.trans_le (hdens.trans (limsup_le_limsup (Eventually.of_forall fun r ↦ ?_)
      (by isBoundedDefault) (by isBoundedDefault)))
    exact ENNReal.div_le_div_right (measure_mono (inter_subset_inter_left _ sdiff_subset)) _
  obtain ⟨W', hbl, hc', hmin', hnn', hfb', hhom', hpos'⟩ :=
    exists_blowup_hausdorffContent_pos hd hs0.le isOpen_univ hc.continuousOn (fun y _ ↦ hnn y)
      hmin hy.1 hdens'
  have hyV : y ∉ V := hy.2
  have hy0 : y ≠ 0 := fun h ↦ hyV (h ▸ V.zero_mem)
  refine ⟨V ⊔ (ℝ ∙ y), W', ?_, hc', hnn', hmin', hfb', hhom', ?_, hpos'⟩
  · have h := Submodule.finrank_sup_add_finrank_inf_eq V (ℝ ∙ y)
    rwa [((Submodule.disjoint_span_singleton' hy0).2 hyV).eq_bot, finrank_bot, add_zero,
      finrank_span_singleton hy0] at h
  · intro x v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb
    rw [← add_assoc, blowup_translation_invariant_of_minimizer hc hnn hmin hhom hy.1.1 hbl,
      hbl.add_eq_of_invariant hinv x ha]

/-- **Federer's dimension reduction for cones** (Weiss (1999); Velichkov (2023), Chapter 10). Let
`d ≥ 2`, `k < d`, `s > d - k - 1`, and suppose every nonzero, nonnegative, one-homogeneous global
minimizer in `ℝʲ` is flat for `1 ≤ j ≤ k`. If `W` is a continuous, nonnegative, one-homogeneous
global minimizer in `ℝᵈ` with `0 ∈ ∂{W > 0}`, invariant along a subspace `V`, then
`H^s_∞(Sing W ∩ B̄₁) = 0`. -/
theorem hausdorffContent_singularSet_cone_eq_zero (hd : 2 ≤ d) {k : ℕ} (hk : k < d)
    (hflat : ∀ j, 1 ≤ j → j ≤ k → HomogeneousMinimizersFlatIn j) {s : ℝ}
    (hs : ((d - k - 1 : ℕ) : ℝ) < s) {V : Submodule ℝ (E d)} {W : E d → ℝ} (hc : Continuous W)
    (hnn : ∀ x, 0 ≤ W x) (hmin : IsLocalEnergyMinimizer univ (fun _ ↦ 1) W)
    (hfb : 0 ∈ freeBoundary W univ) (hhom : ∀ t : ℝ, 0 < t → ∀ y, W (t • y) = t * W y)
    (hinv : ∀ x, ∀ v ∈ V, W (x + v) = W x) :
    hausdorffContent s (singularSet univ W ∩ closedBall 0 1) = 0 := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg _) hs
  suffices H : ∀ n : ℕ, ∀ (V : Submodule ℝ (E d)) (W : E d → ℝ), d - finrank ℝ V = n →
      Continuous W → (∀ x, 0 ≤ W x) → IsLocalEnergyMinimizer univ (fun _ ↦ 1) W →
      0 ∈ freeBoundary W univ → (∀ t : ℝ, 0 < t → ∀ y, W (t • y) = t * W y) →
      (∀ x, ∀ v ∈ V, W (x + v) = W x) →
      ¬ 0 < hausdorffContent s (singularSet univ W ∩ closedBall 0 1) by
    exact nonpos_iff_eq_zero.1 (not_lt.1 (H _ V W rfl hc hnn hmin hfb hhom hinv))
  intro n
  induction n with
  | zero =>
    intro V W hn hc hnn hmin hfb hhom hinv hpos
    rw [singularSet_eq_empty_of_le_finrank hflat (by omega) hc hnn hmin hfb hhom hinv,
      empty_inter, measure_empty] at hpos
    exact lt_irrefl _ hpos
  | succ n ih =>
    intro V W hn hc hnn hmin hfb hhom hinv hpos
    by_cases hV : d - k ≤ finrank ℝ V
    · rw [singularSet_eq_empty_of_le_finrank hflat hV hc hnn hmin hfb hhom hinv,
        empty_inter, measure_empty] at hpos
      exact lt_irrefl _ hpos
    · have hsV : (finrank ℝ V : ℝ) < s :=
        lt_of_le_of_lt (by exact_mod_cast (by omega : finrank ℝ V ≤ d - k - 1)) hs
      obtain ⟨V', W', hV', hc', hnn', hmin', hfb', hhom', hinv', hpos'⟩ :=
        exists_cone_step hd hsV hc hnn hmin hhom hinv
          (hausdorffMeasure_ne_zero_of_content hs0.le hpos)
      exact ih V' W' (by omega) hc' hnn' hmin' hfb' hhom' hinv' hpos'

end EllipticBernoulli
