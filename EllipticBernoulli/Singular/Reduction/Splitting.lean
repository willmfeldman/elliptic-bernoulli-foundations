/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Singular.Reduction.Coordinates
public import EllipticBernoulli.Defs.Regularity
public import EllipticBernoulli.Defs.Singular
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import EllipticBernoulli.Singular.Reduction.Factor
import EllipticBernoulli.Singular.Reduction.Homogeneity
import EllipticBernoulli.Singular.Reduction.Translation
import EllipticBernoulli.Singular.Isometry
import EllipticBernoulli.Singular.Compactness.Homogeneity

/-!
# Cone splitting

Adapted from an earlier formalization by the same author.

A global minimizer of the one-phase energy that is invariant under translations along a linear
subspace `V ⊆ ℝᵈ` is a function of the orthogonal projection onto `Vᗮ`, and its factor is a
global minimizer in `ℝ^{d - dim V}` (iterated factor minimality plus isometry invariance). For a
cone this is the splitting step of Federer's dimension reduction (Weiss (1999), Velichkov (2023),
Ch. 10): a nonzero, nonnegative, one-homogeneous global minimizer invariant along `V` is flat as
soon as the homogeneous minimizers in dimension `d - dim V` are.

## Main results

* `flat_of_translation_invariant`: a cone in `ℝ^{k+1}` invariant along one direction is flat if
  the cones in `ℝᵏ` are.
* `exists_flat_blowup`: under the same hypothesis, a cone in `ℝ^{k+1}`, `k ≥ 1`, has a flat
  blow-up at every free-boundary point `x₀ ≠ 0`.
* `isLocalEnergyMinimizer_of_comp_projFirst`: iterated factor minimality.
* `exists_isLocalEnergyMinimizer_factor`: the splitting along a subspace.
* `flat_of_invariant_subspace`: a cone invariant along `V` is flat if the cones in
  `ℝ^{d - dim V}` are.

## Implementation notes

The direction `a` is rotated to the last basis vector by the reflection in the hyperplane
orthogonal to `a / |a| - e_last`. For a general subspace we use the isometry
`ℝᵈ ≃ Vᗮ × V ≃ ℝ^{m} × ℝ^{j} ≃ ℝ^{m + j}` built from orthonormal bases of `Vᗮ` and `Vᗮᗮ = V`.

## References

* G. S. Weiss, *Partial regularity for a minimum problem with free boundary*, J. Geom. Anal. 9
  (1999), no. 2, 317–326.
* B. Velichkov, *Regularity of the One-phase Free Boundaries*, Lecture Notes of the Unione
  Matematica Italiana 28, Springer, 2023, Chapter 10.
-/

open Set Filter Topology MeasureTheory Metric Module
open scoped RealInnerProductSpace

@[expose] public noncomputable section

namespace EllipticBernoulli

/-! ### Invariance along one direction -/

/-- **Splitting off one direction.** A continuous, nonnegative, nonzero, one-homogeneous global
minimizer in `ℝ^{k+1}` that is invariant along a direction `a ≠ 0` is flat, provided the
homogeneous minimizers in `ℝᵏ` are. -/
theorem flat_of_translation_invariant {k : ℕ} (hlow : HomogeneousMinimizersFlatIn k)
    {U : E (k + 1) → ℝ} (hc : Continuous U) (hnn : ∀ x, 0 ≤ U x)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x, U (r • x) = r * U x)
    (hmin : IsLocalEnergyMinimizer univ (fun _ ↦ 1) U) (hpos : ∃ y, 0 < U y)
    {a : E (k + 1)} (ha : a ≠ 0) (hinv : ∀ (y : E (k + 1)) (t : ℝ), U (y + t • a) = U y) :
    ∃ e : E (k + 1), ‖e‖ = 1 ∧ ∀ x, U x = max ⟪x, e⟫ 0 := by
  set â : E (k + 1) := ‖a‖⁻¹ • a with hâdef
  have hâ : ‖â‖ = 1 := norm_smul_inv_norm ha
  set R := (ℝ ∙ (â - lastVec k))ᗮ.reflection with hRdef
  have hRa : R â = lastVec k := Submodule.reflection_sub (by rw [hâ, norm_lastVec])
  have hRl : R (lastVec k) = â := by rw [← hRa, Submodule.reflection_reflection]
  have hRR : ∀ y, R (R y) = y := fun y ↦ Submodule.reflection_reflection _ y
  set W : E (k + 1) → ℝ := U ∘ R with hWdef
  have hWinv : ∀ y (t : ℝ), W (y + t • lastVec k) = W y := by
    intro y t
    simp only [hWdef, Function.comp_apply, map_add, map_smul, hRl, hâdef, smul_smul]
    exact hinv _ _
  set v : E k → ℝ := W ∘ (projInit k).adjoint with hvdef
  have hWv : ∀ y, W y = v (projInit k y) := by
    intro y
    conv_lhs => rw [← adjoint_projInit_add_smul_lastVec y]
    exact hWinv _ _
  have hWeq : W = fun x ↦ v (projInit k x) := funext hWv
  have hvc : Continuous v := (hc.comp R.continuous).comp (projInit k).adjoint.continuous
  have hvmin : IsLocalEnergyMinimizer univ (fun _ ↦ 1) v :=
    isLocalEnergyMinimizer_of_prod_invariant
      (hWeq ▸ isLocalEnergyMinimizer_comp_linearIsometry R hmin)
  have hvhom : ∀ r : ℝ, 0 < r → ∀ x, v (r • x) = r * v x := by
    intro r hr x
    simp only [hvdef, hWdef, Function.comp_apply, map_smul, hhom r hr]
  have hvne : ¬ v =ᵐ[volume] 0 := by
    intro h
    have h0 := congrFun ((Continuous.ae_eq_iff_eq volume hvc continuous_const).1 h)
      (projInit k (R hpos.choose))
    rw [← hWv] at h0
    simp only [hWdef, Function.comp_apply, hRR] at h0
    exact (ne_of_gt hpos.choose_spec) h0
  obtain ⟨e', he', hflat⟩ := flat_of_flatAE_of_continuous hvc
    (hlow v (Filter.Eventually.of_forall fun x ↦ hnn _) hvmin (oneHomogeneousAE_of_forall hvhom)
      hvne)
  refine ⟨R ((projInit k).adjoint e'), by rw [LinearIsometryEquiv.norm_map, norm_projInit_adjoint,
    he'], fun x ↦ ?_⟩
  have hx : U x = W (R x) := by simp only [hWdef, Function.comp_apply, hRR]
  rw [hx, hWv, hflat, ← ContinuousLinearMap.adjoint_inner_right,
    ← LinearIsometryEquiv.inner_map_map R x, hRR]

/-- **Flat blow-ups off the vertex.** If the homogeneous minimizers in `ℝᵏ` are flat, then at a
free-boundary point `x₀ ≠ 0` of a continuous, nonnegative, one-homogeneous global minimizer in
`ℝ^{k+1}`, `k ≥ 1`, some half-space solution is a blow-up limit. -/
theorem exists_flat_blowup {k : ℕ} (hk : 1 ≤ k) (hlow : HomogeneousMinimizersFlatIn k)
    {u : E (k + 1) → ℝ} (hc : Continuous u) (hnn : ∀ x, 0 ≤ u x)
    (hmin : IsLocalEnergyMinimizer univ (fun _ ↦ 1) u)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x, u (r • x) = r * u x) {x₀ : E (k + 1)}
    (hx₀ : x₀ ∈ freeBoundary u univ) (h0 : x₀ ≠ 0) :
    ∃ e : E (k + 1), ‖e‖ = 1 ∧ IsBlowupLimit u x₀ (fun y ↦ max ⟪y, e⟫ 0) := by
  set r : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1) with hrdef
  have hr : ∀ j, 0 < r j := fun j ↦ Nat.one_div_pos_of_nat
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, hφ, U₀, L, hU₀L, hconv, hU₀min, hU₀nn, -, hfb, hU₀hom⟩ :=
    exists_blowup_limit_homogeneous (by omega) isOpen_univ hc.continuousOn (fun y _ ↦ hnn y)
      hmin hx₀ hr hr₀
  have hbl : IsBlowupLimit u x₀ U₀ :=
    ⟨r ∘ φ, fun j ↦ hr _, hr₀.comp hφ.tendsto_atTop, hconv⟩
  have hU₀pos : ∃ y, 0 < U₀ y := by
    by_contra hne
    push Not at hne
    have hempty : posSet U₀ univ = ∅ :=
      eq_empty_of_forall_notMem fun y hy ↦ (hne y).not_gt hy.2
    have := hfb.1
    rw [hempty, frontier_empty] at this
    exact this
  obtain ⟨e, he, hU₀⟩ := flat_of_translation_invariant hlow hU₀L.continuous hU₀nn hU₀hom hU₀min
    hU₀pos h0 (blowup_translation_invariant_of_minimizer hc hnn hmin hhom hx₀ hbl)
  refine ⟨e, he, ?_⟩
  have hfun : U₀ = fun y ↦ max ⟪y, e⟫ 0 := funext hU₀
  exact hfun ▸ hbl

/-! ### Iterated factors -/

/-- Keep the first `m` coordinates, `ℝ^{m+j} → ℝ^m`. -/
def projFirst (m j : ℕ) : E (m + j) →L[ℝ] E m :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap ∘ₗ
      LinearMap.funLeft ℝ ℝ (Fin.castAdd j : Fin m → Fin (m + j)) ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin (m + j) → ℝ)).toLinearMap)

@[simp] theorem projFirst_apply {m j : ℕ} (z : E (m + j)) (a : Fin m) :
    projFirst m j z a = z (Fin.castAdd j a) := rfl

/-- **Iterated factor minimality.** If `z ↦ w(z₁, …, z_m)` is a global minimizer in `ℝ^{m+j}`,
then `w` is a global minimizer in `ℝ^m`. -/
theorem isLocalEnergyMinimizer_of_comp_projFirst {m : ℕ} :
    ∀ (j : ℕ) {w : E m → ℝ},
      IsLocalEnergyMinimizer univ (fun _ ↦ 1) (fun z : E (m + j) ↦ w (projFirst m j z)) →
        IsLocalEnergyMinimizer univ (fun _ ↦ 1) w
  | 0, w, h => by
    have : (fun z : E (m + 0) ↦ w (projFirst m 0 z)) = w := by
      funext z
      congr 1
    rwa [this] at h
  | j + 1, w, h => by
    refine isLocalEnergyMinimizer_of_comp_projFirst j
      (isLocalEnergyMinimizer_of_prod_invariant (k := m + j) ?_)
    have : (fun z : E (m + (j + 1)) ↦ w (projFirst m (j + 1) z)) =
        fun z : E (m + j + 1) ↦ w (projFirst m j (projInit (m + j) z)) := by
      funext z
      congr 1
    rwa [this] at h

/-- Global minimality is invariant under linear isometric isomorphisms `ℝⁿ ≃ ℝⁿ'`. -/
theorem isLocalEnergyMinimizer_comp_linearIsometryEquiv {n n' : ℕ} (h : n = n')
    (T : E n ≃ₗᵢ[ℝ] E n') {v : E n' → ℝ} (hv : IsLocalEnergyMinimizer univ (fun _ ↦ 1) v) :
    IsLocalEnergyMinimizer univ (fun _ ↦ 1) (v ∘ T) := by
  subst h
  exact isLocalEnergyMinimizer_comp_linearIsometry T hv

/-! ### Splitting along a subspace -/

section Subspace

variable {d : ℕ} (V : Submodule ℝ (E d))

/-- A function invariant along `V` only depends on the projection onto `Vᗮ`. -/
theorem eq_comp_starProjection_of_invariant {U : E d → ℝ}
    (hinv : ∀ x, ∀ v ∈ V, U (x + v) = U x) (x : E d) :
    U x = U (Vᗮ.starProjection x) := by
  have hmem : x - Vᗮ.starProjection x ∈ V := by
    have := Vᗮ.sub_starProjection_mem_orthogonal x
    rwa [Submodule.orthogonal_orthogonal] at this
  conv_lhs => rw [← add_sub_cancel (Vᗮ.starProjection x) x]
  exact hinv _ _ hmem

/-- **Cone splitting along a subspace.** Let `U` be a global minimizer in `ℝᵈ` invariant under
translations along a subspace `V`, and `b` an orthonormal basis of `Vᗮ`, `m = dim Vᗮ`. Then
`U = w ∘ b.repr ∘ P_{Vᗮ}` with `w = U ∘ b.repr⁻¹` a global minimizer in `ℝ^m`, and
`m + dim V = d`. -/
theorem exists_isLocalEnergyMinimizer_factor {U : E d → ℝ}
    (hmin : IsLocalEnergyMinimizer univ (fun _ ↦ 1) U)
    (hinv : ∀ x, ∀ v ∈ V, U (x + v) = U x) :
    ∃ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ Vᗮ), m + finrank ℝ V = d ∧
      (∀ x, U x = U (b.repr.symm (b.repr (Vᗮ.orthogonalProjectionOnto x)))) ∧
      IsLocalEnergyMinimizer univ (fun _ ↦ 1) (fun y : E m ↦ U (b.repr.symm y)) := by
  set m := finrank ℝ Vᗮ
  set j := finrank ℝ Vᗮᗮ
  have hdim : m + j = d := by
    have := Submodule.finrank_add_finrank_orthogonal Vᗮ
    rwa [finrank_euclideanSpace_fin] at this
  have hj : j = finrank ℝ V := by
    change finrank ℝ Vᗮᗮ = _
    rw [Submodule.orthogonal_orthogonal]
  let bW : OrthonormalBasis (Fin m) ℝ Vᗮ := stdOrthonormalBasis ℝ Vᗮ |>.reindex
    (finCongr rfl)
  let bV : OrthonormalBasis (Fin j) ℝ Vᗮᗮ := (stdOrthonormalBasis ℝ Vᗮᗮ).reindex (finCongr rfl)
  let T : E d ≃ₗᵢ[ℝ] E (m + j) :=
    (Vᗮ.orthogonalDecomposition.trans (bW.prod bV).repr).trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv)
  have hT : ∀ x a, T x (Fin.castAdd j a) = bW.repr (Vᗮ.orthogonalProjectionOnto x) a := by
    intro x a
    simp [T, LinearIsometryEquiv.piLpCongrLeft_apply, OrthonormalBasis.repr_apply_apply,
      WithLp.prod_inner_apply]
  have hproj : ∀ x, U x = U (bW.repr.symm (bW.repr (Vᗮ.orthogonalProjectionOnto x))) := by
    intro x
    rw [LinearIsometryEquiv.symm_apply_apply, Submodule.coe_orthogonalProjectionOnto_apply]
    exact eq_comp_starProjection_of_invariant V hinv x
  refine ⟨m, bW, hj ▸ hdim, hproj, ?_⟩
  refine isLocalEnergyMinimizer_of_comp_projFirst j ?_
  have hcomp := isLocalEnergyMinimizer_comp_linearIsometryEquiv hdim T.symm hmin
  convert hcomp using 1
  funext z
  simp only [Function.comp_apply]
  rw [hproj (T.symm z)]
  congr 3
  ext a
  rw [projFirst_apply, ← hT, LinearIsometryEquiv.apply_symm_apply]

/-- **Flatness of a cone invariant along a subspace.** A continuous, nonnegative, nonzero,
one-homogeneous global minimizer in `ℝᵈ` that is invariant along a subspace `V` is flat,
provided the homogeneous minimizers in `ℝ^{d - dim V}` are. -/
theorem flat_of_invariant_subspace {U : E d → ℝ} (hc : Continuous U) (hnn : ∀ x, 0 ≤ U x)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x, U (r • x) = r * U x)
    (hmin : IsLocalEnergyMinimizer univ (fun _ ↦ 1) U) (hpos : ∃ y, 0 < U y)
    (hinv : ∀ x, ∀ v ∈ V, U (x + v) = U x)
    (hlow : HomogeneousMinimizersFlatIn (d - finrank ℝ V)) :
    ∃ e : E d, ‖e‖ = 1 ∧ ∀ x, U x = max ⟪x, e⟫ 0 := by
  obtain ⟨m, b, hdim, hfac, hwmin⟩ := exists_isLocalEnergyMinimizer_factor V hmin hinv
  obtain rfl : m = d - finrank ℝ V := by omega
  set w : E (d - finrank ℝ V) → ℝ := fun y ↦ U (b.repr.symm y) with hw
  have hwc : Continuous w := hc.comp (continuous_subtype_val.comp b.repr.symm.continuous)
  have hwhom : ∀ r : ℝ, 0 < r → ∀ y, w (r • y) = r * w y := by
    intro r hr y
    simp only [hw, map_smul, Submodule.coe_smul, hhom r hr]
  have hwne : ¬ w =ᵐ[volume] 0 := by
    intro h
    have h0 := congrFun ((Continuous.ae_eq_iff_eq volume hwc continuous_const).1 h)
      (b.repr (Vᗮ.orthogonalProjectionOnto hpos.choose))
    exact (ne_of_gt hpos.choose_spec) ((hfac _).trans h0)
  obtain ⟨e', he', hflat⟩ := flat_of_flatAE_of_continuous hwc
    (hlow w (Filter.Eventually.of_forall fun y ↦ hnn _) hwmin (oneHomogeneousAE_of_forall hwhom)
      hwne)
  refine ⟨(b.repr.symm e' : E d), by
    rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map, he'],
    fun x ↦ ?_⟩
  have key : ⟪b.repr (Vᗮ.orthogonalProjectionOnto x), e'⟫ = ⟪x, (b.repr.symm e' : E d)⟫ := by
    rw [← LinearIsometryEquiv.inner_map_map b.repr.symm, LinearIsometryEquiv.symm_apply_apply]
    change ⟪(Vᗮ.orthogonalProjectionOnto x : E d), (b.repr.symm e' : E d)⟫ = _
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (b.repr.symm e').2]
  rw [hfac x]
  change w _ = _
  rw [hflat, key]

end Subspace

end EllipticBernoulli
