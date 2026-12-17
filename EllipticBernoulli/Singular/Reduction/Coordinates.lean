/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Basic.Setting
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The splitting `ℝ^{k+1} = ℝᵏ × ℝ`

Adapted from an earlier formalization by the same author.

Coordinates for the dimension reduction of Federer type (Weiss (1999); Velichkov (2023), Ch. 10):
dropping the last coordinate and splitting `ℝ^{k+1}` as `ℝᵏ × ℝ`.

## Main definitions

* `projInit k : ℝ^{k+1} →L ℝᵏ`: drop the last coordinate; `lastVec k` is the last basis vector.
* `splitLast k : ℝ^{k+1} ≃L ℝᵏ × ℝ`: the splitting off the last coordinate.

## Main results

* `adjoint_projInit_add_smul_lastVec`: `x = π†(π x) + x_last e_last`.
* `measurePreserving_splitLast`: the splitting maps Lebesgue measure to the product measure.
* `inner_eq_splitLast`, `norm_sq_eq_splitLast`.

## References

* G. S. Weiss, *Partial regularity for a minimum problem with free boundary*, J. Geom. Anal. 9
  (1999), no. 2, 317–326.
* B. Velichkov, *Regularity of the One-phase Free Boundaries*, Lecture Notes of the Unione
  Matematica Italiana 28, Springer, 2023, Chapter 10.
-/

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public noncomputable section

namespace EllipticBernoulli

/-! ### Dropping the last coordinate -/

section Coordinates

variable {k : ℕ}

/-- Drop the last coordinate, `ℝ^{k+1} → ℝ^k`. -/
def projInit (k : ℕ) : E (k + 1) →L[ℝ] E k :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toLinearMap ∘ₗ
      LinearMap.funLeft ℝ ℝ (Fin.castSucc : Fin k → Fin (k + 1)) ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin (k + 1) → ℝ)).toLinearMap)

@[simp] theorem projInit_apply (x : E (k + 1)) (i : Fin k) :
    projInit k x i = x (Fin.castSucc i) := rfl

/-- The last basis vector of `ℝ^{k+1}`. -/
def lastVec (k : ℕ) : E (k + 1) := EuclideanSpace.single (Fin.last k) 1

theorem norm_lastVec : ‖lastVec k‖ = 1 := by
  simp [lastVec]

theorem projInit_single_castSucc (i : Fin k) :
    projInit k (EuclideanSpace.single (Fin.castSucc i) (1 : ℝ)) = EuclideanSpace.single i 1 := by
  ext j
  simp [PiLp.single_apply]

theorem projInit_lastVec : projInit k (lastVec k) = 0 := by
  ext j
  simp only [projInit_apply, lastVec, PiLp.single_apply, PiLp.zero_apply]
  exact ite_eq_right (Fin.castSucc_ne_last j)

/-- The adjoint `π†` of `π = projInit k` is the embedding `v ↦ (v, 0)`. -/
theorem projInit_adjoint_apply (v : E k) : projInit k ((projInit k).adjoint v) = v := by
  ext i
  have h := (projInit k).adjoint_inner_left (EuclideanSpace.single (Fin.castSucc i) (1 : ℝ)) v
  rw [projInit_single_castSucc, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right] at h
  simpa using h

theorem projInit_adjoint_apply_last (v : E k) : (projInit k).adjoint v (Fin.last k) = 0 := by
  have h := (projInit k).adjoint_inner_left (lastVec k) v
  rw [projInit_lastVec, inner_zero_right, lastVec, EuclideanSpace.inner_single_right] at h
  simpa using h

theorem norm_projInit_adjoint (v : E k) : ‖(projInit k).adjoint v‖ = ‖v‖ := by
  have h : ‖(projInit k).adjoint v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ContinuousLinearMap.adjoint_inner_left, projInit_adjoint_apply]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- `x = π†(π x) + x_last e_last`. -/
theorem adjoint_projInit_add_smul_lastVec (x : E (k + 1)) :
    (projInit k).adjoint (projInit k x) + x (Fin.last k) • lastVec k = x := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [projInit_adjoint_apply_last, lastVec]
  · have h := congrArg (fun y : E k ↦ y j) (projInit_adjoint_apply (projInit k x))
    simp only [projInit_apply] at h
    simp [h, lastVec, Fin.castSucc_ne_last]

end Coordinates

/-! ### Splitting off the last coordinate -/

section Split

variable (k : ℕ)

/-- The linear equivalence `ℝ^{k+1} ≃ ℝᵏ × ℝ`, `x ↦ (x₁, …, x_k; x_{k+1})`. -/
def splitLastLinear : E (k + 1) ≃ₗ[ℝ] E k × ℝ where
  toFun x := (projInit k x, x (Fin.last k))
  invFun p := WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (WithLp.ofLp p.1) p.2)
  map_add' x y := by ext <;> simp
  map_smul' a x := by ext <;> simp
  left_inv x := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp
  right_inv p := by
    ext i
    · simp
    · simp

/-- The splitting `ℝ^{k+1} ≃ ℝᵏ × ℝ` as a continuous linear equivalence. -/
def splitLast : E (k + 1) ≃L[ℝ] E k × ℝ :=
  (splitLastLinear k).toContinuousLinearEquiv

variable {k}

@[simp]
theorem splitLast_apply_fst (x : E (k + 1)) : (splitLast k x).1 = projInit k x := rfl

@[simp]
theorem splitLast_apply_snd (x : E (k + 1)) : (splitLast k x).2 = x (Fin.last k) := rfl

@[simp]
theorem splitLast_symm_apply_castSucc (p : E k × ℝ) (i : Fin k) :
    (splitLast k).symm p (Fin.castSucc i) = p.1 i := by
  change Fin.snoc (α := fun _ ↦ ℝ) (WithLp.ofLp p.1) p.2 (Fin.castSucc i) = _
  simp

@[simp]
theorem splitLast_symm_apply_last (p : E k × ℝ) : (splitLast k).symm p (Fin.last k) = p.2 := by
  change Fin.snoc (α := fun _ ↦ ℝ) (WithLp.ofLp p.1) p.2 (Fin.last k) = _
  simp

@[simp]
theorem projInit_splitLast_symm (p : E k × ℝ) : projInit k ((splitLast k).symm p) = p.1 := by
  ext i
  simp

/-- The inner product splits as the sum of the inner products of the factors. -/
theorem inner_eq_splitLast (x y : E (k + 1)) :
    ⟪x, y⟫ = ⟪(splitLast k x).1, (splitLast k y).1⟫ + (splitLast k x).2 * (splitLast k y).2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_castSucc, splitLast_apply_fst, splitLast_apply_snd,
    projInit_apply, RCLike.inner_apply, conj_trivial]
  ring

theorem norm_sq_eq_splitLast (x : E (k + 1)) :
    ‖x‖ ^ 2 = ‖(splitLast k x).1‖ ^ 2 + (splitLast k x).2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq_splitLast, sq]

/-- **Fubini coordinates.** The splitting `ℝ^{k+1} ≃ ℝᵏ × ℝ` maps Lebesgue measure to the
product measure. -/
theorem measurePreserving_splitLast :
    MeasurePreserving (splitLast k) volume
      ((volume : Measure (E k)).prod (volume : Measure ℝ)) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (k + 1))
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
  rw [Measure.volume_eq_prod] at h2
  have h3 := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (Fin k → ℝ)))
  have h4 := (MeasurePreserving.symm _
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k))).prod
    (MeasurePreserving.id (volume : Measure ℝ))
  have h := h4.comp (h3.comp (h2.comp h1))
  convert h using 1
  funext x
  ext i
  · simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.init]
  · simp [MeasurableEquiv.piFinSuccAbove_apply]

theorem measurePreserving_splitLast_symm :
    MeasurePreserving (splitLast k).symm ((volume : Measure (E k)).prod (volume : Measure ℝ))
      volume :=
  MeasurePreserving.symm (splitLast k).toHomeomorph.toMeasurableEquiv measurePreserving_splitLast

end Split

end EllipticBernoulli
