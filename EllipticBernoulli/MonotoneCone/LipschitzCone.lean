/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.MonotoneCone
public import EllipticBernoulli.MonotoneCone.LipschitzConeBasic
import EllipticBernoulli.MonotoneCone.LipschitzConeBlowup
import EllipticBernoulli.MonotoneCone.LipschitzConeFlat
import EllipticBernoulli.Singular.Reduction.OneDim
import EllipticBernoulli.Singular.Reduction.Homogeneity

/-!
# Lipschitz cones are flat

`lipschitzConeFlatIn : ∀ d, LipschitzConeFlatIn d`: every nonzero, nonnegative, continuous,
one-homogeneous global minimizer of `∫ |∇v|² + 1_{v>0}` in `ℝᵈ` which is monotone along `e` and
whose positive phase is invariant under translations by an open convex cone `Γ ∋ e` is a
half-plane solution `(x · ν)⁺`. Moreover `a · ν > 0` for every `a ∈ Γ`
(`IsLipschitzCone.inner_pos_of_mem`, `LipschitzConeFlatIn.inner_pos`).

Proof by induction on `d`. The case `d = 0` is vacuous, and `d = 1` is the one-dimensional
classification of homogeneous minimizers. For `d ≥ 2`, blow-ups at free-boundary points `y ≠ 0` are
Lipschitz cones invariant along `y`, hence flat by the induction hypothesis after factoring out `y`
(`IsLipschitzCone.hasOneSidedCharts`); so every such `y` has a smooth one-sided chart
(Kinderlehrer–Nirenberg), and the Hopf/Robin ratio argument concludes
(`IsLipschitzCone.flat_of_hasOneSidedCharts`).

This replaces Caffarelli's Harnack-inequality approach (L. Caffarelli, *A Harnack inequality
approach to the regularity of free boundaries. Part I: Lipschitz free boundaries are `C^{1,α}`*,
Rev. Mat. Iberoam. 3 (1987), 139–162) for cones. The proof is new; it follows the approach of
D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
(2011), 538–555, and of the dimension reduction in G. S. Weiss, *Partial regularity for a minimum
problem with free boundary*, J. Geom. Anal. 9 (1999), 317–326.
-/

open Set Filter Topology Metric InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace

public section

namespace EllipticBernoulli

variable {d : ℕ}

namespace IsLipschitzCone

variable {U : E d → ℝ} {e : E d} {Γ : Set (E d)}

/-- If a Lipschitz cone is the half-plane solution `(x · ν)⁺`, then `a · ν > 0` on `Γ`. -/
theorem inner_pos_of_mem (hU : IsLipschitzCone U e Γ) {ν : E d}
    (hν : ∀ x, U x = max ⟪x, ν⟫ 0) {a : E d} (ha : a ∈ Γ) : 0 < ⟪a, ν⟫ := by
  have h := hU.pos_of_mem ha
  rw [hν] at h
  by_contra hle
  push Not at hle
  rw [max_eq_right hle] at h
  exact lt_irrefl _ h

end IsLipschitzCone

private theorem lipschitzConeFlatIn_zero : LipschitzConeFlatIn 0 := by
  refine lipschitzConeFlatIn_iff.2 fun {U e Γ} hU ↦ ?_
  obtain ⟨x, hx⟩ := hU.exists_pos
  rw [Subsingleton.elim x 0, hU.apply_zero] at hx
  exact absurd hx (lt_irrefl _)

private theorem lipschitzConeFlatIn_one : LipschitzConeFlatIn 1 := by
  refine lipschitzConeFlatIn_iff.2 fun {U e Γ} hU ↦ ?_
  refine flat_of_flatAE_of_continuous hU.continuous
    (homogeneousMinimizersFlatIn_one U (Eventually.of_forall hU.nonneg) hU.minimizer
      (oneHomogeneousAE_of_forall hU.homogeneous) fun h ↦ ?_)
  obtain ⟨x, hx⟩ := hU.exists_pos
  have h0 := congrFun ((Continuous.ae_eq_iff_eq volume hU.continuous continuous_const).1 h) x
  exact hx.ne' h0

/-- **Lipschitz cones are flat**, in every dimension. -/
theorem lipschitzConeFlatIn : ∀ d, LipschitzConeFlatIn d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.lt_or_ge d 2 with hd | hd
    · interval_cases d
      · exact lipschitzConeFlatIn_zero
      · exact lipschitzConeFlatIn_one
    · refine lipschitzConeFlatIn_iff.2 fun {U e Γ} hU ↦ ?_
      exact hU.flat_of_hasOneSidedCharts hd
        (hU.hasOneSidedCharts hd fun m hm ↦ ih m (by omega))

/-- **Lipschitz cones are flat, with the sign of the normal**: in the setting of
`LipschitzConeFlatIn`, `U = (x · ν)⁺` for a unit `ν` with `e · ν > 0`. -/
theorem exists_flat_inner_pos {U : E d → ℝ} {e : E d} {Γ : Set (E d)} (hc : Continuous U)
    (hnn : ∀ x, 0 ≤ U x) (hmin : IsLocalEnergyMinimizer univ (fun _ ↦ 1) U)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x, U (t • x) = t * U x) (hpos : ∃ x, 0 < U x) (hΓo : IsOpen Γ)
    (hΓc : Convex ℝ Γ) (hΓ : ∀ t : ℝ, 0 < t → ∀ a ∈ Γ, t • a ∈ Γ) (he : e ∈ Γ)
    (hinv : ∀ x, 0 < U x → ∀ a ∈ Γ, 0 < U (x + a))
    (hmono : ∀ x, ∀ s : ℝ, 0 ≤ s → U x ≤ U (x + s • e)) :
    ∃ ν : E d, ‖ν‖ = 1 ∧ (∀ x, U x = max ⟪x, ν⟫ 0) ∧ 0 < ⟪e, ν⟫ := by
  have hU : IsLipschitzCone U e Γ :=
    ⟨hc, hnn, hmin, hhom, hpos, hΓo, hΓc, hΓ, he, hinv, hmono⟩
  obtain ⟨ν, hν, hflat⟩ := lipschitzConeFlatIn_iff.1 (lipschitzConeFlatIn d) hU
  exact ⟨ν, hν, hflat, hU.inner_pos_of_mem hflat he⟩

/-- **Sign of the normal** (corollary of `lipschitzConeFlatIn`): if a cone as in
`LipschitzConeFlatIn` equals `(x · ν)⁺`, then `a · ν > 0` for every `a ∈ Γ`; in particular
`e · ν > 0`. -/
theorem LipschitzConeFlatIn.inner_pos {U : E d → ℝ} {e : E d} {Γ : Set (E d)}
    (hc : Continuous U) (hnn : ∀ x, 0 ≤ U x) (hmin : IsLocalEnergyMinimizer univ (fun _ ↦ 1) U)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x, U (t • x) = t * U x) (hpos : ∃ x, 0 < U x) (hΓo : IsOpen Γ)
    (hΓc : Convex ℝ Γ) (hΓ : ∀ t : ℝ, 0 < t → ∀ a ∈ Γ, t • a ∈ Γ) (he : e ∈ Γ)
    (hinv : ∀ x, 0 < U x → ∀ a ∈ Γ, 0 < U (x + a))
    (hmono : ∀ x, ∀ s : ℝ, 0 ≤ s → U x ≤ U (x + s • e)) {ν : E d}
    (hν : ∀ x, U x = max ⟪x, ν⟫ 0) {a : E d} (ha : a ∈ Γ) : 0 < ⟪a, ν⟫ :=
  IsLipschitzCone.inner_pos_of_mem ⟨hc, hnn, hmin, hhom, hpos, hΓo, hΓc, hΓ, he, hinv, hmono⟩
    hν ha

end EllipticBernoulli
