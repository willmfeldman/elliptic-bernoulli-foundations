/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Variational
public import EllipticBernoulli.Basic.Setting
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
import EllipticBernoulli.Viscosity.Calculus
import EllipticBernoulli.Harmonic.GradientEstimate
import EllipticBernoulli.Harmonic.Comparison
import EllipticBernoulli.Harmonic.BoundaryHarnack
import EllipticBernoulli.Harmonic.BoundaryHarnackCarleson
import EllipticBernoulli.MonotoneCone.NTA
import EllipticBernoulli.MonotoneCone.Toolkit
import EllipticBernoulli.MonotoneCone.ToolkitGradientLocal
import EllipticBernoulli.Singular.Lipschitz
import EllipticBernoulli.Viscosity.Basic
import EllipticBernoulli.Viscosity.Harmonic
import EllipticBernoulli.Variational.OneSided

/-!
# The rate `|∇u|² ≤ 1 + C u / R` near the free boundary

For a local minimizer `u` and a free-boundary point `P` with `B̄_{K R}(P)` in the domain,
`|∇u|² ≤ 1 + (C/R) u` in `{u > 0} ∩ B_{R/Λ}(P)`, with `C, K, Λ` depending only on `d`.

The function `S = (|∇u|² - 1)⁺` is subharmonic in `{u > 0}` (`Δ|∇u|² = 2 |D²u|² ≥ 0`), extends
continuously by `0` to the free boundary (`limsup |∇u| ≤ 1` there), and is bounded (Lipschitz
bound). The boundary Harnack comparison for subharmonic functions in the NTA patch of the
positive phase then gives `S ≤ C u`. This replaces the Fatou theorem and the Perron majorant of
De Silva–Jerison (2011), Step 2 of the proof of Theorem 1.3, by an interior argument.

## Main results

* `laplacian_sq_of_harmonicAt`, `laplacian_norm_gradient_sq_nonneg`.
* `exists_norm_fderiv_sq_le`.

## References

* D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
  (2011), no. 4, 538–555; arXiv:1009.4694.
* D. De Silva, O. Savin, *A short proof of boundary Harnack inequality*, J. Differential Equations
  269 (2020); arXiv:1909.00062.
-/

open Set Metric Filter Topology InnerProductSpace
open scoped ContDiff Laplacian Gradient

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- `Δ (f²) = 2 |∇f|²` at a point where `f` is harmonic. -/
theorem laplacian_sq_of_harmonicAt {f : E d → ℝ} {y : E d} (hf : HarmonicAt f y) :
    Δ (fun z ↦ f z ^ 2) y = 2 * ‖∇ f y‖ ^ 2 := by
  have hsq : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ 2) (f y) := contDiffAt_id.pow 2
  rw [laplacian_comp hsq hf.1, hf.2.eq_of_nhds]
  have h1 : deriv (fun t : ℝ ↦ t ^ 2) = fun t ↦ 2 * t := by
    funext t; simp
  rw [h1]
  have h2 : deriv (fun t : ℝ ↦ 2 * t) (f y) = 2 := by
    simp
  rw [h2]; simp

private theorem laplacian_finset_sum {ι : Type*} (s : Finset ι) {f : ι → E d → ℝ} {y : E d}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) y) :
    Δ (fun z ↦ ∑ i ∈ s, f i z) y = ∑ i ∈ s, Δ (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) y := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : ContDiffAt ℝ 2 (fun z ↦ ∑ i ∈ s, f i z) y :=
      ContDiffAt.sum fun i hi ↦ hfs i hi
    have e1 : (fun z ↦ ∑ i ∈ insert a s, f i z) = f a + fun z ↦ ∑ i ∈ s, f i z := by
      funext z; simp [Finset.sum_insert ha]
    rw [e1, hfa.laplacian_add hsum, ih hfs, Finset.sum_insert ha]

/-- **`|∇u|²` is subharmonic** for harmonic `u`: `Δ|∇u|² = 2 Σᵢ |∇∂ᵢu|² ≥ 0`. -/
theorem laplacian_norm_gradient_sq_nonneg {D : Set (E d)} (hD : IsOpen D) {u : E d → ℝ}
    (hu : HarmonicOnNhd u D) {y : E d} (hy : y ∈ D) :
    ContDiffAt ℝ 2 (fun z ↦ ‖∇ u z‖ ^ 2) y ∧ 0 ≤ Δ (fun z ↦ ‖∇ u z‖ ^ 2) y := by
  set b := stdOrthonormalBasis ℝ (E d)
  have hfun : (fun z ↦ ‖∇ u z‖ ^ 2) = fun z ↦ ∑ i, (fderiv ℝ u z (b i)) ^ 2 := by
    funext z; rw [sum_fderiv_basis_sq]
  have hharm : ∀ i, HarmonicAt (fun z ↦ fderiv ℝ u z (b i)) y := fun i ↦
    HarmonicOnNhd.fderiv_apply hD hu (b i) y hy
  have hc : ∀ i ∈ (Finset.univ : Finset (Fin _)),
      ContDiffAt ℝ 2 (fun z ↦ (fderiv ℝ u z (b i)) ^ 2) y := fun i _ ↦ (hharm i).1.pow 2
  rw [hfun]
  refine ⟨ContDiffAt.sum fun i hi ↦ hc i hi, ?_⟩
  rw [laplacian_finset_sum _ hc]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [laplacian_sq_of_harmonicAt (hharm i)]; positivity

/-- **The rate `|∇u|² ≤ 1 + (C/R) u` near the free boundary.** For `d ≥ 2` there are `K, Λ ≥ 1` and
`C ≥ 0` such that: if `u ≥ 0` is a continuous local minimizer in the open set `U`, `P` is a
free-boundary point, `R > 0` and `B̄_{K R}(P) ⊆ U`, then `‖Du(x)‖² ≤ 1 + (C/R) u(x)` for
`x ∈ {u > 0} ∩ B_{R/Λ}(P)`. -/
theorem exists_norm_fderiv_sq_le (hd : 2 ≤ d) :
    ∃ K Λ C : ℝ, 1 ≤ K ∧ 1 ≤ Λ ∧ 0 ≤ C ∧ ∀ (U : Set (E d)) (u : E d → ℝ) (P : E d) (R : ℝ),
      IsOpen U → ContinuousOn u U → (∀ y ∈ U, 0 ≤ u y) →
      IsLocalEnergyMinimizer U (fun _ ↦ 1) u → P ∈ frontier (posSet u U) → 0 < R →
      closedBall P (K * R) ⊆ U → ∀ x ∈ posSet u U ∩ ball P (R / Λ),
        ‖fderiv ℝ u x‖ ^ 2 ≤ 1 + C / R * u x := by
  obtain ⟨M, hM2, N, Kn, hKn, hnta⟩ := exists_isNTAPatch hd
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  obtain ⟨k, J₀, -, -, hk1, hk2, hka, hJ₀, -, -⟩ := exists_boundaryHarnack_constants d hM1 N
  obtain ⟨Cl, hCl, hlip⟩ := IsLocalEnergyMinimizer.lipschitzOnWith_of_eq_zero (d := d) (by omega)
  obtain ⟨cn, hcn, hnd⟩ := exists_mul_le_of_ball_subset_posSet hd
  obtain ⟨cc, hcc, hcork⟩ := exists_corkscrew hd
  set n₀ : ℝ := (N (48 * M) : ℝ) + 6 with hn₀
  have hn₀6 : 6 ≤ n₀ := by have := (Nat.cast_nonneg (N (48 * M)) : (0 : ℝ) ≤ _); linarith
  set H : ℝ := ((6 : ℝ) ^ d) ^ N (48 * M)
  set C₃ : ℝ := (2 * H + 1) * H ^ (J₀ + 2) with hC₃
  set K : ℝ := max Kn 4 with hK
  refine ⟨K, 3 * n₀, C₃ * Cl ^ 2 * (2 * n₀ * M / cn), le_max_of_le_right (by norm_num),
    by linarith, by positivity, ?_⟩
  intro U u P R hU hcu hu0 hmin hPfr hR hball x hx
  set s : ℝ := R / n₀ with hs
  have hs0 : 0 < s := by positivity
  have hsR : n₀ * s = R := by rw [hs]; field_simp
  have hKR : closedBall P (Kn * R) ⊆ U :=
    (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le)).trans hball
  have h4R : closedBall P (4 * R) ⊆ U :=
    (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le)).trans
      hball
  have hpatch := hnta U u P R hU hcu hu0 hmin hR hKR
  set D := posSet u U with hD
  have hDo : IsOpen D := isOpen_posSet hU hcu
  have hvisc : IsViscSolution U (fun _ ↦ 1) u :=
    IsLocalEnergyMinimizer.isViscSolution hU continuousOn_const (fun _ _ ↦ zero_le_one) hcu hu0
      hmin
  have hHarm : HarmonicOnNhd u D := IsViscSolution.harmonicOnNhd_posSet hU hvisc
  have hPU : P ∈ U := h4R (mem_closedBall_self (by positivity))
  have hPD : P ∉ D := fun h ↦ (hDo.frontier_eq ▸ hPfr).2 h
  have hP0 : u P = 0 := le_antisymm (not_lt.1 fun h ↦ hPD ⟨hPU, h⟩) (hu0 P hPU)
  -- the subharmonic function `S = (|Du|² - 1)⁺` on `D`, `0` off `D`
  set S : E d → ℝ := D.indicator fun z ↦ max (‖fderiv ℝ u z‖ ^ 2 - 1) 0 with hS
  have hgrad : ∀ z, ‖∇ u z‖ = ‖fderiv ℝ u z‖ := fun z ↦ by
    rw [gradient, LinearIsometryEquiv.norm_map]
  have hSsub : IsViscSubharmonicOn S (D ∩ ball P R) := by
    have h1 : IsViscSubharmonicOn (fun z ↦ ‖∇ u z‖ ^ 2 - 1) D := by
      refine isViscSubharmonicOn_of_laplacian_nonneg hDo (fun z hz ↦ ?_) (fun z hz ↦ ?_)
      · exact ((laplacian_norm_gradient_sq_nonneg hDo hHarm hz).1.sub
          contDiffAt_const).contDiffWithinAt
      · have h := laplacian_norm_gradient_sq_nonneg hDo hHarm hz
        have hfun : (fun w : E d ↦ ‖∇ u w‖ ^ 2 - 1) =
            (fun w : E d ↦ ‖∇ u w‖ ^ 2) + fun _ ↦ (-1 : ℝ) := by
          funext w; simp [sub_eq_add_neg]
        rw [hfun, h.1.laplacian_add contDiffAt_const, laplacian_const, Pi.zero_apply, add_zero]
        exact h.2
    have h2 := IsViscSubharmonicOn.max_zero (D := D) hDo (by rwa [inter_self])
      (fun z hz ↦ absurd hz.1 hz.2)
    refine IsViscSubharmonicOn.congr
      (IsViscSubharmonicOn.mono h2 (hDo.inter isOpen_ball) inter_subset_left) fun z hz ↦ ?_
    simp only [hS, indicator_of_mem hz.1, hgrad]
  -- continuity of `S` on `U`
  have hScont : ContinuousOn S U := by
    intro z hzU
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hzD : z ∈ D
    · have hfd : ContinuousAt (fun z ↦ ‖fderiv ℝ u z‖) z :=
        ((hHarm z hzD).1.fderiv_right (m := 1) (by norm_num)).continuousAt.norm
      have hcont : ContinuousAt (fun z ↦ max (‖fderiv ℝ u z‖ ^ 2 - 1) 0) z :=
        ((hfd.pow 2).sub continuousAt_const).max continuousAt_const
      exact hcont.congr (Filter.eventuallyEq_of_mem (hDo.mem_nhds hzD)
        fun y hy ↦ by simp only [hS, indicator_of_mem hy])
    · have hz0 : u z = 0 := le_antisymm (not_lt.1 fun h ↦ hzD ⟨hzU, h⟩) (hu0 z hzU)
      rw [Metric.continuousAt_iff']
      intro η hη
      set η' : ℝ := min (η / 4) 1
      have hη' : 0 < η' := lt_min (by positivity) one_pos
      filter_upwards [eventually_norm_gradient_le_one_add hd hU hcu hu0 hmin hzU hz0 hη']
        with y hy
      rw [show S z = 0 from indicator_of_notMem hzD _, dist_zero_right, Real.norm_eq_abs]
      by_cases hyD : y ∈ D
      · rw [hS, indicator_of_mem hyD, abs_of_nonneg (le_max_right _ _)]
        have h := hy hyD.2
        rw [hgrad] at h
        have hη1 : η' ≤ 1 := min_le_right _ _
        have hη4 : η' ≤ η / 4 := min_le_left _ _
        have hsq : ‖fderiv ℝ u y‖ ^ 2 - 1 ≤ 3 * η' := by nlinarith [norm_nonneg (fderiv ℝ u y)]
        exact max_lt (by linarith) hη
      · rw [hS, indicator_of_notMem hyD, abs_zero]; exact hη
  -- the bound `m` on `D ∩ ball P s`
  obtain ⟨hlipP, -⟩ := hlip U u P R hU hcu hu0 hmin hR hP0 ((closedBall_subset_closedBall
    (by linarith)).trans h4R)
  have hm : ∀ z ∈ D ∩ ball P s, S z ≤ Cl ^ 2 := by
    intro z hz
    have hzb : z ∈ ball P (R / 2) := ball_subset_ball (by
      rw [hs, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith) hz.2
    have hnorm : ‖fderiv ℝ u z‖ ≤ Cl := by
      have := norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hzb) hlipP
      rwa [Real.coe_toNNReal _ hCl] at this
    rw [hS, indicator_of_mem hz.1]
    refine max_le ?_ (by positivity)
    nlinarith [norm_nonneg (fderiv ℝ u z)]
  -- a reference point: the corkscrew of the patch at scale `s / 2`
  have hsR' : s / 2 < R := by rw [← hsR]; nlinarith
  obtain ⟨y, hyP, hyb⟩ := hpatch.corkscrew P ⟨hPfr, mem_ball_self hR⟩ (s / 2) (by positivity)
    hsR'
  have hyD : y ∈ D := hyb (mem_ball_self (by positivity))
  have hyinf : s / 2 / M ≤ infDist y Dᶜ := by
    refine (le_infDist ⟨P, hPD⟩).2 fun z hz ↦ ?_
    by_contra h; push Not at h
    exact hz (hyb (by rw [mem_ball, dist_comm]; exact h))
  have hyd : s / (8 * M) < infDist y Dᶜ := by
    refine lt_of_lt_of_le ?_ hyinf
    rw [div_div s 2 M]
    exact div_lt_div_of_pos_left hs0 (by positivity : (0 : ℝ) < 2 * M) (by linarith)
  -- non-degeneracy at `y`
  have hyU : closedBall y (s / 2 / M) ⊆ U := by
    refine (closedBall_subset_closedBall' ?_).trans h4R
    have : s / 2 / M ≤ s / 2 := div_le_self (by positivity) hM1
    have : s ≤ R := by rw [← hsR]; nlinarith
    linarith [mem_ball.1 hyP]
  have huy : cn * (s / 2 / M) ≤ u y := hnd U u y (s / 2 / M) hU hcu hu0 hmin (by positivity)
    hyb hyU
  -- the comparison
  have hsR1 : (N (48 * M) + 6) * s ≤ R := by rw [← hn₀, hsR]
  have hcomp := hpatch.comparison (by omega) hM1 hPD hk1 hk2 hka hJ₀ hsR1
    (hcu.mono ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by
      nlinarith))).trans h4R)) (hHarm.mono inter_subset_left)
    (fun z hz ↦ hu0 z ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by
      nlinarith))).trans h4R hz))
    (hScont.mono ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by
      nlinarith))).trans h4R)) hSsub (fun z hz ↦ by simp [hS, indicator_of_notMem hz.2])
    (sq_nonneg Cl) hm ⟨hyD, mem_ball.2 (by linarith [mem_ball.1 hyP])⟩ hyd
  have hxs : x ∈ D ∩ ball P (s / 3) := ⟨hx.1, by
    rw [mem_ball]; have := mem_ball.1 hx.2
    rw [hs, div_div]; rwa [show 3 * n₀ = n₀ * 3 by ring] at this⟩
  have hc := hcomp x hxs
  rw [← hC₃] at hc
  -- conclude
  have hSx : ‖fderiv ℝ u x‖ ^ 2 - 1 ≤ S x := by
    rw [hS, indicator_of_mem hx.1]; exact le_max_left _ _
  have hux : 0 ≤ u x := hu0 x hx.1.1
  have hpos : 0 < cn * (s / 2 / M) := by positivity
  have h1 : S x ≤ C₃ * Cl ^ 2 * u x / (cn * (s / 2 / M)) := by
    rw [le_div_iff₀ hpos]
    have hS0 : 0 ≤ S x := by rw [hS, indicator_of_mem hx.1]; exact le_max_right _ _
    nlinarith
  have h2 : C₃ * Cl ^ 2 * u x / (cn * (s / 2 / M)) =
      C₃ * Cl ^ 2 * (2 * n₀ * M / cn) / R * u x := by
    rw [← hsR]; field_simp
  linarith

end EllipticBernoulli
