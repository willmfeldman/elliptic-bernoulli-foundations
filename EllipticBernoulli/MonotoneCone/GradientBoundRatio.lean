/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.MonotoneCone.GradientBoundChain
public import EllipticBernoulli.Defs.Variational
import EllipticBernoulli.MonotoneCone.NTA
import EllipticBernoulli.Harmonic.BoundaryHarnack
import EllipticBernoulli.Viscosity.Basic
import EllipticBernoulli.Viscosity.Harmonic
import EllipticBernoulli.Variational.OneSided

/-!
# Boundary Harnack comparison on a sub-cylinder

Let `u` be a local minimizer in `C_L = cylinder e 1 L` whose positive phase is the strict
supergraph of `φ`, `|φ| ≤ L - 1`, and let `f ≥ 0` be continuous on
`B = cylinder e (9/10) (L - 1/2)`, harmonic in `B ∩ {u > 0}` and zero on `B ∩ {u = 0}`. Then
`f / u` is comparable to its value at `x₁ = (L - 5/8) e` on `cylinder e (3/4) (L - 3/4) ∩ {u > 0}`,
with a constant depending only on `d` and `L` (De Silva–Jerison (2011), Corollary 2.8).

Near the free boundary this is the local boundary Harnack principle in the NTA patch of the
positive phase (De Silva–Savin's local form of the Jerison–Kenig theorem), at a corkscrew point;
the corkscrew point and points far from the free boundary are joined to `x₁` by the Harnack chains
of `exists_harnack_cylinder`. No NTA domain between cylinders is constructed.

## Main results

* `exists_ratio_cylinder`.

## References

* D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
  (2011), no. 4, 538–555; arXiv:1009.4694.
* D. De Silva, O. Savin, *A short proof of boundary Harnack inequality*, J. Differential Equations
  269 (2020); arXiv:1909.00062.
-/

open Set Metric InnerProductSpace

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- **Boundary Harnack comparison on a sub-cylinder** (De Silva–Jerison (2011), Corollary 2.8, for
minimizers with a supergraph positive phase). For `d ≥ 2` and `L ≥ 2` there is `A ≥ 1` such that,
with `x₁ = (L - 5/8) e`: `f x · u x₁ ≤ A u x · f x₁` and `u x · f x₁ ≤ A f x · u x₁` at every
`x ∈ cylinder e (3/4) (L - 3/4)` with `u x > 0`. -/
theorem exists_ratio_cylinder (hd : 2 ≤ d) {L : ℝ} (hL : 2 ≤ L) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {u : E d → ℝ} {e : E d} {φ f : E d → ℝ}, ‖e‖ = 1 →
      ContinuousOn u (cylinder e 1 L) → (∀ x ∈ cylinder e 1 L, 0 ≤ u x) →
      IsLocalEnergyMinimizer (cylinder e 1 L) (fun _ ↦ 1) u →
      (∀ x (s : ℝ), φ (x + s • e) = φ x) → (∀ x ∈ cylinder e 1 L, |φ x| ≤ L - 1) →
      (∀ x ∈ cylinder e 1 L, 0 < u x ↔ φ x < inner ℝ x e) →
      ContinuousOn f (cylinder e (9 / 10) (L - 1 / 2)) →
      HarmonicOnNhd f {x ∈ cylinder e (9 / 10) (L - 1 / 2) | φ x < inner ℝ x e} →
      (∀ x ∈ cylinder e (9 / 10) (L - 1 / 2), 0 ≤ f x) →
      (∀ x ∈ cylinder e (9 / 10) (L - 1 / 2), inner ℝ x e ≤ φ x → f x = 0) →
      ∀ x ∈ cylinder e (3 / 4) (L - 3 / 4), φ x < inner ℝ x e →
        f x * u ((L - 5 / 8) • e) ≤ A * (u x * f ((L - 5 / 8) • e)) ∧
        u x * f ((L - 5 / 8) • e) ≤ A * (f x * u ((L - 5 / 8) • e)) := by
  obtain ⟨M, hM2, N, K, hK1, hnta⟩ := exists_isNTAPatch hd
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  obtain ⟨Cb, hCb0, hbhp⟩ := boundaryHarnack (d := d) (by omega) hM1 N
  set R : ℝ := 1 / (20 * K) with hR
  have hR0 : 0 < R := by positivity
  have hR20 : R ≤ 1 / 20 := by
    rw [hR, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hKR : K * R = 1 / 20 := by rw [hR]; field_simp
  set Λ : ℝ := 6 * (N (48 * M) + 6) with hΛ
  have hΛ1 : 6 ≤ Λ := by have := (Nat.cast_nonneg (N (48 * M)) : (0 : ℝ) ≤ _); rw [hΛ]; linarith
  have hΛ0 : 0 < Λ := by linarith
  set rc : ℝ := R / (2 * Λ) with hrc
  have hrc0 : 0 < rc := by positivity
  have hrcR : rc < R := by rw [hrc, div_lt_iff₀ (by positivity)]; nlinarith
  have hrc20 : rc ≤ 1 / 20 := hrcR.le.trans hR20
  have hrc40 : rc ≤ 1 / 40 := by
    rw [hrc, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨C₁, hC₁, hch₁⟩ := exists_harnack_cylinder (d := d) hL (r := rc / M) (by positivity)
    (by rw [div_le_iff₀ hM0]; nlinarith)
  obtain ⟨C₂, hC₂, hch₂⟩ := exists_harnack_cylinder (d := d) hL (r := rc) hrc0
    (by linarith)
  refine ⟨max (C₁ ^ 2 * Cb) (C₂ ^ 2), le_max_of_le_right (one_le_pow₀ hC₂), ?_⟩
  intro u e φ f he hcu hu0 hmin hφe hφL hpos hcf hf hf0 hfz x hx hxpos
  set Cyl := cylinder e 1 L with hCyl
  set B := cylinder e (9 / 10) (L - 1 / 2) with hB
  set D := {x ∈ B | φ x < inner ℝ x e} with hD
  set x₁ : E d := (L - 5 / 8) • e with hx₁
  have hCo : IsOpen Cyl := isOpen_cylinder e 1 L
  have hvisc : IsViscSolution Cyl (fun _ ↦ 1) u :=
    IsLocalEnergyMinimizer.isViscSolution hCo continuousOn_const (fun _ _ ↦ zero_le_one) hcu hu0
      hmin
  have hHarm : HarmonicOnNhd u (posSet u Cyl) := IsViscSolution.harmonicOnNhd_posSet hCo hvisc
  have hBC : B ⊆ Cyl := fun y hy ↦ ⟨hy.1.trans (by norm_num), hy.2.trans (by linarith)⟩
  have hDP : D ⊆ posSet u Cyl := fun y hy ↦ ⟨hBC hy.1, (hpos y (hBC hy.1)).2 hy.2⟩
  have huD : HarmonicOnNhd u D := hHarm.mono hDP
  have hu0D : ∀ y ∈ D, 0 ≤ u y := fun y hy ↦ hu0 y (hBC hy.1)
  have hf0D : ∀ y ∈ D, 0 ≤ f y := fun y hy ↦ hf0 y hy.1
  -- geometry of `x`
  have hx' : ‖x - inner ℝ x e • e‖ < 3 / 4 := hx.1
  have hxh : |inner ℝ x e| < L - 3 / 4 := hx.2
  have hxh' := abs_lt.1 hxh
  have hx₁h : inner ℝ x₁ e = L - 5 / 8 := inner_smul_self_left he _
  have hx₁' : x₁ - inner ℝ x₁ e • e = 0 := smul_sub_inner_smul_self he _
  have hx₁B : x₁ ∈ B := ⟨by rw [hx₁']; norm_num, by rw [hx₁h, abs_of_pos (by linarith)]; linarith⟩
  have hux₁ : 0 ≤ u x₁ := hu0 x₁ (hBC hx₁B)
  have hfx₁ : 0 ≤ f x₁ := hf0 x₁ hx₁B
  have hxC : x ∈ Cyl := ⟨hx'.trans (by norm_num), by rw [abs_lt]; constructor <;> linarith⟩
  have hux : 0 < u x := (hpos x hxC).2 hxpos
  have hxB : x ∈ B := ⟨hx'.trans (by norm_num), by rw [abs_lt]; constructor <;> linarith⟩
  have hfx : 0 ≤ f x := hf0 x hxB
  have hne : (posSet u Cyl)ᶜ.Nonempty := by
    refine ⟨(2 * L) • e, fun h ↦ ?_⟩
    have := h.1.2
    rw [inner_smul_self_left he, abs_of_pos (by linarith)] at this; linarith
  have hPo : IsOpen (posSet u Cyl) := isOpen_posSet hCo hcu
  have hxP : x ∈ posSet u Cyl := ⟨hxC, hux⟩
  by_cases hδ : infDist x (posSet u Cyl)ᶜ < rc
  · -- near the free boundary: boundary Harnack at the nearest boundary point
    obtain ⟨P, hPfr, hxPd⟩ := exists_mem_frontier_dist_eq_infDist hPo hne hxP
    have hxPr : dist x P < rc := hxPd ▸ hδ
    have hPl := norm_sub_inner_smul_le_add he x P
    have hPh := abs_inner_sub_le he P x
    have hPh' : |inner ℝ P e| ≤ |inner ℝ x e| + dist P x := by
      have := abs_add_le (inner ℝ x e) (inner ℝ P e - inner ℝ x e)
      rw [add_sub_cancel] at this; linarith
    rw [dist_comm] at hPl hPh'
    have hball : closedBall P (K * R) ⊆ Cyl :=
      closedBall_subset_cylinder he (by rw [hKR]; linarith) (by rw [hKR]; linarith)
    have hballB : ball P R ⊆ B := (ball_subset_closedBall).trans
      (closedBall_subset_cylinder he (by linarith) (by linarith))
    have hpatch := hnta Cyl u P R hCo hcu hu0 hmin hR0 hball
    obtain ⟨y, hyP, hyb⟩ := hpatch.corkscrew P ⟨hPfr, mem_ball_self hR0⟩ rc hrc0 hrcR
    have hyD : y ∈ posSet u Cyl := hyb (mem_ball_self (by positivity))
    have hRΛ : R / (6 * (N (48 * M) + 6)) = 2 * rc := by rw [hrc, hΛ]; field_simp
    have hxin : x ∈ posSet u Cyl ∩ ball P (R / (6 * (N (48 * M) + 6))) :=
      ⟨hxP, by rw [hRΛ, mem_ball]; linarith⟩
    have hyin : y ∈ posSet u Cyl ∩ ball P (R / (6 * (N (48 * M) + 6))) :=
      ⟨hyD, by rw [hRΛ, mem_ball]; linarith [mem_ball.1 hyP]⟩
    have hzero : ∀ z ∈ ball P R \ posSet u Cyl, u z = 0 := fun z hz ↦
      le_antisymm (not_lt.1 fun h ↦ hz.2 ⟨hBC (hballB hz.1), h⟩) (hu0 z (hBC (hballB hz.1)))
    have hfzero : ∀ z ∈ ball P R \ posSet u Cyl, f z = 0 := by
      intro z hz
      refine hfz z (hballB hz.1) (not_lt.1 fun h ↦ hz.2 ?_)
      exact ⟨hBC (hballB hz.1), (hpos z (hBC (hballB hz.1))).2 h⟩
    have hsub : posSet u Cyl ∩ ball P R ⊆ D := fun z hz ↦
      ⟨hballB hz.2, (hpos z hz.1.1).1 hz.1.2⟩
    have hb := hbhp hpatch hPfr (hcu.mono (hballB.trans hBC)) (hHarm.mono inter_subset_left)
      (fun z hz ↦ hu0 z (hBC (hballB hz))) hzero (hcf.mono hballB) (hf.mono hsub)
      (fun z hz ↦ hf0 z (hballB hz)) hfzero
    have hb1 := hb x hxin y hyin
    have hb2 := hb y hyin x hxin
    -- chains from the corkscrew point `y` to `x₁`
    have hy' : ‖y - inner ℝ y e • e‖ ≤ 8 / 10 := by
      have := norm_sub_inner_smul_le_add he P y
      have := mem_ball.1 hyP
      linarith
    have hyh : inner ℝ y e ≤ L - 5 / 8 := by
      have := (abs_le.1 (abs_inner_sub_le he y P)).2
      have := mem_ball.1 hyP
      have := (abs_le.1 hPh').2
      linarith [le_abs_self (inner ℝ P e)]
    have hysup : ∀ z ∈ ball y (rc / M), φ z < inner ℝ z e := fun z hz ↦
      (hpos z (hyb hz).1).1 (hyb hz).2
    obtain ⟨hfy1, hfy2⟩ := hch₁ he hφe hφL hf hf0D y hy' hyh hysup
    obtain ⟨huy1, huy2⟩ := hch₁ he hφe hφL huD hu0D y hy' hyh hysup
    have hfy : 0 ≤ f y := hf0 y (hballB (mem_ball.2 (by linarith [mem_ball.1 hyP])))
    have huy : 0 ≤ u y := hu0 y hyD.1
    rw [← hx₁] at hfy1 hfy2 huy1 huy2
    constructor
    · -- `f x u x₁ ≤ C₁ f x u y ≤ C₁ Cb u x f y ≤ C₁² Cb u x f x₁`
      calc f x * u x₁ ≤ f x * (C₁ * u y) := by gcongr
        _ = C₁ * (f x * u y) := by ring
        _ ≤ C₁ * (Cb * (u x * f y)) := by gcongr
        _ ≤ C₁ * (Cb * (u x * (C₁ * f x₁))) := by gcongr
        _ = C₁ ^ 2 * Cb * (u x * f x₁) := by ring
        _ ≤ max (C₁ ^ 2 * Cb) (C₂ ^ 2) * (u x * f x₁) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · calc u x * f x₁ ≤ u x * (C₁ * f y) := by gcongr
        _ = C₁ * (f y * u x) := by ring
        _ ≤ C₁ * (Cb * (u y * f x)) := by gcongr
        _ ≤ C₁ * (Cb * (C₁ * u x₁ * f x)) := by gcongr
        _ = C₁ ^ 2 * Cb * (f x * u x₁) := by ring
        _ ≤ max (C₁ ^ 2 * Cb) (C₂ ^ 2) * (f x * u x₁) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · -- far from the free boundary: Harnack chains from `x`
    push Not at hδ
    have hxsup : ∀ z ∈ ball x rc, φ z < inner ℝ z e := by
      intro z hz
      have hzP : z ∈ posSet u Cyl := by
        by_contra hzc
        have := infDist_le_dist_of_mem (x := x) (show z ∈ (posSet u Cyl)ᶜ from hzc)
        rw [mem_ball, dist_comm] at hz
        linarith
      exact (hpos z hzP.1).1 hzP.2
    obtain ⟨hf1, hf2⟩ := hch₂ he hφe hφL hf hf0D x (by linarith) (by linarith) hxsup
    obtain ⟨hu1, hu2⟩ := hch₂ he hφe hφL huD hu0D x (by linarith) (by linarith) hxsup
    rw [← hx₁] at hf1 hf2 hu1 hu2
    constructor
    · calc f x * u x₁ ≤ (C₂ * f x₁) * (C₂ * u x) := by gcongr
        _ = C₂ ^ 2 * (u x * f x₁) := by ring
        _ ≤ max (C₁ ^ 2 * Cb) (C₂ ^ 2) * (u x * f x₁) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · calc u x * f x₁ ≤ (C₂ * u x₁) * (C₂ * f x) := by gcongr
        _ = C₂ ^ 2 * (f x * u x₁) := by ring
        _ ≤ max (C₁ ^ 2 * Cb) (C₂ ^ 2) * (f x * u x₁) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end EllipticBernoulli
