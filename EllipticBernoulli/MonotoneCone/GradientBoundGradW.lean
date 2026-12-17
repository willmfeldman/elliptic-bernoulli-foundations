/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.MonotoneCone.GradientBoundTwoSided
public import EllipticBernoulli.MonotoneCone.GradientBoundRate
import EllipticBernoulli.Harmonic.BoundaryHarnackHolder
import EllipticBernoulli.Harmonic.BoundaryHarnackBasic
import EllipticBernoulli.Harmonic.GradientEstimate
import EllipticBernoulli.MonotoneCone.NTA
import EllipticBernoulli.MonotoneCone.Toolkit
import EllipticBernoulli.Viscosity.Basic
import EllipticBernoulli.Viscosity.Harmonic
import EllipticBernoulli.Variational.OneSided

/-!
# The gradient bound for the comparison function near the free boundary

In the normalized setting, with `w` as in `exists_two_sided`:
`|∇w| ≤ 1 - c ε + C u` at points of `{u > 0}` close to the free boundary, in the part of the
cylinder below height `L - 7/8` and inside `|x'| ≤ 7/10` (De Silva–Jerison (2011), the estimate
(strictinterior) of Step 2 of the proof of Theorem 1.3).

The proof is interior. With `q = h/u`, `h = u - w`: the Hölder estimate for the ratio of two
positive harmonic functions in the NTA patch of the positive phase makes `q` almost constant on
`B_{δ/2}(x)`, `δ = dist(x, {u = 0})`; the interior gradient estimate for the harmonic function
`h - q(x) u` then gives `|∇w(x)| ≤ (1 - q(x)) |∇u(x)| + θ ε`, and `q ≥ c₂ ε`,
`|∇u|² ≤ 1 + C u` (`exists_norm_fderiv_sq_le`) conclude. Fatou's theorem, harmonic measure and the
Perron majorant of the source are not used.

## Main results

* `exists_norm_fderiv_comparison_le`.

## References

* D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
  (2011), no. 4, 538–555; arXiv:1009.4694.
-/

open Set Metric InnerProductSpace

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- The pointwise step: if `q = (u - w)/u` oscillates by at most `η` on `B̄_r(x)`, `0 < u ≤ A r`
there and `c ≤ q(x) ≤ 1`, then `‖Dw(x)‖ ≤ (1 - c) ‖Du(x)‖ + Cg A η`. -/
theorem norm_fderiv_le_of_osc {u w : E d → ℝ} {x : E d} {r A η c Cg : ℝ} (hr : 0 < r)
    (hu : HarmonicOnNhd u (closedBall x r)) (hw : HarmonicOnNhd w (closedBall x r))
    (hpos : ∀ z ∈ closedBall x r, 0 < u z)
    (hosc : ∀ z ∈ closedBall x r, |(u z - w z) / u z - (u x - w x) / u x| ≤ η)
    (hub : ∀ z ∈ closedBall x r, u z ≤ A * r) (hc : c ≤ (u x - w x) / u x)
    (hq1 : (u x - w x) / u x ≤ 1)
    (hgrad : ∀ (f : E d → ℝ) (M : ℝ), HarmonicOnNhd f (closedBall x r) →
      (∀ y ∈ closedBall x r, |f y| ≤ M) → ‖fderiv ℝ f x‖ ≤ Cg * M / r) :
    ‖fderiv ℝ w x‖ ≤ (1 - c) * ‖fderiv ℝ u x‖ + Cg * (A * η) := by
  set qx : ℝ := (u x - w x) / u x with hqx
  set f : E d → ℝ := (1 - qx) • u - w with hf
  have hfz : ∀ z, f z = (1 - qx) * u z - w z := fun z ↦ by simp [hf]
  have hη : 0 ≤ η := (abs_nonneg _).trans (hosc x (mem_closedBall_self hr.le))
  have hfb : ∀ z ∈ closedBall x r, |f z| ≤ A * r * η := by
    intro z hz
    have huz := hpos z hz
    have hfeq : f z = u z * ((u z - w z) / u z - qx) := by
      rw [hfz, mul_sub, mul_div_cancel₀ _ huz.ne']; ring
    rw [hfeq, abs_mul, abs_of_pos huz]
    exact mul_le_mul (hub z hz) (hosc z hz) (abs_nonneg _) ((huz.le).trans (hub z hz))
  have hfharm : HarmonicOnNhd f (closedBall x r) := hu.const_smul.sub hw
  have hfg : ‖fderiv ℝ f x‖ ≤ Cg * (A * η) := by
    have := hgrad f _ hfharm hfb
    calc ‖fderiv ℝ f x‖ ≤ Cg * (A * r * η) / r := this
      _ = Cg * (A * η) := by field_simp
  have hwf : w = (1 - qx) • u - f := by rw [hf]; abel
  have hdu : DifferentiableAt ℝ u x :=
    (hu x (mem_closedBall_self hr.le)).1.differentiableAt (by norm_num)
  have hdf : DifferentiableAt ℝ f x :=
    (hfharm x (mem_closedBall_self hr.le)).1.differentiableAt (by norm_num)
  have hDw : fderiv ℝ w x = (1 - qx) • fderiv ℝ u x - fderiv ℝ f x := by
    rw [hwf, fderiv_sub (hdu.const_smul _) hdf, fderiv_const_smul hdu]
  have hq0 : 0 ≤ 1 - qx := by linarith
  rw [hDw]
  calc ‖(1 - qx) • fderiv ℝ u x - fderiv ℝ f x‖
      ≤ ‖(1 - qx) • fderiv ℝ u x‖ + ‖fderiv ℝ f x‖ := norm_sub_le _ _
    _ = (1 - qx) * ‖fderiv ℝ u x‖ + ‖fderiv ℝ f x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hq0]
    _ ≤ (1 - c) * ‖fderiv ℝ u x‖ + Cg * (A * η) := by
        gcongr

set_option maxHeartbeats 600000 in
-- one long proof: NTA patch, Hölder ratio, rate and gradient estimate in a large context
/-- **Gradient bound for the comparison function** (De Silva–Jerison (2011), (strictinterior) in
Step 2 of the proof of Theorem 1.3). See the module docstring. -/
theorem exists_norm_fderiv_comparison_le (hd : 2 ≤ d) {L : ℝ} (hL : 2 ≤ L) {c₁ : ℝ}
    (hc₁ : 0 < c₁) :
    ∃ ε₀ δ₁ c C₃ : ℝ, 0 < ε₀ ∧ 0 < δ₁ ∧ 0 < c ∧ 0 ≤ C₃ ∧
      ∀ {u : E d → ℝ} {e : E d} {φ : E d → ℝ}, ‖e‖ = 1 →
      ContinuousOn u (cylinder e 1 L) → (∀ x ∈ cylinder e 1 L, 0 ≤ u x) →
      IsLocalEnergyMinimizer (cylinder e 1 L) (fun _ ↦ 1) u →
      ContinuousOn φ (cylinder e 1 L) →
      (∀ x (s : ℝ), φ (x + s • e) = φ x) → (∀ x ∈ cylinder e 1 L, |φ x| ≤ L - 1) →
      (∀ x ∈ cylinder e 1 L, 0 < u x ↔ φ x < inner ℝ x e) →
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ w : E d → ℝ,
      ContinuousOn w (cylinder e (9 / 10) (L - 1 / 2)) →
      HarmonicOnNhd w {x ∈ cylinder e (9 / 10) (L - 1 / 2) | 0 < u x} →
      (∀ x ∈ cylinder e (19 / 20) (L - 1 / 4),
        u (x - ε • e) + c₁ * ε * collarProfile e (L - 3 / 4) x ≤ w x ∧
        w x ≤ u x - c₁ * ε * collarProfile e (L - 3 / 4) x) →
      ∀ x : E d, ‖x - inner ℝ x e • e‖ ≤ 7 / 10 → inner ℝ x e ≤ L - 7 / 8 →
        x ∈ posSet u (cylinder e 1 L) → infDist x (posSet u (cylinder e 1 L))ᶜ < δ₁ →
        ‖fderiv ℝ w x‖ ≤ 1 - c * ε + C₃ * u x := by
  obtain ⟨c₂, C₂, hc₂, hC₂, htwo⟩ := exists_two_sided hd hL hc₁
  obtain ⟨M, hM2, N, Kn, hKn, hnta⟩ := exists_isNTAPatch hd
  have hM1 : 1 ≤ M := by linarith
  obtain ⟨γ, hγ0, hγ1, hhold⟩ := boundaryHarnack_holder (d := d) (by omega) hM1 N
  obtain ⟨Kr, Λr, Cr, hKr, hΛr, hCr, hrate⟩ := exists_norm_fderiv_sq_le hd
  obtain ⟨K, hK, hlip⟩ := exists_le_mul_dist_of_eq_zero (d := d) (by omega)
  obtain ⟨Cg, hCg, hgrad⟩ := exists_norm_fderiv_le_div_of_harmonic (d := d) (by omega)
  -- the decay exponent
  set θ : ℝ := c₂ / (2 * (3 * Cg * (K + 1) * (C₂ + 1) + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθc : 3 * Cg * K * C₂ * θ ≤ c₂ / 2 := by
    have h1 : 3 * Cg * K * C₂ ≤ 3 * Cg * (K + 1) * (C₂ + 1) + 1 := by
      have : 3 * Cg * K * C₂ ≤ 3 * Cg * (K + 1) * (C₂ + 1) := by
        have := mul_le_mul (le_of_lt (lt_add_one K)) (le_of_lt (lt_add_one C₂)) hC₂.le
          (by linarith)
        nlinarith [mul_nonneg hCg hK]
      linarith
    rw [hθ, mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hθ0 hγ1
  set Λ : ℝ := 6 * (N (48 * M) + 6) with hΛ
  have hΛ1 : 1 ≤ Λ := by have := (Nat.cast_nonneg (N (48 * M)) : (0 : ℝ) ≤ _); rw [hΛ]; linarith
  set R : ℝ := 1 / (400 * (Kn + Kr)) with hR
  have hR0 : 0 < R := by positivity
  have hR40 : R ≤ 1 / 400 := by
    rw [hR, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hKnR : Kn * R ≤ 1 / 400 := by
    rw [hR, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hKrR : Kr * R ≤ 1 / 400 := by
    rw [hR, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hΛJ : 1 ≤ Λ ^ J := one_le_pow₀ hΛ1
  set δ₁ : ℝ := min (R / Λr) (R / Λ ^ J / 2) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min (by positivity) (by positivity)
  have hδ₁R : δ₁ ≤ R := (min_le_left _ _).trans (div_le_self hR0.le hΛr)
  have hδ₁Λr : δ₁ ≤ R / Λr := min_le_left _ _
  have hδ₁Λ : δ₁ ≤ R / Λ ^ J / 2 := min_le_right _ _
  set C₃ : ℝ := Cr / R / 2 with hC₃
  refine ⟨min (1 / 32) (1 / (C₂ + 1)), δ₁, c₂ / 2, C₃, by positivity, hδ₁0, by positivity,
    by positivity, ?_⟩
  intro u e φ he hcu hu0 hmin hφc hφe hφL hpos ε hε hεε w hwc hwh hw x hx' hxh hxD hδ
  have hε32 : ε ≤ 1 / 32 := hεε.trans (min_le_left _ _)
  have hεC : C₂ * ε ≤ 1 := by
    have h1 : ε ≤ 1 / (C₂ + 1) := hεε.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1; nlinarith
  set C := cylinder e 1 L with hC
  set B := cylinder e (9 / 10) (L - 1 / 2) with hB
  set D := posSet u C with hD
  have hCo : IsOpen C := isOpen_cylinder e 1 L
  have hDo : IsOpen D := isOpen_posSet hCo hcu
  have hvisc : IsViscSolution C (fun _ ↦ 1) u :=
    IsLocalEnergyMinimizer.isViscSolution hCo continuousOn_const (fun _ _ ↦ zero_le_one) hcu hu0
      hmin
  have hHarm : HarmonicOnNhd u D := IsViscSolution.harmonicOnNhd_posSet hCo hvisc
  have hBC : B ⊆ C := fun z hz ↦ ⟨hz.1.trans (by norm_num), hz.2.trans (by linarith)⟩
  have hxC : x ∈ C := hxD.1
  have hux : 0 < u x := hxD.2
  have hxφ : φ x < inner ℝ x e := (hpos x hxC).1 hux
  have hφxb := abs_le.1 (hφL x hxC)
  have hne : Dᶜ.Nonempty := by
    refine ⟨(2 * L) • e, fun h ↦ ?_⟩
    have := h.1.2
    rw [inner_smul_self_left he, abs_of_pos (by linarith)] at this; linarith
  obtain ⟨P, hPfr, hxP⟩ := exists_mem_frontier_dist_eq_infDist hDo hne hxD
  set δ := infDist x Dᶜ with hδdef
  have hδ0 : 0 < δ := infDist_compl_pos hDo hne hxD
  -- geometry around `P`
  have hPl := norm_sub_inner_smul_le_add he x P
  have hPh := abs_le.1 (abs_inner_sub_le he P x)
  rw [dist_comm, hxP] at hPl hPh
  have hδR : δ < R := hδ.trans_le hδ₁R
  have hPabs : |inner ℝ P e| ≤ L - 7 / 8 + δ := abs_le.2 ⟨by linarith, by linarith⟩
  have hballP : ∀ ρ, ρ ≤ 1 / 20 → closedBall P ρ ⊆ C := fun ρ hρ ↦
    closedBall_subset_cylinder he (by linarith) (by linarith)
  have hballC₂ : ball P R ⊆ cylinder e (3 / 4) (L - 3 / 4) :=
    ball_subset_closedBall.trans (closedBall_subset_cylinder he (by linarith) (by linarith))
  have hC₂B : cylinder e (3 / 4) (L - 3 / 4) ⊆ B := fun z hz ↦
    ⟨hz.1.trans (by norm_num), hz.2.trans (by linarith)⟩
  have hPB : ball P R ⊆ B := hballC₂.trans hC₂B
  have hPD : P ∉ D := fun h ↦ (hDo.frontier_eq ▸ hPfr).2 h
  have hPC : P ∈ C := hballP 0 (by norm_num) (mem_closedBall_self le_rfl)
  have hP0 : u P = 0 := le_antisymm (not_lt.1 fun h ↦ hPD ⟨hPC, h⟩) (hu0 P hPC)
  -- `h = u - w` on the ball
  have hwz : ∀ z ∈ B, z ∉ D → w z = 0 ∧ u z = 0 := by
    intro z hz hzD
    have huz : u z = 0 := le_antisymm (not_lt.1 fun h ↦ hzD ⟨hBC hz, h⟩) (hu0 z (hBC hz))
    have h1 := hw z ⟨hz.1.trans (by norm_num), hz.2.trans (by linarith)⟩
    have hsh : z - ε • e ∈ C := by
      rw [sub_eq_add_neg, ← neg_smul]
      refine add_smul_mem_cylinder he (hBC hz) ?_
      have := abs_lt.1 hz.2
      rw [abs_lt]; constructor <;> linarith
    have h2 := hu0 _ hsh
    have h3 : 0 ≤ c₁ * ε * collarProfile e (L - 3 / 4) z :=
      mul_nonneg (by positivity) (collarProfile_nonneg e _ z)
    exact ⟨by linarith [h1.1, h1.2], huz⟩
  have hwharm : HarmonicOnNhd w (D ∩ ball P R) := hwh.mono fun z hz ↦ ⟨hPB hz.2, hz.1.2⟩
  have hpatch := hnta C u P R hCo hcu hu0 hmin hR0 (hballP _ (by linarith))
  have hratio : ∀ z ∈ D ∩ ball P R,
      c₂ * ε ≤ (u z - w z) / u z ∧ (u z - w z) / u z ≤ C₂ * ε := by
    intro z hz
    have h := htwo he hcu hu0 hmin hφc hφe hφL hpos ε hε hε32 w hwc hwh hw z (hballC₂ hz.2)
      hz.1.2
    have huz := hz.1.2
    exact ⟨by rw [le_div_iff₀ huz]; linarith [h.1], by rw [div_le_iff₀ huz]; linarith [h.2]⟩
  have hhold' := hhold hpatch hPfr (hcu.mono (hPB.trans hBC)) (hHarm.mono inter_subset_left)
    (fun z hz ↦ hz.1.2) (fun z hz ↦ (hwz z (hPB hz.1) hz.2).2)
    (((hcu.mono hBC).sub hwc).mono hPB) ((hHarm.mono inter_subset_left).sub hwharm)
    (fun z hz ↦ by simp [(hwz z (hPB hz.1) hz.2).1, (hwz z (hPB hz.1) hz.2).2])
    (c₂ * ε) (C₂ * ε) hratio J
  -- the ball `B̄_{δ/2}(x)`
  set r : ℝ := δ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hxball : closedBall x r ⊆ D := (closedBall_subset_ball (by linarith)).trans
    (ball_infDist_compl_subset D x)
  have hxPJ : ∀ z ∈ closedBall x r, z ∈ D ∩ ball P (R / Λ ^ J) := by
    intro z hz
    refine ⟨hxball hz, mem_ball.2 ?_⟩
    have := dist_triangle z x P
    rw [mem_closedBall] at hz
    have : δ < R / Λ ^ J / 2 := hδ.trans_le hδ₁Λ
    linarith
  have hxJ : x ∈ D ∩ ball P (R / Λ ^ J) := hxPJ x (mem_closedBall_self hr0.le)
  have hqx := hratio x ⟨hxD, mem_ball.2 (hxP ▸ hδR)⟩
  have hosc : ∀ z ∈ closedBall x r,
      |(u z - w z) / u z - (u x - w x) / u x| ≤ θ * (C₂ * ε) := by
    intro z hz
    have hzD := hxPJ z hz
    have h1 := hhold' z hzD x hxJ
    have h2 := hhold' x hxJ z hzD
    simp only [Pi.sub_apply] at h1 h2
    have hγJ : γ ^ J * (C₂ * ε - c₂ * ε) ≤ θ * (C₂ * ε) := by
      have hab : 0 ≤ C₂ * ε - c₂ * ε := by linarith only [hqx.1.trans hqx.2]
      have hc2e : 0 ≤ c₂ * ε := by positivity
      calc γ ^ J * (C₂ * ε - c₂ * ε) ≤ θ * (C₂ * ε - c₂ * ε) :=
            mul_le_mul_of_nonneg_right hJ.le hab
        _ ≤ θ * (C₂ * ε) := mul_le_mul_of_nonneg_left (by linarith only [hc2e]) hθ0.le
    exact abs_le.2 ⟨by linarith only [h2, hγJ], by linarith only [h1, hγJ]⟩
  have hub : ∀ z ∈ closedBall x r, u z ≤ (3 * K) * r := by
    intro z hz
    have hdz : dist z P ≤ 3 * r := by
      have := dist_triangle z x P
      rw [mem_closedBall] at hz; linarith only [this, hz, hxP, hr]
    have h8 : 8 * dist z P ≤ 1 / 20 := by
      have : r ≤ 1 / 800 := by rw [hr]; linarith only [hδR, hR40]
      linarith only [this, hdz]
    have h := hlip C u z P hCo hcu hu0 hmin hP0 (hballP _ h8)
    calc u z ≤ K * dist z P := h
      _ ≤ K * (3 * r) := mul_le_mul_of_nonneg_left hdz hK
      _ = 3 * K * r := by ring
  have hwball : closedBall x r ⊆ {z ∈ B | 0 < u z} := fun z hz ↦
    ⟨hPB (mem_ball.2 ((mem_ball.1 (hxPJ z hz).2).trans_le (div_le_self hR0.le hΛJ))),
      (hxball hz).2⟩
  have hgradx : ∀ (f : E d → ℝ) (Mf : ℝ), HarmonicOnNhd f (closedBall x r) →
      (∀ y ∈ closedBall x r, |f y| ≤ Mf) → ‖fderiv ℝ f x‖ ≤ Cg * Mf / r :=
    fun f Mf hf hfb ↦ hgrad f x r Mf hr0 hf hfb
  have hpt := norm_fderiv_le_of_osc hr0 (hHarm.mono hxball) (hwh.mono hwball)
    (fun z hz ↦ (hxball hz).2) hosc hub hqx.1 (by linarith [hqx.2]) hgradx
  -- the rate for `u`
  have hrateu := hrate C u P R hCo hcu hu0 hmin hPfr hR0 (hballP _ (by linarith only [hKrR])) x
    ⟨hxD, mem_ball.2 (by rw [hxP]; exact hδ.trans_le hδ₁Λr)⟩
  have hDu : ‖fderiv ℝ u x‖ ≤ 1 + C₃ * u x := by
    have h0 : 0 ≤ C₃ * u x := mul_nonneg (by positivity) hux.le
    have he2 : Cr / R * u x = 2 * (C₃ * u x) := by rw [hC₃]; ring
    have : ‖fderiv ℝ u x‖ ^ 2 ≤ (1 + C₃ * u x) ^ 2 := by
      calc ‖fderiv ℝ u x‖ ^ 2 ≤ 1 + Cr / R * u x := hrateu
        _ = 1 + 2 * (C₃ * u x) := by rw [he2]
        _ ≤ (1 + C₃ * u x) ^ 2 := by nlinarith [sq_nonneg (C₃ * u x)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this
  have hc1 : 0 ≤ 1 - c₂ * ε := by nlinarith [hqx.1.trans hqx.2]
  have hfin : Cg * (3 * K * (θ * (C₂ * ε))) ≤ c₂ / 2 * ε := by
    have : Cg * (3 * K * (θ * (C₂ * ε))) = 3 * Cg * K * C₂ * θ * ε := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hθc hε.le |>.trans_eq (by ring)
  have h2 : (1 - c₂ * ε) * ‖fderiv ℝ u x‖ ≤ (1 - c₂ * ε) * (1 + C₃ * u x) :=
    mul_le_mul_of_nonneg_left hDu hc1
  have h3 : 0 ≤ c₂ * ε * (C₃ * u x) := by positivity
  have h4 : (1 - c₂ * ε) * (1 + C₃ * u x) = 1 - c₂ * ε + C₃ * u x - c₂ * ε * (C₃ * u x) := by
    ring
  linarith only [hpt, h2, h3, h4, hfin]

end EllipticBernoulli
