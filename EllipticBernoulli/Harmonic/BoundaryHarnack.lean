/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Harmonic.BoundaryHarnackCarleson

/-!
# The local boundary Harnack principle in NTA patches

Let `D` satisfy the NTA conditions near a boundary point `P` (`IsNTAPatch D P R M N`,
`1 ≤ M`, `P ∈ frontier D`). Write `H = (6 ^ d) ^ N (48 M)`.

* `IsNTAPatch.comparison`: **comparison of a subharmonic function with a harmonic one**
  (De Silva–Savin, Step 3). If `u ≥ 0` is harmonic in `D ∩ ball P R` (no boundary condition) and
  `v` is continuous, viscosity subharmonic in `D ∩ ball P R`, `v ≤ 0` off `D` and `v ≤ m` on
  `D ∩ ball P s`, then `u y * v x ≤ C₃ * m * u x` on `D ∩ ball P (s / 3)`, for a reference point
  `y` at distance `> s / (8 M)` from `Dᶜ`.
* `IsNTAPatch.boundaryHarnack_ratio`: **boundary Harnack principle**: two nonnegative harmonic
  functions vanishing on `∂D` have comparable ratios: `v x * u x' ≤ C * (u x * v x')`.
  `IsNTAPatch.comparison` itself is the form `S ≤ C u` for a subharmonic `S ≤ 0` off `D`.
* `IsNTAPatch.le_mul_of_harmonic_nonneg`: `v ≤ C Z` for `Z ≥ 0` harmonic (not vanishing on `∂D`)
  and `v ≥ 0` harmonic vanishing on `∂D`.
* `exists_boundaryHarnack_constants`; `boundaryHarnack`: the boundary Harnack principle with a
  constant depending only on `d`, `M` and `N (48 M)`, on `D ∩ ball P (R / (6 (N (48 M) + 6)))`.

## References

* D. De Silva, O. Savin, *A short proof of Boundary Harnack Inequality*, J. Differential Equations
  269 (2020), arXiv:1909.00062.
* D. Jerison, C. Kenig, *Boundary behavior of harmonic functions in non-tangentially accessible
  domains*, Adv. Math. 46 (1982).
-/

open InnerProductSpace MeasureTheory Metric Module Set Filter Topology
open scoped ContDiff Laplacian

public section

namespace EllipticBernoulli

variable {d : ℕ}

namespace IsNTAPatch

variable {D : Set (E d)} {P : E d} {R M : ℝ} {N : ℝ → ℕ}

/-- **Comparison** (De Silva–Savin, Step 3, for a subharmonic `v`). The constants: `k` as in
`boundaryHarnack_step`, `24 k ≤ 2 ^ J₀`, `C₃ = (2 H + 1) H ^ (J₀ + 2)`. -/
theorem comparison (hd : 1 ≤ d) (h : IsNTAPatch D P R M N) (hM : 1 ≤ M) (hP : P ∉ D)
    {k : ℕ} (hk1 : 2 * M + 1 ≤ k) (hk2 : (N (48 * M) : ℝ) + 2 ≤ k)
    (hka : (1 - (2 ^ d)⁻¹ * M⁻¹) ^ k ≤ (2 * ((6 : ℝ) ^ d) ^ N (48 * M))⁻¹)
    {J₀ : ℕ} (hJ₀ : 24 * (k : ℝ) ≤ 2 ^ J₀) {s : ℝ} (hsR : (N (48 * M) + 6) * s ≤ R)
    {u : E d → ℝ} (huc : ContinuousOn u (ball P R)) (hu : HarmonicOnNhd u (D ∩ ball P R))
    (hu0 : ∀ x ∈ ball P R, 0 ≤ u x) {v : E d → ℝ} (hvc : ContinuousOn v (ball P R))
    (hv : IsViscSubharmonicOn v (D ∩ ball P R)) (hvD : ∀ x ∈ ball P R \ D, v x ≤ 0)
    {m : ℝ} (hm : 0 ≤ m) (hvm : ∀ x ∈ D ∩ ball P s, v x ≤ m) {y : E d}
    (hy : y ∈ D ∩ ball P s) (hyd : s / (8 * M) < infDist y Dᶜ) :
    ∀ x ∈ D ∩ ball P (s / 3), u y * v x ≤
      (2 * ((6 : ℝ) ^ d) ^ N (48 * M) + 1) * (((6 : ℝ) ^ d) ^ N (48 * M)) ^ (J₀ + 2) * m * u x := by
  set H : ℝ := ((6 : ℝ) ^ d) ^ N (48 * M) with hH
  set C₃ : ℝ := (2 * H + 1) * H ^ (J₀ + 2) with hC₃
  have hH1 : 1 ≤ H := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hC₃0 : 0 ≤ C₃ := by positivity
  have hD := h.isOpen
  have hne : Dᶜ.Nonempty := ⟨P, hP⟩
  have hs : 0 < s := pos_of_mem_ball hy.2
  have hn : (0 : ℝ) ≤ N (48 * M) := Nat.cast_nonneg _
  have hsR' : s ≤ R := by nlinarith
  have hk0 : (0 : ℝ) < k := by linarith
  have huy0 : 0 ≤ u y := hu0 y (ball_subset_ball hsR' hy.2)
  intro x hx
  have hxB : x ∈ ball P R := ball_subset_ball (by linarith) hx.2
  have hux0 : 0 ≤ u x := hu0 x hxB
  -- degenerate cases
  rcases huy0.eq_or_lt with huy | huy
  · rw [← huy, zero_mul]; positivity
  rcases hm.eq_or_lt with hm0 | hm0
  · rw [← hm0, mul_zero, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos huy.le (hm0 ▸ hvm x ⟨hx.1, ball_subset_ball
      (by linarith) hx.2⟩)
  -- the nearest boundary point of `x`, and the patch there
  set σ := s / 3 with hσ
  have hxP : dist x P < σ := hx.2
  obtain ⟨z, hzF, hxz⟩ := exists_mem_frontier_dist_eq_infDist hD hne hx.1
  have hzD : z ∉ D := fun hzD ↦ (hD.frontier_eq ▸ hzF).2 hzD
  have hdx : infDist x Dᶜ ≤ dist x P := infDist_compl_le_dist hP
  have hzP : dist z P < 2 * σ := by
    have := dist_triangle z x P; rw [dist_comm z x, hxz] at this; linarith
  have hz : IsNTAPatch D z σ M N := h.mono (by linarith)
  have hsub : ball z σ ⊆ ball P s := ball_subset_ball' (by linarith)
  have hsubR : ball z σ ⊆ ball P R := hsub.trans (ball_subset_ball hsR')
  -- the normalized difference
  set w : E d → ℝ := fun q ↦ (1 / m) * (-v q) + C₃ / u y * u q with hw
  have hVo : IsOpen (D ∩ ball z σ) := hD.inter isOpen_ball
  have hVsub : D ∩ ball z σ ⊆ D ∩ ball P R := inter_subset_inter_right _ hsubR
  have hwsuper : IsViscSuperharmonicOn w (D ∩ ball z σ) := by
    have h1 : IsViscSuperharmonicOn (fun q ↦ (1 / m) * (-v) q) (D ∩ ball z σ) :=
      ((hv.mono hVo hVsub).neg).const_mul (by positivity)
    have hhu : HarmonicOnNhd (fun q ↦ C₃ / u y * u q) (D ∩ ball z σ) :=
      fun q hq ↦ (hu q (hVsub hq)).const_smul (c := C₃ / u y)
    exact h1.add_of_contDiffOn hVo (HarmonicOnNhd.contDiffOn_top hVo hhu)
      fun q hq ↦ (hhu q hq).2.eq_of_nhds.le
  have hwc : ContinuousOn w (ball z σ) :=
    ((continuousOn_const.mul (hvc.neg)).add (continuousOn_const.mul huc)).mono hsubR
  have hw0 : ∀ q ∈ ball z σ \ D, 0 ≤ w q := fun q hq ↦ by
    have := hvD q ⟨hsubR hq.1, hq.2⟩
    have := hu0 q (hsubR hq.1)
    simp only [hw]
    have : 0 ≤ 1 / m * -v q := mul_nonneg (by positivity) (by linarith)
    positivity
  have hw1 : ∀ q ∈ D ∩ ball z σ, -1 ≤ w q := fun q hq ↦ by
    have hvq := hvm q ⟨hq.1, hsub hq.2⟩
    have := hu0 q (hsubR hq.2)
    simp only [hw]
    have : -1 ≤ 1 / m * -v q := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm0]; linarith
    have : 0 ≤ C₃ / u y * u q := by positivity
    linarith
  have hwA : ∀ q ∈ D ∩ ball z σ, σ / (4 * k) < infDist q Dᶜ → 2 * H ≤ w q := by
    intro q hq hqd
    have hqs : q ∈ D ∩ ball P s := ⟨hq.1, hsub hq.2⟩
    obtain ⟨J, hJ, -, h2⟩ := h.ladder hM hP hsR hu (fun z hz ↦ hu0 z hz.2) hqs hy hyd
    -- `J < J₀`
    have hJJ : J ≤ J₀ := by
      by_contra hJJ
      push Not at hJJ
      have h2J : (2 : ℝ) ^ J₀ * 2 ≤ 2 ^ J := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hJJ
      have : (2 : ℝ) ^ J * (σ / (4 * k)) < 2 ^ J * infDist q Dᶜ :=
        mul_lt_mul_of_pos_left hqd (by positivity)
      have e : (2 : ℝ) ^ J * (σ / (4 * k)) * (24 * k) = 2 ^ J * (2 * s) := by
        rw [hσ]; field_simp; ring
      have : (2 : ℝ) ^ J * (2 * s) < 2 * s * (24 * k) := by
        rw [← e]; exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
      have : (2 : ℝ) ^ J * (2 * s) ≥ 2 * s * (24 * k) := by nlinarith
      linarith
    have hHJ : H ^ (J + 2) ≤ H ^ (J₀ + 2) := pow_le_pow_right₀ hH1 (by omega)
    have huq : u y ≤ H ^ (J₀ + 2) * u q :=
      h2.trans (mul_le_mul_of_nonneg_right hHJ (hu0 q (hsubR hq.2)))
    have hvq := hvm q hqs
    simp only [hw]
    have h1 : -1 ≤ 1 / m * -v q := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm0]; linarith
    have h2' : 2 * H + 1 ≤ C₃ / u y * u q := by
      rw [div_mul_eq_mul_div, le_div_iff₀ huy, hC₃, mul_assoc]
      exact mul_le_mul_of_nonneg_left huq (by positivity)
    linarith
  have hpos := boundaryHarnack_pos hd hz hM hzD hk1 hk2 hka hwc hwsuper hw0 hwA hw1 x
    ⟨hx.1, mem_ball.2 (by rw [hxz]; linarith)⟩ (by
      rw [hxz]
      have h0 : 0 < infDist x Dᶜ := infDist_compl_pos hD hne hx.1
      rw [div_lt_iff₀ (by positivity)]; nlinarith)
  simp only [hw] at hpos
  have e : (1 / m * -v x + C₃ / u y * u x) * (m * u y) = C₃ * m * u x - u y * v x := by
    field_simp; ring
  have := mul_pos hpos (mul_pos hm0 huy)
  rw [e] at this
  linarith

/-- **Boundary Harnack principle, ratio form.** If `u, v ≥ 0` are continuous on `ball P R`,
harmonic in `D ∩ ball P R` and zero off `D`, then `v x * u x' ≤ C * (u x * v x')` for
`x, x' ∈ D ∩ ball P (s / 3)`, `2 (N (48 M) + 6) s ≤ R`, with `C = (C₃ C₂) ^ 2`
(`C₂` from `carleson`, `C₃` from `comparison`). -/
theorem boundaryHarnack_ratio (hd : 1 ≤ d) (h : IsNTAPatch D P R M N) (hM : 1 ≤ M)
    (hPF : P ∈ frontier D) {k J₀ L g : ℕ} (hk1 : 2 * M + 1 ≤ k) (hk2 : (N (48 * M) : ℝ) + 2 ≤ k)
    (hka : (1 - (2 ^ d)⁻¹ * M⁻¹) ^ k ≤ (2 * ((6 : ℝ) ^ d) ^ N (48 * M))⁻¹)
    (hJ₀ : 24 * (k : ℝ) ≤ 2 ^ J₀)
    (hL : (1 - (2 ^ d)⁻¹ * M⁻¹) ^ L ≤ (4 * ((6 : ℝ) ^ d) ^ N (48 * M))⁻¹)
    (hg : 16 * 3 ^ (L + 1) ≤ 2 ^ g) {s : ℝ} (hs : 0 < s)
    (hsR : 2 * ((N (48 * M) + 6) * s) ≤ R)
    {u v : E d → ℝ} (huc : ContinuousOn u (ball P R)) (hu : HarmonicOnNhd u (D ∩ ball P R))
    (hu0 : ∀ x ∈ ball P R, 0 ≤ u x) (huD : ∀ x ∈ ball P R \ D, u x = 0)
    (hvc : ContinuousOn v (ball P R)) (hv : HarmonicOnNhd v (D ∩ ball P R))
    (hv0 : ∀ x ∈ ball P R, 0 ≤ v x) (hvD : ∀ x ∈ ball P R \ D, v x = 0) :
    ∀ x ∈ D ∩ ball P (s / 3), ∀ x' ∈ D ∩ ball P (s / 3), v x * u x' ≤
      (((2 * ((6 : ℝ) ^ d) ^ N (48 * M) + 1) * (((6 : ℝ) ^ d) ^ N (48 * M)) ^ (J₀ + 2)) *
        (((6 : ℝ) ^ d) ^ N (48 * M)) ^ (g + 2)) ^ 2 * (u x * v x') := by
  set H : ℝ := ((6 : ℝ) ^ d) ^ N (48 * M) with hH
  set C₃ : ℝ := (2 * H + 1) * H ^ (J₀ + 2)
  set C₂ : ℝ := H ^ (g + 2)
  have hH1 : 1 ≤ H := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hD := h.isOpen
  have hP : P ∉ D := fun hPD ↦ (hD.frontier_eq ▸ hPF).2 hPD
  have hn : (0 : ℝ) ≤ N (48 * M) := Nat.cast_nonneg _
  have hM0 : 0 < M := by linarith
  have hsR1 : (N (48 * M) + 6) * s ≤ R := by nlinarith
  have hsR' : s ≤ R := by nlinarith
  have hR : 0 < R := by linarith
  -- the reference point
  obtain ⟨y, hyP, hyD⟩ := h.corkscrew P ⟨hPF, mem_ball_self hR⟩ (s / 2) (by positivity)
    (by linarith)
  have hne : Dᶜ.Nonempty := ⟨P, hP⟩
  have hyd : s / 2 / M ≤ infDist y Dᶜ := le_infDist_compl_of_ball_subset hne hyD
  have hyd4 : s / (4 * M) < infDist y Dᶜ := by
    refine lt_of_lt_of_le ?_ hyd
    rw [div_div]; exact div_lt_div_of_pos_left hs (by positivity) (by linarith)
  have hyd8 : s / (8 * M) < infDist y Dᶜ :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left hs.le (by positivity) (by linarith)) hyd4
  have hy : y ∈ D ∩ ball P s :=
    ⟨hyD (mem_ball_self (by positivity)), ball_subset_ball (by linarith) hyP⟩
  have hyB : y ∈ ball P R := ball_subset_ball hsR' hy.2
  -- Carleson and comparison, both ways
  have hcv := h.carleson hd hM hP hL hg hsR hvc hv hv0 hvD hy hyd4
  have hcu := h.carleson hd hM hP hL hg hsR huc hu hu0 huD hy hyd4
  have hvsub := HarmonicOnNhd.isViscSubharmonicOn (hD.inter isOpen_ball) hv
  have husub := HarmonicOnNhd.isViscSubharmonicOn (hD.inter isOpen_ball) hu
  have hvy0 := hv0 y hyB
  have huy0 := hu0 y hyB
  have hA := h.comparison hd hM hP hk1 hk2 hka hJ₀ hsR1 huc hu hu0 hvc hvsub
    (fun x hx ↦ (hvD x hx).le) (by positivity) hcv hy hyd8
  have hB := h.comparison hd hM hP hk1 hk2 hka hJ₀ hsR1 hvc hv hv0 huc husub
    (fun x hx ↦ (huD x hx).le) (by positivity) hcu hy hyd8
  intro x hx x' hx'
  have hxs : x ∈ D ∩ ball P s := ⟨hx.1, ball_subset_ball (by linarith) hx.2⟩
  have hx's : x' ∈ D ∩ ball P s := ⟨hx'.1, ball_subset_ball (by linarith) hx'.2⟩
  have hxB : x ∈ ball P R := ball_subset_ball hsR' hxs.2
  have hx'B : x' ∈ ball P R := ball_subset_ball hsR' hx's.2
  have hux := hu0 x hxB
  have hux' := hu0 x' hx'B
  have hvx := hv0 x hxB
  have hvx' := hv0 x' hx'B
  have hK : 0 ≤ (C₃ * C₂) ^ 2 * (u x * v x') := by positivity
  rcases huy0.eq_or_lt with huy | huy
  · obtain ⟨J, -, h1, -⟩ := h.ladder hM hP hsR1 hu (fun z hz ↦ hu0 z hz.2) hx's hy hyd8
    rw [← huy, mul_zero] at h1
    rw [le_antisymm h1 hux', mul_zero]; exact hK
  rcases hvy0.eq_or_lt with hvy | hvy
  · obtain ⟨J, -, h1, -⟩ := h.ladder hM hP hsR1 hv (fun z hz ↦ hv0 z hz.2) hxs hy hyd8
    rw [← hvy, mul_zero] at h1
    rw [le_antisymm h1 hvx, zero_mul]; exact hK
  have h1 := hA x hx
  have h2 := hB x' hx'
  have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
  have hpos : 0 < u y * v y := mul_pos huy hvy
  refine le_of_mul_le_mul_left ?_ hpos
  calc u y * v y * (v x * u x') = u y * v x * (v y * u x') := by ring
    _ ≤ C₃ * (C₂ * v y) * u x * (C₃ * (C₂ * u y) * v x') := h12
    _ = u y * v y * ((C₃ * C₂) ^ 2 * (u x * v x')) := by ring

/-- **Comparison with a nonnegative harmonic function** (not vanishing on `∂D`). If `Z ≥ 0` is
continuous on `ball P R` and harmonic in `D ∩ ball P R`, and `v ≥ 0` is continuous on `ball P R`,
harmonic in `D ∩ ball P R` and zero off `D`, then `Z y * v x ≤ C₃ C₂ v y * Z x` on
`D ∩ ball P (s / 3)`, for a reference point `y ∈ D ∩ ball P s` with `dist(y, Dᶜ) > s / (4 M)`. -/
theorem le_mul_of_harmonic_nonneg (hd : 1 ≤ d) (h : IsNTAPatch D P R M N) (hM : 1 ≤ M)
    (hP : P ∉ D) {k J₀ L g : ℕ} (hk1 : 2 * M + 1 ≤ k) (hk2 : (N (48 * M) : ℝ) + 2 ≤ k)
    (hka : (1 - (2 ^ d)⁻¹ * M⁻¹) ^ k ≤ (2 * ((6 : ℝ) ^ d) ^ N (48 * M))⁻¹)
    (hJ₀ : 24 * (k : ℝ) ≤ 2 ^ J₀)
    (hL : (1 - (2 ^ d)⁻¹ * M⁻¹) ^ L ≤ (4 * ((6 : ℝ) ^ d) ^ N (48 * M))⁻¹)
    (hg : 16 * 3 ^ (L + 1) ≤ 2 ^ g) {s : ℝ} (hsR : 2 * ((N (48 * M) + 6) * s) ≤ R)
    {Z v : E d → ℝ} (hZc : ContinuousOn Z (ball P R)) (hZ : HarmonicOnNhd Z (D ∩ ball P R))
    (hZ0 : ∀ x ∈ ball P R, 0 ≤ Z x)
    (hvc : ContinuousOn v (ball P R)) (hv : HarmonicOnNhd v (D ∩ ball P R))
    (hv0 : ∀ x ∈ ball P R, 0 ≤ v x) (hvD : ∀ x ∈ ball P R \ D, v x = 0) {y : E d}
    (hy : y ∈ D ∩ ball P s) (hyd : s / (4 * M) < infDist y Dᶜ) :
    ∀ x ∈ D ∩ ball P (s / 3), Z y * v x ≤
      (2 * ((6 : ℝ) ^ d) ^ N (48 * M) + 1) * (((6 : ℝ) ^ d) ^ N (48 * M)) ^ (J₀ + 2) *
        ((((6 : ℝ) ^ d) ^ N (48 * M)) ^ (g + 2) * v y) * Z x := by
  have hs : 0 < s := pos_of_mem_ball hy.2
  have hn : (0 : ℝ) ≤ N (48 * M) := Nat.cast_nonneg _
  have hM0 : 0 < M := by linarith
  have hsR1 : (N (48 * M) + 6) * s ≤ R := by nlinarith
  have hsR' : s ≤ R := by nlinarith
  have hyd8 : s / (8 * M) < infDist y Dᶜ :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left hs.le (by positivity) (by linarith)) hyd
  have hcv := h.carleson hd hM hP hL hg hsR hvc hv hv0 hvD hy hyd
  exact h.comparison hd hM hP hk1 hk2 hka hJ₀ hsR1 hZc hZ hZ0 hvc
    (HarmonicOnNhd.isViscSubharmonicOn (h.isOpen.inter isOpen_ball) hv)
    (fun x hx ↦ (hvD x hx).le) (mul_nonneg (by positivity) (hv0 y (ball_subset_ball hsR' hy.2)))
    hcv hy hyd8

end IsNTAPatch

/-- The constants of the boundary Harnack principle exist. -/
theorem exists_boundaryHarnack_constants (d : ℕ) {M : ℝ} (hM : 1 ≤ M) (N : ℝ → ℕ) :
    ∃ k J₀ L g : ℕ, 2 * M + 1 ≤ k ∧ (N (48 * M) : ℝ) + 2 ≤ k ∧
      (1 - (2 ^ d)⁻¹ * M⁻¹) ^ k ≤ (2 * ((6 : ℝ) ^ d) ^ N (48 * M))⁻¹ ∧
      24 * (k : ℝ) ≤ 2 ^ J₀ ∧
      (1 - (2 ^ d)⁻¹ * M⁻¹) ^ L ≤ (4 * ((6 : ℝ) ^ d) ^ N (48 * M))⁻¹ ∧
      16 * 3 ^ (L + 1) ≤ 2 ^ g := by
  obtain ⟨k, hk1, hk2, hka⟩ := exists_boundaryHarnack_k d hM N
  obtain ⟨J₀, hJ₀⟩ := pow_unbounded_of_one_lt (24 * (k : ℝ)) (one_lt_two)
  have hM0 : 0 < M := by linarith
  have hθ : 0 < (2 ^ d : ℝ)⁻¹ * M⁻¹ := by positivity
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < (4 * ((6 : ℝ) ^ d) ^ N (48 * M))⁻¹ by positivity)
    (show 1 - (2 ^ d : ℝ)⁻¹ * M⁻¹ < 1 by linarith)
  exact ⟨k, J₀, L, 16 * 3 ^ (L + 1), hk1, hk2, hka, hJ₀.le, hL.le, (Nat.lt_two_pow_self).le⟩

/-- **Local boundary Harnack principle in NTA patches** (De Silva–Savin; a local form of
the Jerison–Kenig boundary Harnack principle). Given `d ≥ 1`, `M ≥ 1` and `N`, there is
`C > 0` such that: if
`IsNTAPatch D P R M N` with `P ∈ frontier D`, and `u, v ≥ 0` are continuous on `ball P R`, harmonic
in `D ∩ ball P R` and zero off `D`, then `v x * u x' ≤ C * (u x * v x')` for all
`x, x' ∈ D ∩ ball P (R / (6 (N (48 M) + 6)))`. -/
theorem boundaryHarnack (hd : 1 ≤ d) {M : ℝ} (hM : 1 ≤ M) (N : ℝ → ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Set (E d)} {P : E d} {R : ℝ} {u v : E d → ℝ},
      IsNTAPatch D P R M N → P ∈ frontier D →
      ContinuousOn u (ball P R) → HarmonicOnNhd u (D ∩ ball P R) → (∀ x ∈ ball P R, 0 ≤ u x) →
      (∀ x ∈ ball P R \ D, u x = 0) →
      ContinuousOn v (ball P R) → HarmonicOnNhd v (D ∩ ball P R) → (∀ x ∈ ball P R, 0 ≤ v x) →
      (∀ x ∈ ball P R \ D, v x = 0) →
      ∀ x ∈ D ∩ ball P (R / (6 * (N (48 * M) + 6))),
        ∀ x' ∈ D ∩ ball P (R / (6 * (N (48 * M) + 6))), v x * u x' ≤ C * (u x * v x') := by
  obtain ⟨k, J₀, L, g, hk1, hk2, hka, hJ₀, hL, hg⟩ := exists_boundaryHarnack_constants d hM N
  refine ⟨(((2 * ((6 : ℝ) ^ d) ^ N (48 * M) + 1) * (((6 : ℝ) ^ d) ^ N (48 * M)) ^ (J₀ + 2)) *
        (((6 : ℝ) ^ d) ^ N (48 * M)) ^ (g + 2)) ^ 2, by positivity,
    fun {D P R u v} h hPF huc hu hu0 huD hvc hv hv0 hvD x hx x' hx' ↦ ?_⟩
  have hn : (0 : ℝ) ≤ N (48 * M) := Nat.cast_nonneg _
  have hR : 0 < R := by
    have := pos_of_mem_ball hx.2
    have h6 : (0 : ℝ) < 6 * (N (48 * M) + 6) := by positivity
    exact (div_pos_iff_of_pos_right h6).1 this
  set s := R / (2 * (N (48 * M) + 6)) with hs
  have hs0 : 0 < s := by positivity
  have hsR : 2 * ((N (48 * M) + 6) * s) ≤ R := by
    rw [hs]; field_simp; rfl
  have e : R / (6 * (N (48 * M) + 6)) = s / 3 := by rw [hs]; field_simp; ring
  rw [e] at hx hx'
  exact h.boundaryHarnack_ratio hd hM hPF hk1 hk2 hka hJ₀ hL hg hs0 hsR huc hu hu0 huD hvc hv
    hv0 hvD x hx x' hx'

end EllipticBernoulli
