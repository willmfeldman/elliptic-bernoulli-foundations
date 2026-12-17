/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Harmonic.BoundaryHarnackLadder

/-!
# The Carleson estimate in an NTA patch

Let `IsNTAPatch D P R M N` with `P ∉ D`, `H = (6 ^ d) ^ N (48 M)`, `θ = 2⁻ᵈ M⁻¹`.

* `IsViscSubharmonicOn.congr`: viscosity subharmonicity only depends on the values in the set.
* `IsNTAPatch.boundary_decay`, `IsNTAPatch.boundary_decay_iter`: for `φ` continuous and
  subharmonic in `ball P R` with `φ ≤ 0` off `D`, at a boundary point `z`:
  `φ ≤ m` on `ball z (3 ρ)` implies `φ ≤ (1 - θ) m` on `ball z ρ` (and `(1 - θ) ^ L m` after `L`
  steps).
* `IsNTAPatch.carleson`: **Carleson estimate.** If `v ≥ 0` is continuous on `ball P R`, harmonic
  in `D ∩ ball P R` and zero off `D`, then `v x ≤ H ^ (g + 2) v y` for `x, y ∈ D ∩ ball P s`
  with `dist(y, Dᶜ) > s / (4 M)`, when `2 (N (48 M) + 6) s ≤ R`; here `L, g` satisfy
  `(1 - θ) ^ L ≤ (4 H)⁻¹` and `16 · 3 ^ (L + 1) ≤ 2 ^ g`.

The proof is the sequence argument of Caffarelli–Fabes–Mortola–Salsa (as in De Silva–Savin,
Remark 3.1): if `v x₀` is too large, the ladder estimate forces `x₀` close to `∂D`, and the
boundary decay produces a nearby point where `v` is twice as large (times `H`); the points
converge, contradicting the boundedness of `v` on a compact ball.

## References

* L. Caffarelli, E. Fabes, S. Mortola, S. Salsa, *Boundary behavior of nonnegative solutions of
  elliptic operators in divergence form*, Indiana Univ. Math. J. 30 (1981).
* D. De Silva, O. Savin, *A short proof of Boundary Harnack Inequality*, J. Differential Equations
  269 (2020), arXiv:1909.00062.
-/

open InnerProductSpace MeasureTheory Metric Module Set Filter Topology
open scoped ContDiff Laplacian

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- Viscosity subharmonicity on `U` only depends on the values on `U`. -/
theorem IsViscSubharmonicOn.congr {U : Set (E d)} {f g : E d → ℝ} (hf : IsViscSubharmonicOn f U)
    (hfg : EqOn f g U) : IsViscSubharmonicOn g U := by
  intro φ hφ x hx ⟨hxU, heq, hle⟩
  refine hf φ hφ x hx ⟨hxU, by rw [heq, hfg hxU], ?_⟩
  filter_upwards [hle, self_mem_nhdsWithin] with y hy hyU
  rwa [hfg hyU]

/-- A nonnegative function, continuous on `U`, harmonic in `D ∩ U` and zero off `D`, is viscosity
subharmonic in `U`. -/
theorem isViscSubharmonicOn_of_harmonic_of_nonpos {D U : Set (E d)} (hD : IsOpen D)
    (hU : IsOpen U) {v : E d → ℝ} (hv : HarmonicOnNhd v (D ∩ U)) (hv0 : ∀ x ∈ U, 0 ≤ v x)
    (hvD : ∀ x ∈ U \ D, v x ≤ 0) : IsViscSubharmonicOn v U :=
  (IsViscSubharmonicOn.max_zero hU (HarmonicOnNhd.isViscSubharmonicOn (hD.inter hU) hv) hvD).congr
    fun x hx ↦ max_eq_left (hv0 x hx)

namespace IsNTAPatch

variable {D : Set (E d)} {P : E d} {R M : ℝ} {N : ℝ → ℕ}

/-- **Boundary decay.** One step. -/
theorem boundary_decay (hd : 1 ≤ d) (h : IsNTAPatch D P R M N) (hM : 1 ≤ M) {φ : E d → ℝ}
    (hφ : IsViscSubharmonicOn φ (ball P R)) (hφc : ContinuousOn φ (ball P R))
    (hφD : ∀ x ∈ ball P R \ D, φ x ≤ 0) {z : E d} (hz : z ∈ frontier D) {ρ : ℝ} (hρ : 0 < ρ)
    (hzB : closedBall z (3 * ρ) ⊆ ball P R) (hρR : ρ < R) {m : ℝ} (hm : 0 ≤ m)
    (hle : ∀ x ∈ ball z (3 * ρ), φ x ≤ m) :
    ∀ x ∈ ball z ρ, φ x ≤ (1 - (2 ^ d)⁻¹ * M⁻¹) * m := by
  intro x hx
  have hxz := mem_ball.1 hx
  have hzP : z ∈ ball P R := hzB (mem_closedBall_self (by positivity))
  have hB : closedBall x (2 * ρ) ⊆ ball P R := fun p hp ↦ hzB (by
    rw [mem_closedBall] at hp ⊢; have := dist_triangle p x z; linarith)
  have hle' : ∀ p ∈ ball x (2 * ρ), φ p ≤ m := fun p hp ↦ hle p (by
    rw [mem_ball] at hp ⊢; have := dist_triangle p x z; linarith)
  have hAB : ball z ρ \ D ⊆ ball x (2 * ρ) := fun p hp ↦ by
    have := mem_ball.1 hp.1; rw [mem_ball]
    have := dist_triangle p z x; rw [dist_comm z x] at this; linarith
  have hA0 : ∀ p ∈ ball z ρ \ D, φ p ≤ 0 := fun p hp ↦
    hφD p ⟨hB (ball_subset_closedBall (hAB hp)), hp.2⟩
  have hden := h.density_real (by linarith) ⟨hz, hzP⟩ hρ hρR
  have hθA : (2 ^ d)⁻¹ * M⁻¹ * volume.real (ball x (2 * ρ)) ≤ volume.real (ball z ρ \ D) := by
    refine le_trans (le_of_eq ?_) hden
    rw [volume_real_ball hd x (by positivity), volume_real_ball hd z hρ.le, mul_pow]
    field_simp
  exact hφ.le_of_le_of_nonpos_on hd hφc (by positivity) hB hm hle'
    (measurableSet_ball.diff h.isOpen.measurableSet) hAB hA0 hθA

/-- **Boundary decay**, iterated `L` times. -/
theorem boundary_decay_iter (hd : 1 ≤ d) (h : IsNTAPatch D P R M N) (hM : 1 ≤ M)
    {φ : E d → ℝ} (hφ : IsViscSubharmonicOn φ (ball P R)) (hφc : ContinuousOn φ (ball P R))
    (hφD : ∀ x ∈ ball P R \ D, φ x ≤ 0) {z : E d} (hz : z ∈ frontier D) (L : ℕ) {m : ℝ}
    (hm : 0 ≤ m) : ∀ {ρ : ℝ}, 0 < ρ → closedBall z (3 ^ L * ρ) ⊆ ball P R → 3 ^ L * ρ < R →
      (∀ x ∈ ball z (3 ^ L * ρ), φ x ≤ m) →
      ∀ x ∈ ball z ρ, φ x ≤ (1 - (2 ^ d)⁻¹ * M⁻¹) ^ L * m := by
  have hθ1 : 0 ≤ 1 - (2 ^ d : ℝ)⁻¹ * M⁻¹ := by
    have h1 : (2 ^ d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have h2 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
    nlinarith [inv_nonneg.2 (show (0 : ℝ) ≤ 2 ^ d by positivity),
      inv_nonneg.2 (by linarith : (0 : ℝ) ≤ M)]
  induction L with
  | zero => intro ρ _ _ _ hle; simpa using hle
  | succ L ih =>
    intro ρ hρ hB hR hle
    have e : 3 ^ (L + 1) * ρ = 3 ^ L * (3 * ρ) := by ring
    rw [e] at hB hR hle
    have h3 := ih (by positivity) hB hR hle
    have h1L : (1 : ℝ) ≤ 3 ^ L := one_le_pow₀ (by norm_num)
    have := h.boundary_decay hd hM hφ hφc hφD hz hρ
      ((closedBall_subset_closedBall (by nlinarith)).trans hB) (by nlinarith)
      (by positivity) h3
    intro x hx
    rw [pow_succ]
    linarith [this x hx]

/-- **Carleson estimate.** See the module docstring. -/
theorem carleson (hd : 1 ≤ d) (h : IsNTAPatch D P R M N) (hM : 1 ≤ M) (hP : P ∉ D) {L g : ℕ}
    (hL : (1 - (2 ^ d)⁻¹ * M⁻¹) ^ L ≤ (4 * ((6 : ℝ) ^ d) ^ N (48 * M))⁻¹)
    (hg : 16 * 3 ^ (L + 1) ≤ 2 ^ g) {s : ℝ} (hsR : 2 * ((N (48 * M) + 6) * s) ≤ R)
    {v : E d → ℝ} (hvc : ContinuousOn v (ball P R)) (hv : HarmonicOnNhd v (D ∩ ball P R))
    (hv0 : ∀ x ∈ ball P R, 0 ≤ v x) (hvD : ∀ x ∈ ball P R \ D, v x = 0) {y : E d}
    (hy : y ∈ D ∩ ball P s) (hyd : s / (4 * M) < infDist y Dᶜ) :
    ∀ x ∈ D ∩ ball P s, v x ≤ (((6 : ℝ) ^ d) ^ N (48 * M)) ^ (g + 2) * v y := by
  set H : ℝ := ((6 : ℝ) ^ d) ^ N (48 * M) with hH
  have hH1 : 1 ≤ H := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hM0 : 0 < M := by linarith
  have hne : Dᶜ.Nonempty := ⟨P, hP⟩
  have hD := h.isOpen
  have hs : 0 < s := pos_of_mem_ball hy.2
  have hn : (0 : ℝ) ≤ N (48 * M) := Nat.cast_nonneg _
  have hsR1 : (N (48 * M) + 6) * s ≤ R := by nlinarith
  have hsR2 : (N (48 * M) + 6) * (2 * s) ≤ R := by linarith
  have h12s : 12 * s ≤ R := by nlinarith
  have hvsub : IsViscSubharmonicOn v (ball P R) :=
    isViscSubharmonicOn_of_harmonic_of_nonpos hD isOpen_ball hv hv0 fun x hx ↦ (hvD x hx).le
  have hvf0 : ∀ z ∈ D ∩ ball P R, 0 ≤ v z := fun z hz ↦ hv0 z hz.2
  intro x₀ hx₀
  -- the degenerate case
  have hyd8 : s / (8 * M) < infDist y Dᶜ :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left hs.le (by positivity) (by linarith)) hyd
  rcases (hv0 y (mem_ball.2 (by have := hy.2; rw [mem_ball] at this; linarith))).eq_or_lt with
    hvy | hvy
  · obtain ⟨J, -, h1, -⟩ := h.ladder hM hP hsR1 hv hvf0 hx₀ hy hyd8
    rw [← hvy, mul_zero] at h1 ⊢
    exact h1
  -- the sequence
  by_contra hcon
  push Not at hcon
  set C₂ := H ^ (g + 2)
  obtain ⟨B, hB⟩ : BddAbove (v '' closedBall P (3 / 2 * s)) :=
    (isCompact_closedBall P _).bddAbove_image (hvc.mono (closedBall_subset_ball (by linarith)))
  have hseq : ∀ j : ℕ, ∃ q ∈ D, dist q P < s * (3 / 2 - (1 / 2) ^ (j + 1)) ∧
      (2 * H) ^ j * C₂ * v y < v q := by
    intro j
    induction j with
    | zero => exact ⟨x₀, hx₀.1, by have := hx₀.2; rw [mem_ball] at this; linarith, by simpa⟩
    | succ j ih =>
      obtain ⟨q, hqD, hqP, hvq⟩ := ih
      set hh : ℝ := (1 / 2) ^ (j + 1) with hhdef
      have hhalf : 0 < hh := by positivity
      have hhalf1 : hh ≤ 1 / 2 := by
        rw [hhdef, pow_succ]
        have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hsh0 : 0 ≤ s * hh := by positivity
      have hsh1 : s * hh ≤ s / 2 := by nlinarith
      have hq2s : q ∈ D ∩ ball P (2 * s) := ⟨hqD, mem_ball.2 (by linarith)⟩
      have hy2s : y ∈ D ∩ ball P (2 * s) := ⟨hy.1, ball_subset_ball (by linarith) hy.2⟩
      obtain ⟨J, hJt, h1, -⟩ := h.ladder hM hP hsR2 hv hvf0 hq2s hy2s
        (by rw [show 2 * s / (8 * M) = s / (4 * M) by field_simp; norm_num]; exact hyd)
      -- `J > j + g`
      have hJ : j + g + 1 ≤ J := by
        by_contra hJ
        push Not at hJ
        have : H ^ J ≤ H ^ (j + g) := pow_le_pow_right₀ hH1 (by omega)
        have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        have : (2 * H) ^ j * C₂ * v y ≥ H ^ (J + 2) * v y := by
          rw [mul_pow]
          have : H ^ (J + 2) ≤ 2 ^ j * H ^ j * C₂ := by
            calc H ^ (J + 2) = H ^ J * H ^ 2 := by ring
              _ ≤ H ^ (j + g) * H ^ 2 := by gcongr
              _ = 1 * H ^ j * C₂ := by simp only [C₂]; ring
              _ ≤ 2 ^ j * H ^ j * C₂ := by gcongr
          exact mul_le_mul_of_nonneg_right this hvy.le
        linarith
      set t := infDist q Dᶜ
      have ht0 : 0 < t := infDist_compl_pos hD hne hqD
      have h2J : (2 : ℝ) ^ (j + g + 1) ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hJ
      have htg : 2 ^ (j + 1) * (2 ^ g * t) ≤ 4 * s := by
        have : (2 : ℝ) ^ (j + 1) * (2 ^ g * t) = 2 ^ (j + g + 1) * t := by ring
        rw [this]
        exact le_trans (mul_le_mul_of_nonneg_right h2J ht0.le) (by linarith)
      have h3L : (3 : ℝ) ^ (L + 1) * 16 ≤ 2 ^ g := by exact_mod_cast hg.trans' (by ring_nf; rfl)
      have hpow : hh * 2 ^ (j + 1) = 1 := by
        rw [hhdef, ← mul_pow]; norm_num
      -- `3 ^ (L + 1) t ≤ s hh / 4`
      have h3t : 3 ^ (L + 1) * t * 4 ≤ s * hh := by
        have hX : 2 ^ (j + 1) * (3 ^ (L + 1) * t * 16) ≤ 4 * s := by
          refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) htg
          have := mul_le_mul_of_nonneg_right h3L ht0.le
          linarith
        have := mul_le_mul_of_nonneg_left hX hhalf.le
        rw [← mul_assoc, hpow, one_mul] at this
        linarith
      obtain ⟨z, hzF, hqz⟩ := exists_mem_frontier_dist_eq_infDist hD hne hqD
      have h3L0 : (1 : ℝ) ≤ 3 ^ L := one_le_pow₀ (by norm_num)
      have h3e : (3 : ℝ) ^ (L + 1) * t = 3 * (3 ^ L * t) := by ring
      have hA : 3 ^ L * t * 12 ≤ s * hh := by linarith
      have hB' : t ≤ 3 ^ L * t := le_mul_of_one_le_left ht0.le h3L0
      have hzq : dist z P ≤ t + dist q P := by
        have := dist_triangle z q P
        rw [dist_comm z q, hqz] at this; exact this
      have hzB : closedBall z (3 ^ L * (2 * t)) ⊆ ball P R := fun p hp ↦ by
        rw [mem_closedBall] at hp; rw [mem_ball]
        have := dist_triangle p z P
        linarith
      -- some point of the big ball has `v > 2 H v q`
      have hvq0 : 0 < v q := lt_of_le_of_lt (by positivity) hvq
      obtain ⟨p, hp, hvp⟩ : ∃ p ∈ ball z (3 ^ L * (2 * t)), 2 * H * v q < v p := by
        by_contra hno
        push Not at hno
        have := h.boundary_decay_iter hd hM hvsub hvc (fun x hx ↦ (hvD x hx).le) hzF L
          (by positivity) (by positivity) hzB (by linarith) hno q
          (mem_ball.2 (by rw [hqz]; linarith))
        have : (1 - (2 ^ d)⁻¹ * M⁻¹) ^ L * (2 * H * v q) ≤ v q / 2 := by
          calc (1 - (2 ^ d)⁻¹ * M⁻¹) ^ L * (2 * H * v q)
              ≤ (4 * H)⁻¹ * (2 * H * v q) := by gcongr
            _ = v q / 2 := by field_simp; ring
        linarith
      have hpD : p ∈ D := by
        by_contra hpD
        have hpR : p ∈ ball P R := hzB (ball_subset_closedBall hp)
        rw [hvD p ⟨hpR, hpD⟩] at hvp
        have : 0 < 2 * H * v q := by positivity
        linarith
      refine ⟨p, hpD, ?_, ?_⟩
      · have := mem_ball.1 hp
        have := dist_triangle p z P
        have e : (1 / 2 : ℝ) ^ (j + 1 + 1) = hh / 2 := by rw [hhdef, pow_succ]; ring
        rw [e]
        linarith
      · calc (2 * H) ^ (j + 1) * C₂ * v y = 2 * H * ((2 * H) ^ j * C₂ * v y) := by ring
          _ < 2 * H * v q := by gcongr
          _ < v p := hvp
  -- contradiction with boundedness
  have hC₂ : 0 < C₂ * v y := by positivity
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (B / (C₂ * v y)) (show (1 : ℝ) < 2 * H by linarith)
  obtain ⟨q, -, hqP, hvq⟩ := hseq j
  have hh0 : (0 : ℝ) ≤ s * (1 / 2) ^ (j + 1) := by positivity
  have hqB : v q ≤ B := hB ⟨q, mem_closedBall.2 (by linarith), rfl⟩
  rw [div_lt_iff₀ hC₂] at hj
  have : (2 * H) ^ j * C₂ * v y = C₂ * v y * (2 * H) ^ j := by ring
  linarith

end IsNTAPatch

end EllipticBernoulli
