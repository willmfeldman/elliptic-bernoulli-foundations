/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Harmonic.BoundaryHarnackPositivity

/-!
# The corkscrew ladder: Harnack inequality with polynomial loss

In an NTA patch `IsNTAPatch D P R M N` (`P ∉ D`), a point `x ∈ D ∩ ball P s` at distance `t` from
`Dᶜ` is joined to a reference point `y` (at distance `> s / (8 M)` from `Dᶜ`) by Harnack chains
through the corkscrew points of the nearest boundary point of `x` at the dyadic scales `2 ^ j t`
(as in Jerison–Kenig). This gives, for nonnegative harmonic `f`,
`f x ≤ H ^ (J + 2) f y` and `f y ≤ H ^ (J + 2) f x` with `2 ^ J t ≤ 2 s`, where
`H = (6 ^ d) ^ N (48 M)`; i.e. a loss polynomial in `s / t`.

* `IsNTAPatch.harmonic_link`: one Harnack chain, with all bookkeeping of the patch.
* `IsNTAPatch.ladder`: the ladder estimate.

## References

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

/-- One Harnack chain in a patch, between `x₁ ∈ ball P (4 s)` and `x₂ ∈ ball P R`, at a scale
`ε ≤ s`, for `f ≥ 0` harmonic in `D ∩ ball P R`, when `(N (48 M) + 6) s ≤ R`. -/
theorem harmonic_link (h : IsNTAPatch D P R M N) (hM : 1 ≤ M) {s : ℝ}
    (hsR : (N (48 * M) + 6) * s ≤ R) {f : E d → ℝ} (hf : HarmonicOnNhd f (D ∩ ball P R))
    (hf0 : ∀ z ∈ D ∩ ball P R, 0 ≤ f z) {x₁ x₂ : E d} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D)
    (hx₁P : dist x₁ P < 4 * s) (hx₂P : dist x₂ P < R) {ε : ℝ} (hε : 0 < ε) (hεs : ε ≤ s)
    (h₁ : ε < infDist x₁ Dᶜ) (h₂ : ε < infDist x₂ Dᶜ) (h12 : dist x₁ x₂ < 48 * M * ε) :
    f x₁ ≤ (6 ^ d) ^ N (48 * M) * f x₂ ∧ f x₂ ≤ (6 ^ d) ^ N (48 * M) * f x₁ := by
  have hn : (0 : ℝ) ≤ N (48 * M) := Nat.cast_nonneg _
  have hs : 0 < s := hε.trans_le hεs
  have hnε : (N (48 * M) + 2) * ε ≤ (N (48 * M) + 2) * s := by gcongr
  have hV : D ∩ ball x₁ ((N (48 * M) + 2) * ε) ⊆ D ∩ ball P R := fun q hq ↦ ⟨hq.1, by
    have := mem_ball.1 hq.2
    rw [mem_ball]
    have := dist_triangle q x₁ P
    nlinarith⟩
  exact h.harmonic_chain hM hε ⟨hx₁, mem_ball.2 (by nlinarith)⟩ ⟨hx₂, hx₂P⟩ h₁ h₂ h12 hV hf hf0

/-- **The corkscrew ladder.** See the module docstring. -/
theorem ladder (h : IsNTAPatch D P R M N) (hM : 1 ≤ M) (hP : P ∉ D) {s : ℝ}
    (hsR : (N (48 * M) + 6) * s ≤ R) {f : E d → ℝ} (hf : HarmonicOnNhd f (D ∩ ball P R))
    (hf0 : ∀ z ∈ D ∩ ball P R, 0 ≤ f z) {x y : E d} (hx : x ∈ D ∩ ball P s)
    (hy : y ∈ D ∩ ball P s) (hyd : s / (8 * M) < infDist y Dᶜ) :
    ∃ J : ℕ, 2 ^ J * infDist x Dᶜ ≤ 2 * s ∧
      f x ≤ ((6 ^ d) ^ N (48 * M)) ^ (J + 2) * f y ∧
      f y ≤ ((6 ^ d) ^ N (48 * M)) ^ (J + 2) * f x := by
  set H : ℝ := (6 ^ d) ^ N (48 * M) with hH
  have hH1 : 1 ≤ H := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hM0 : 0 < M := by linarith
  have hne : Dᶜ.Nonempty := ⟨P, hP⟩
  have hD := h.isOpen
  have hs : 0 < s := pos_of_mem_ball hx.2
  have hn : (0 : ℝ) ≤ N (48 * M) := Nat.cast_nonneg _
  have hRs : 6 * s ≤ R := by nlinarith
  set t := infDist x Dᶜ with ht
  have ht0 : 0 < t := infDist_compl_pos hD hne hx.1
  have hxP : dist x P < s := hx.2
  have hts : t < s := (infDist_compl_le_dist hP).trans_lt hxP
  obtain ⟨z, hzF, hxz⟩ := exists_mem_frontier_dist_eq_infDist hD hne hx.1
  have hzP : dist z P < 2 * s := by
    have := dist_triangle z x P; rw [dist_comm z x] at this; linarith
  -- the number of rungs
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := s / t) (y := (2 : ℝ))
    (by rw [le_div_iff₀ ht0, one_mul]; exact hts.le) (by norm_num)
  rw [le_div_iff₀ ht0] at hn1
  rw [div_lt_iff₀ ht0] at hn2
  set J := n + 1
  have hJ1 : s < 2 ^ J * t := hn2
  have hJ2 : 2 ^ J * t ≤ 2 * s := by rw [pow_succ]; linarith
  -- the rungs `A j`, `j ≤ J`, by induction
  have hrung : ∀ j : ℕ, j ≤ J → ∃ A, A ∈ ball z (2 ^ j * t) ∧ ball A (2 ^ j * t / M) ⊆ D ∧
      f x ≤ H ^ (j + 1) * f A ∧ f A ≤ H ^ (j + 1) * f x := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨A, hAz, hAD⟩ := h.corkscrew z ⟨hzF, mem_ball.2 (by linarith)⟩ t ht0 (by linarith)
      have hAd : t / M ≤ infDist A Dᶜ := le_infDist_compl_of_ball_subset hne hAD
      have hεt : t / (2 * M) < t / M := div_lt_div_of_pos_left ht0 hM0 (by linarith)
      have hεt' : t / (2 * M) < t := by
        rw [div_lt_iff₀ (by linarith)]; nlinarith
      have hAz' : dist A z < t := hAz
      have hxA : dist x A < 48 * M * (t / (2 * M)) := by
        have := dist_triangle x z A
        rw [dist_comm z A] at this
        have : 48 * M * (t / (2 * M)) = 24 * t := by field_simp; norm_num
        linarith
      have hAP : dist A P < R := by
        have := dist_triangle A z P; linarith
      have := h.harmonic_link hM hsR hf hf0 hx.1 (hAD (mem_ball_self (by positivity)))
        (by linarith) hAP (by positivity) (by linarith) hεt' (hεt.trans_le hAd) hxA
      exact ⟨A, by simpa using hAz, by simpa using hAD, by simpa using this.1,
        by simpa using this.2⟩
    | succ j ih =>
      intro hj
      obtain ⟨A, hAz, hAD, hA1, hA2⟩ := ih (by omega)
      have hρ0 : 0 < 2 ^ j * t := by positivity
      have hjJ : 2 ^ (j + 1) * t ≤ 2 * s := le_trans (by gcongr; norm_num) hJ2
      obtain ⟨A', hA'z, hA'D⟩ := h.corkscrew z ⟨hzF, mem_ball.2 (by linarith)⟩ (2 ^ (j + 1) * t)
        (by positivity) (by linarith)
      have hAd : 2 ^ j * t / M ≤ infDist A Dᶜ := le_infDist_compl_of_ball_subset hne hAD
      have hA'd : 2 ^ (j + 1) * t / M ≤ infDist A' Dᶜ :=
        le_infDist_compl_of_ball_subset hne hA'D
      have hpow : 2 ^ (j + 1) * t = 2 * (2 ^ j * t) := by ring
      set ρ := 2 ^ j * t
      have hε1 : ρ / (2 * M) < ρ / M := div_lt_div_of_pos_left hρ0 hM0 (by linarith)
      have hε2 : ρ / (2 * M) < 2 ^ (j + 1) * t / M := by
        rw [hpow]; exact hε1.trans (div_lt_div_of_pos_right (by linarith) hM0)
      have hεs : ρ / (2 * M) ≤ s := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hAz' : dist A z < ρ := hAz
      have hA'z' : dist A' z < 2 ^ (j + 1) * t := hA'z
      have hAA' : dist A A' < 48 * M * (ρ / (2 * M)) := by
        have := dist_triangle A z A'
        rw [dist_comm z A'] at this
        have : 48 * M * (ρ / (2 * M)) = 24 * ρ := by field_simp; norm_num
        linarith
      have hAP : dist A P < 4 * s := by
        have := dist_triangle A z P; linarith
      have hA'P : dist A' P < R := by
        have := dist_triangle A' z P; linarith
      have := h.harmonic_link hM hsR hf hf0 (hAD (mem_ball_self (by positivity)))
        (hA'D (mem_ball_self (by positivity))) hAP hA'P (by positivity) hεs
        (hε1.trans_le hAd) (hε2.trans_le hA'd) hAA'
      have hfx : 0 ≤ f x := hf0 x ⟨hx.1, mem_ball.2 (by linarith)⟩
      have hfA : 0 ≤ f A := hf0 A ⟨hAD (mem_ball_self (by positivity)), mem_ball.2 (by linarith)⟩
      have hHj : 0 ≤ H ^ (j + 1) := by positivity
      refine ⟨A', hA'z, hA'D, ?_, ?_⟩
      · calc f x ≤ H ^ (j + 1) * f A := hA1
          _ ≤ H ^ (j + 1) * (H * f A') := by gcongr; exact this.1
          _ = H ^ (j + 1 + 1) * f A' := by ring
      · calc f A' ≤ H * f A := this.2
          _ ≤ H * (H ^ (j + 1) * f x) := by gcongr
          _ = H ^ (j + 1 + 1) * f x := by ring
  -- the last link, to `y`
  obtain ⟨A, hAz, hAD, hA1, hA2⟩ := hrung J le_rfl
  have hAd : 2 ^ J * t / M ≤ infDist A Dᶜ := le_infDist_compl_of_ball_subset hne hAD
  have hε1 : s / (8 * M) < 2 ^ J * t / M := by
    rw [div_lt_div_iff₀ (by positivity) hM0]; nlinarith
  have hεs : s / (8 * M) ≤ s := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hAz' : dist A z < 2 ^ J * t := hAz
  have hAy : dist A y < 48 * M * (s / (8 * M)) := by
    have := dist_triangle A z y
    have := dist_triangle z P y
    have hyP : dist P y < s := by rw [dist_comm]; exact hy.2
    have : 48 * M * (s / (8 * M)) = 6 * s := by field_simp; norm_num
    linarith
  have hAP : dist A P < 4 * s := by
    have := dist_triangle A z P; linarith
  have := h.harmonic_link hM hsR hf hf0 (hAD (mem_ball_self (by positivity))) hy.1 hAP
    (by have := hy.2; rw [mem_ball] at this; linarith) (by positivity) hεs
    (hε1.trans_le hAd) hyd hAy
  have hfy : 0 ≤ f y := hf0 y ⟨hy.1, mem_ball.2 (by have := hy.2; rw [mem_ball] at this; linarith)⟩
  have hfx : 0 ≤ f x := hf0 x ⟨hx.1, mem_ball.2 (by linarith)⟩
  have hHJ : 0 ≤ H ^ (J + 1) := by positivity
  refine ⟨J, hJ2, ?_, ?_⟩
  · calc f x ≤ H ^ (J + 1) * f A := hA1
      _ ≤ H ^ (J + 1) * (H * f y) := by gcongr; exact this.1
      _ = H ^ (J + 2) * f y := by ring
  · calc f y ≤ H * f A := this.2
      _ ≤ H * (H ^ (J + 1) * f x) := by gcongr
      _ = H ^ (J + 2) * f x := by ring

end IsNTAPatch

end EllipticBernoulli
