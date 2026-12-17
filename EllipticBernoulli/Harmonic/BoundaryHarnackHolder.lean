/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Harmonic.BoundaryHarnack

/-!
# Hölder continuity of the ratio of two harmonic functions vanishing on the boundary

Let `IsNTAPatch D P R M N` with `P ∈ frontier D`, `u > 0` in `D ∩ ball P R` and `v` (of any sign)
continuous on `ball P R`, harmonic in `D ∩ ball P R`, both zero off `D`. If
`a ≤ v / u ≤ b` in `D ∩ ball P R`, then the oscillation of `v / u` on
`D ∩ ball P (R / Λ ^ j)` is at most `γ ^ j (b - a)`, with `Λ = 6 (N (48 M) + 6)` and `γ < 1`
depending only on `d`, `M` and `N (48 M)` (`boundaryHarnack_holder`).

The proof is the classical iteration: the boundary Harnack principle (`boundaryHarnack`) applied
to `v - a u ≥ 0` and `b u - v ≥ 0` gives `osc ≤ (C - 1) / (C + 1) · (b - a)` on the smaller ball.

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

/-- **Hölder continuity of the ratio** in an NTA patch. See the module docstring. -/
theorem boundaryHarnack_holder (hd : 1 ≤ d) {M : ℝ} (hM : 1 ≤ M) (N : ℝ → ℕ) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧ ∀ {D : Set (E d)} {P : E d} {R : ℝ} {u v : E d → ℝ},
      IsNTAPatch D P R M N → P ∈ frontier D →
      ContinuousOn u (ball P R) → HarmonicOnNhd u (D ∩ ball P R) → (∀ x ∈ D ∩ ball P R, 0 < u x) →
      (∀ x ∈ ball P R \ D, u x = 0) →
      ContinuousOn v (ball P R) → HarmonicOnNhd v (D ∩ ball P R) →
      (∀ x ∈ ball P R \ D, v x = 0) → ∀ a b : ℝ,
      (∀ x ∈ D ∩ ball P R, a ≤ v x / u x ∧ v x / u x ≤ b) →
      ∀ j : ℕ, ∀ x ∈ D ∩ ball P (R / (6 * (N (48 * M) + 6)) ^ j),
        ∀ x' ∈ D ∩ ball P (R / (6 * (N (48 * M) + 6)) ^ j),
          v x / u x - v x' / u x' ≤ γ ^ j * (b - a) := by
  obtain ⟨C₀, -, hC⟩ := boundaryHarnack hd hM N
  set C : ℝ := max C₀ 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  set Λ : ℝ := 6 * (N (48 * M) + 6) with hΛ
  have hn : (0 : ℝ) ≤ N (48 * M) := Nat.cast_nonneg _
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; linarith
  set γ : ℝ := (C - 1) / (C + 1) with hγ
  have hγ0 : 0 ≤ γ := div_nonneg (by linarith) (by linarith)
  refine ⟨γ, hγ0, by rw [hγ, div_lt_one (by linarith)]; linarith, ?_⟩
  intro D P R u v h hPF huc hu hupos huD hvc hv hvD a b hab
  set q : E d → ℝ := fun x ↦ v x / u x with hq
  -- one step of oscillation decay
  have hstep : ∀ ρ : ℝ, ρ ≤ R → ∀ a b : ℝ, (∀ x ∈ D ∩ ball P ρ, a ≤ q x ∧ q x ≤ b) →
      ∀ x ∈ D ∩ ball P (ρ / Λ), ∀ x' ∈ D ∩ ball P (ρ / Λ),
        (q x - q x') * (C + 1) ≤ (C - 1) * (b - a) := by
    intro ρ hρR a b hab x hx x' hx'
    have hρ0 : 0 < ρ := by
      have := pos_of_mem_ball hx.2
      exact (div_pos_iff_of_pos_right (by linarith)).1 this
    have hsub : ball P ρ ⊆ ball P R := ball_subset_ball hρR
    have hρ : IsNTAPatch D P ρ M N := h.mono (by simpa using hρR)
    have hΛρ : ball P (ρ / Λ) ⊆ ball P ρ := ball_subset_ball (div_le_self hρ0.le hΛ1)
    have hDo := h.isOpen
    have hVsub : D ∩ ball P ρ ⊆ D ∩ ball P R := inter_subset_inter_right _ hsub
    have hu' : HarmonicOnNhd u (D ∩ ball P ρ) := fun z hz ↦ hu z (hVsub hz)
    have hv' : HarmonicOnNhd v (D ∩ ball P ρ) := fun z hz ↦ hv z (hVsub hz)
    have hqu : ∀ z ∈ D ∩ ball P ρ, v z = q z * u z := fun z hz ↦ by
      simp only [hq]; field_simp [(hupos z (hVsub hz)).ne']
    -- the two nonnegative harmonic functions
    have hf₁ := hC (D := D) (P := P) (R := ρ) (u := u) (v := fun z ↦ v z - a * u z) hρ hPF
      (huc.mono hsub) hu' (fun z hz ↦ by
        by_cases hzD : z ∈ D
        · exact (hupos z ⟨hzD, hsub hz⟩).le
        · rw [huD z ⟨hsub hz, hzD⟩]) (fun z hz ↦ huD z ⟨hsub hz.1, hz.2⟩)
      ((hvc.mono hsub).sub (continuousOn_const.mul (huc.mono hsub)))
      (fun z hz ↦ (hv' z hz).sub ((hu' z hz).const_smul (c := a))) (fun z hz ↦ by
        by_cases hzD : z ∈ D
        · rw [hqu z ⟨hzD, hz⟩]
          have := (hab z ⟨hzD, hz⟩).1
          have := (hupos z ⟨hzD, hsub hz⟩).le
          nlinarith
        · rw [huD z ⟨hsub hz, hzD⟩, hvD z ⟨hsub hz, hzD⟩]; simp)
      (fun z hz ↦ by simp [huD z ⟨hsub hz.1, hz.2⟩, hvD z ⟨hsub hz.1, hz.2⟩])
    have hf₂ := hC (D := D) (P := P) (R := ρ) (u := u) (v := fun z ↦ b * u z - v z) hρ hPF
      (huc.mono hsub) hu' (fun z hz ↦ by
        by_cases hzD : z ∈ D
        · exact (hupos z ⟨hzD, hsub hz⟩).le
        · rw [huD z ⟨hsub hz, hzD⟩]) (fun z hz ↦ huD z ⟨hsub hz.1, hz.2⟩)
      ((continuousOn_const.mul (huc.mono hsub)).sub (hvc.mono hsub))
      (fun z hz ↦ ((hu' z hz).const_smul (c := b)).sub (hv' z hz)) (fun z hz ↦ by
        by_cases hzD : z ∈ D
        · rw [hqu z ⟨hzD, hz⟩]
          have := (hab z ⟨hzD, hz⟩).2
          have := (hupos z ⟨hzD, hsub hz⟩).le
          nlinarith
        · rw [huD z ⟨hsub hz, hzD⟩, hvD z ⟨hsub hz, hzD⟩]; simp)
      (fun z hz ↦ by simp [huD z ⟨hsub hz.1, hz.2⟩, hvD z ⟨hsub hz.1, hz.2⟩])
    have e : ρ / (6 * (N (48 * M) + 6)) = ρ / Λ := rfl
    rw [e] at hf₁ hf₂
    have i1 := hf₁ x hx x' hx'
    have i2 := hf₂ x' hx' x hx
    have hxρ : x ∈ D ∩ ball P ρ := ⟨hx.1, hΛρ hx.2⟩
    have hx'ρ : x' ∈ D ∩ ball P ρ := ⟨hx'.1, hΛρ hx'.2⟩
    have ux := hupos x (hVsub hxρ)
    have ux' := hupos x' (hVsub hx'ρ)
    rw [hqu x hxρ, hqu x' hx'ρ] at i1 i2
    have hab1 := hab x hxρ
    have hab2 := hab x' hx'ρ
    -- cancel `u x * u x'`
    have j1 : q x - a ≤ C₀ * (q x' - a) := by
      have : (q x - a) * (u x * u x') ≤ C₀ * (q x' - a) * (u x * u x') := by nlinarith
      exact le_of_mul_le_mul_right this (mul_pos ux ux')
    have j2 : b - q x' ≤ C₀ * (b - q x) := by
      have : (b - q x') * (u x * u x') ≤ C₀ * (b - q x) * (u x * u x') := by nlinarith
      exact le_of_mul_le_mul_right this (mul_pos ux ux')
    have k1 : C₀ * (q x' - a) ≤ C * (q x' - a) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    have k2 : C₀ * (b - q x) ≤ C * (b - q x) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    nlinarith
  -- the iteration
  have hiter : ∀ j : ℕ, ∃ a' b' : ℝ, b' - a' ≤ γ ^ j * (b - a) ∧
      ∀ x ∈ D ∩ ball P (R / Λ ^ j), a' ≤ q x ∧ q x ≤ b' := by
    intro j
    induction j with
    | zero => exact ⟨a, b, by simp, by simpa using hab⟩
    | succ j ih =>
      obtain ⟨a', b', hab', hq'⟩ := ih
      set Ω := D ∩ ball P (R / Λ ^ (j + 1))
      have e : R / Λ ^ (j + 1) = R / Λ ^ j / Λ := by rw [pow_succ, div_div]
      rcases Ω.eq_empty_or_nonempty with hΩ | hΩ
      · exact ⟨a', a' + γ ^ (j + 1) * (b - a), by linarith,
          fun x hx ↦ absurd hx (by rw [hΩ]; exact notMem_empty x)⟩
      obtain ⟨x₀, hx₀⟩ := hΩ
      have hR : 0 < R := by
        have := pos_of_mem_ball hx₀.2
        exact (div_pos_iff_of_pos_right (by positivity)).1 this
      have hRj : R / Λ ^ j ≤ R := div_le_self hR.le (one_le_pow₀ hΛ1)
      have hpt : ∀ x ∈ Ω, ∀ x' ∈ Ω, q x - q x' ≤ γ ^ (j + 1) * (b - a) := by
        intro x hx x' hx'
        have hx2 : x ∈ D ∩ ball P (R / Λ ^ j / Λ) := by rw [← e]; exact hx
        have hx2' : x' ∈ D ∩ ball P (R / Λ ^ j / Λ) := by rw [← e]; exact hx'
        have := hstep _ hRj a' b' hq' x hx2 x' hx2'
        have hC0 : 0 < C + 1 := by linarith
        have : q x - q x' ≤ γ * (b' - a') := by
          rw [hγ, div_mul_eq_mul_div, le_div_iff₀ hC0]; linarith
        calc q x - q x' ≤ γ * (b' - a') := this
          _ ≤ γ * (γ ^ j * (b - a)) := mul_le_mul_of_nonneg_left hab' hγ0
          _ = γ ^ (j + 1) * (b - a) := by ring
      have hsubΩ : Ω ⊆ D ∩ ball P (R / Λ ^ j) := inter_subset_inter_right _
        (ball_subset_ball (by rw [e]; exact div_le_self (by positivity) hΛ1))
      have hne : (q '' Ω).Nonempty := ⟨q x₀, x₀, hx₀, rfl⟩
      have hbddA : BddAbove (q '' Ω) := ⟨b', by
        rintro _ ⟨x, hx, rfl⟩; exact (hq' x (hsubΩ hx)).2⟩
      have hbddB : BddBelow (q '' Ω) := ⟨a', by
        rintro _ ⟨x, hx, rfl⟩; exact (hq' x (hsubΩ hx)).1⟩
      refine ⟨sInf (q '' Ω), sSup (q '' Ω), ?_, fun x hx ↦
        ⟨csInf_le hbddB ⟨x, hx, rfl⟩, le_csSup hbddA ⟨x, hx, rfl⟩⟩⟩
      have : sSup (q '' Ω) - γ ^ (j + 1) * (b - a) ≤ sInf (q '' Ω) := by
        refine le_csInf hne ?_
        rintro _ ⟨x', hx', rfl⟩
        have : sSup (q '' Ω) ≤ q x' + γ ^ (j + 1) * (b - a) := by
          refine csSup_le hne ?_
          rintro _ ⟨x, hx, rfl⟩
          linarith [hpt x hx x' hx']
        linarith
      linarith
  intro j x hx x' hx'
  obtain ⟨a', b', hab', hq'⟩ := hiter j
  have := hq' x hx
  have := hq' x' hx'
  change q x - q x' ≤ _
  linarith

end EllipticBernoulli
