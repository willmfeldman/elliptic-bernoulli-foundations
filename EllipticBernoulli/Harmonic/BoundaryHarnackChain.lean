/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Harmonic.BoundaryHarnackBasic
public import EllipticBernoulli.Harmonic.Harnack

/-!
# Harnack chains

Harnack inequalities along chains of balls, for nonnegative harmonic and superharmonic functions,
and their form in an NTA patch (`IsNTAPatch`).

* `IsViscSuperharmonicOn.le_pow_mul_of_le_on_ball`: for a nonnegative superharmonic `f`, a lower
  bound `f ≥ a` on `ball c ρ` propagates to `f ≥ 6⁻ᵈ a` on `ball c' ρ` when `dist c c' < 4 ρ`
  (super-mean-value property; only infima over balls propagate for superharmonic functions).
* `IsViscSuperharmonicOn.le_pow_mul_of_chain`, `HarmonicOnNhd.le_pow_mul_of_chain`: the same
  along a chain of `n` steps, with the factor `(6 ^ d) ^ n`; for harmonic functions pointwise and
  in both directions.
* `IsNTAPatch.exists_chain`: a Harnack chain of the patch, re-indexed by `ℕ`, together with the
  bound on its excursion: all its balls lie in `D ∩ ball x₁ ((N (48 M) + 2) ε)`.
* `IsNTAPatch.superharmonic_chain`, `IsNTAPatch.harmonic_chain`: the Harnack inequality between
  two points at distance `> ε` from `Dᶜ` and `< 48 M ε` apart.

## References

* D. Jerison, C. Kenig, *Boundary behavior of harmonic functions in non-tangentially accessible
  domains*, Adv. Math. 46 (1982).
* D. De Silva, O. Savin, *A short proof of Boundary Harnack Inequality*, J. Differential Equations
  269 (2020), arXiv:1909.00062.
-/

open InnerProductSpace MeasureTheory Metric Module Set Filter Topology
open scoped ContDiff Laplacian

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-! ### One step -/

/-- **Propagation of lower bounds for superharmonic functions.** If `f ≥ 0` is continuous and
viscosity superharmonic on `V`, `f ≥ a` on `ball c ρ`, `dist c c' < 4 ρ` and
`closedBall c' (7 ρ) ⊆ V`, then `a ≤ 6 ^ d * f` on `ball c' ρ`. -/
theorem IsViscSuperharmonicOn.le_pow_mul_of_le_on_ball (hd : 1 ≤ d) {V : Set (E d)}
    {f : E d → ℝ} (hf : IsViscSuperharmonicOn f V) (hfc : ContinuousOn f V)
    (hf0 : ∀ z ∈ V, 0 ≤ f z) {c c' : E d} {ρ a : ℝ} (hρ : 0 < ρ) (hcc : dist c c' < 4 * ρ)
    (hV : closedBall c' (7 * ρ) ⊆ V) (ha : ∀ z ∈ ball c ρ, a ≤ f z) :
    ∀ x ∈ ball c' ρ, a ≤ 6 ^ d * f x := by
  intro x hx
  rw [mem_ball] at hx
  have h6 : (0 : ℝ) < 6 * ρ := by positivity
  have hB : closedBall x (6 * ρ) ⊆ V :=
    (closedBall_subset_closedBall' (by linarith)).trans hV
  have hsub : ball c ρ ⊆ ball x (6 * ρ) :=
    ball_subset_ball' (by linarith [dist_triangle c c' x, dist_comm x c'])
  have h1 := hf.setIntegral_ball_le (μ := volume) hd hfc h6 hB
  have hint6 : IntegrableOn f (ball x (6 * ρ)) volume :=
    ((hfc.mono hB).integrableOn_compact (isCompact_closedBall x _)).mono_set
      ball_subset_closedBall
  have h2 : ∫ z in ball c ρ, f z ≤ ∫ z in ball x (6 * ρ), f z :=
    setIntegral_mono_set hint6
      ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun z hz ↦
        hf0 z (hB (ball_subset_closedBall hz)))) hsub.eventuallySubset
  have h3 : volume.real (ball c ρ) * a ≤ ∫ z in ball c ρ, f z := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      (hint6.mono_set hsub) measurableSet_ball ha
  rw [volume_real_ball hd _ h6.le] at h1
  rw [volume_real_ball hd _ hρ.le] at h3
  have hK : 0 < volume.real (ball (0 : E d) 1) := volume_real_ball_pos hd _ one_pos
  have hρd : 0 < ρ ^ d := pow_pos hρ d
  rw [mul_pow] at h1
  have : ρ ^ d * volume.real (ball (0 : E d) 1) * a ≤
      ρ ^ d * volume.real (ball (0 : E d) 1) * (6 ^ d * f x) := by nlinarith
  exact le_of_mul_le_mul_left this (by positivity)

/-! ### Chains indexed by `ℕ` -/

/-- **Superharmonic Harnack chain.** Lower bounds on balls propagate along a chain of `n` steps
with the factor `(6 ^ d) ^ n`. -/
theorem IsViscSuperharmonicOn.le_pow_mul_of_chain (hd : 1 ≤ d) {V : Set (E d)} {f : E d → ℝ}
    (hf : IsViscSuperharmonicOn f V) (hfc : ContinuousOn f V) (hf0 : ∀ z ∈ V, 0 ≤ f z)
    {y : ℕ → E d} {ρ a : ℝ} (hρ : 0 < ρ) {n : ℕ}
    (hstep : ∀ i < n, dist (y i) (y (i + 1)) < 4 * ρ)
    (hV : ∀ i ≤ n, closedBall (y i) (7 * ρ) ⊆ V) (ha : ∀ z ∈ ball (y 0) ρ, a ≤ f z) :
    ∀ z ∈ ball (y n) ρ, a ≤ (6 ^ d) ^ n * f z := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    have ih' := ih (fun i hi ↦ hstep i (by omega)) (fun i hi ↦ hV i (by omega))
    have hK : (0 : ℝ) < (6 ^ d) ^ n := by positivity
    have ha' : ∀ z ∈ ball (y n) ρ, a / (6 ^ d) ^ n ≤ f z := fun z hz ↦ by
      rw [div_le_iff₀ hK, mul_comm]; exact ih' z hz
    intro z hz
    have := hf.le_pow_mul_of_le_on_ball hd hfc hf0 hρ (hstep n (by omega)) (hV _ le_rfl) ha' z hz
    rw [div_le_iff₀ hK] at this
    calc a ≤ 6 ^ d * f z * (6 ^ d) ^ n := this
      _ = (6 ^ d) ^ (n + 1) * f z := by ring

/-- **Harmonic Harnack chain.** For a nonnegative harmonic function, the values at the two ends of
a chain of `n` steps are comparable with the factor `(6 ^ d) ^ n`. -/
theorem HarmonicOnNhd.le_pow_mul_of_chain {V : Set (E d)} {f : E d → ℝ}
    (hf : HarmonicOnNhd f V) (hf0 : ∀ z ∈ V, 0 ≤ f z) {y : ℕ → E d} {ρ : ℝ} (hρ : 0 < ρ)
    {n : ℕ} (hstep : ∀ i < n, dist (y i) (y (i + 1)) < 4 * ρ)
    (hV : ∀ i ≤ n, closedBall (y i) (5 * ρ) ⊆ V) :
    f (y 0) ≤ (6 ^ d) ^ n * f (y n) ∧ f (y n) ≤ (6 ^ d) ^ n * f (y 0) := by
  -- one step, in both directions
  have hone : ∀ p q : E d, dist p q < 4 * ρ → closedBall q (5 * ρ) ⊆ V →
      f p ≤ 6 ^ d * f q := by
    intro p q hpq hq
    have h := HarmonicOnNhd.le_div_pow_mul_of_nonneg (hf.mono hq)
      (fun z hz ↦ hf0 z (hq (ball_subset_closedBall hz))) hρ (by linarith)
    rw [mul_div_cancel_right₀ 5 hρ.ne', finrank_euclideanSpace_fin] at h
    have hq0 : 0 ≤ f q := hf0 q (hq (mem_closedBall_self (by positivity)))
    calc f p ≤ 5 ^ d * f q := h
      _ ≤ 6 ^ d * f q := by gcongr; norm_num
  have hnn : ∀ i ≤ n, 0 ≤ f (y i) := fun i hi ↦
    hf0 _ (hV i hi (mem_closedBall_self (by positivity)))
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi ↦ hstep i (by omega)) (fun i hi ↦ hV i (by omega))
      (fun i hi ↦ hnn i (by omega))
    have hs := hstep n (by omega)
    have a1 := hone _ _ hs (hV (n + 1) le_rfl)
    have a2 := hone _ _ (by rwa [dist_comm]) (hV n (by omega))
    have hK : (0 : ℝ) ≤ (6 ^ d) ^ n := by positivity
    constructor
    · calc f (y 0) ≤ (6 ^ d) ^ n * f (y n) := h1
        _ ≤ (6 ^ d) ^ n * (6 ^ d * f (y (n + 1))) := by gcongr
        _ = (6 ^ d) ^ (n + 1) * f (y (n + 1)) := by ring
    · calc f (y (n + 1)) ≤ 6 ^ d * f (y n) := a2
        _ ≤ 6 ^ d * ((6 ^ d) ^ n * f (y 0)) := by gcongr
        _ = (6 ^ d) ^ (n + 1) * f (y 0) := by ring

/-! ### Chains in an NTA patch -/

namespace IsNTAPatch

variable {D : Set (E d)} {P : E d} {R M : ℝ} {N : ℝ → ℕ}

/-- **Harnack chains of a patch, indexed by `ℕ`.** Two points of `D ∩ ball P R` at distance
`> ε` from `Dᶜ` and `< 48 M ε` apart are joined by `N (48 M)` steps of length `< 4 ρ`,
`ρ = ε / (8 M)`, whose balls `closedBall (y i) (7 ρ)` lie in `D ∩ ball x₁ ((N (48 M) + 2) ε)`. -/
theorem exists_chain (h : IsNTAPatch D P R M N) (hM : 1 ≤ M) {ε : ℝ} (hε : 0 < ε)
    {x₁ x₂ : E d} (hx₁ : x₁ ∈ D ∩ ball P R) (hx₂ : x₂ ∈ D ∩ ball P R)
    (h₁ : ε < infDist x₁ Dᶜ) (h₂ : ε < infDist x₂ Dᶜ) (h12 : dist x₁ x₂ < 48 * M * ε) :
    ∃ y : ℕ → E d, y 0 = x₁ ∧ y (N (48 * M)) = x₂ ∧
      (∀ i < N (48 * M), dist (y i) (y (i + 1)) < 4 * (ε / (8 * M))) ∧
      ∀ i ≤ N (48 * M), closedBall (y i) (7 * (ε / (8 * M))) ⊆
        D ∩ ball x₁ ((N (48 * M) + 2) * ε) := by
  set n := N (48 * M)
  have hM0 : 0 < M := by linarith
  obtain ⟨z, hz0, hzl, hzD, hzs⟩ :=
    h.chain ε hε (48 * M) (by nlinarith) x₁ hx₁ x₂ hx₂ h₁ h₂ (by rw [mul_assoc] at h12 ⊢; exact h12)
  set y : ℕ → E d := fun i ↦ z ⟨min i n, by omega⟩ with hy
  have hyi : ∀ i (hi : i ≤ n), y i = z ⟨i, by omega⟩ := fun i hi ↦ by
    simp only [hy, Nat.min_eq_left hi]
  have hstep : ∀ i < n, dist (y i) (y (i + 1)) < ε / (2 * M) := fun i hi ↦ by
    rw [hyi i hi.le, hyi (i + 1) hi]
    exact hzs ⟨i, hi⟩
  have h4 : ε / (2 * M) = 4 * (ε / (8 * M)) := by field_simp; ring
  -- excursion
  have hdist : ∀ i ≤ n, dist (y i) x₁ ≤ i * (ε / (2 * M)) := by
    intro i hi
    induction i with
    | zero => simp [hyi 0 (Nat.zero_le _), ← hz0]
    | succ i ih =>
      have := hstep i (by omega)
      have := ih (by omega)
      calc dist (y (i + 1)) x₁ ≤ dist (y (i + 1)) (y i) + dist (y i) x₁ := dist_triangle _ _ _
        _ ≤ ε / (2 * M) + i * (ε / (2 * M)) := by rw [dist_comm]; linarith
        _ = ((i + 1 : ℕ) : ℝ) * (ε / (2 * M)) := by push_cast; ring
  have hεM : ε / M ≤ ε := div_le_self hε.le hM
  have hε2M : ε / (2 * M) ≤ ε := div_le_self hε.le (by linarith)
  refine ⟨y, by rw [hyi 0 (Nat.zero_le _)]; exact hz0, ?_, fun i hi ↦ h4 ▸ hstep i hi, ?_⟩
  · rw [hyi n le_rfl]; exact hzl
  · intro i hi p hp
    rw [mem_closedBall] at hp
    have h7 : 7 * (ε / (8 * M)) < ε / M := by
      rw [show 7 * (ε / (8 * M)) = (7 / 8) * (ε / M) by field_simp]
      have : 0 < ε / M := div_pos hε hM0
      linarith
    refine ⟨?_, ?_⟩
    · have := hzD ⟨i, by omega⟩
      rw [← hyi i hi] at this
      exact this (mem_ball.2 (hp.trans_lt h7))
    · rw [mem_ball]
      have hdi := hdist i hi
      have hin : (i : ℝ) * (ε / (2 * M)) ≤ n * ε := by
        have : (i : ℝ) ≤ n := by exact_mod_cast hi
        nlinarith [div_pos hε (show (0 : ℝ) < 2 * M by linarith)]
      calc dist p x₁ ≤ dist p (y i) + dist (y i) x₁ := dist_triangle _ _ _
        _ < ε / M + n * ε := by linarith
        _ ≤ (n + 2) * ε := by nlinarith

/-- **Superharmonic Harnack inequality in a patch.** -/
theorem superharmonic_chain (hd : 1 ≤ d) (h : IsNTAPatch D P R M N) (hM : 1 ≤ M) {ε : ℝ}
    (hε : 0 < ε) {x₁ x₂ : E d} (hx₁ : x₁ ∈ D ∩ ball P R) (hx₂ : x₂ ∈ D ∩ ball P R)
    (h₁ : ε < infDist x₁ Dᶜ) (h₂ : ε < infDist x₂ Dᶜ) (h12 : dist x₁ x₂ < 48 * M * ε)
    {V : Set (E d)} (hV : D ∩ ball x₁ ((N (48 * M) + 2) * ε) ⊆ V) {f : E d → ℝ}
    (hf : IsViscSuperharmonicOn f V) (hfc : ContinuousOn f V) (hf0 : ∀ z ∈ V, 0 ≤ f z) {a : ℝ}
    (ha : ∀ z ∈ ball x₁ (ε / (8 * M)), a ≤ f z) :
    ∀ z ∈ ball x₂ (ε / (8 * M)), a ≤ (6 ^ d) ^ N (48 * M) * f z := by
  obtain ⟨y, hy0, hyn, hstep, hball⟩ := h.exists_chain hM hε hx₁ hx₂ h₁ h₂ h12
  have := hf.le_pow_mul_of_chain hd hfc hf0 (y := y) (div_pos hε (by linarith)) hstep
    (fun i hi ↦ (hball i hi).trans hV) (by rwa [hy0])
  rwa [hyn] at this

/-- **Harmonic Harnack inequality in a patch.** -/
theorem harmonic_chain (h : IsNTAPatch D P R M N) (hM : 1 ≤ M) {ε : ℝ}
    (hε : 0 < ε) {x₁ x₂ : E d} (hx₁ : x₁ ∈ D ∩ ball P R) (hx₂ : x₂ ∈ D ∩ ball P R)
    (h₁ : ε < infDist x₁ Dᶜ) (h₂ : ε < infDist x₂ Dᶜ) (h12 : dist x₁ x₂ < 48 * M * ε)
    {V : Set (E d)} (hV : D ∩ ball x₁ ((N (48 * M) + 2) * ε) ⊆ V) {f : E d → ℝ}
    (hf : HarmonicOnNhd f V) (hf0 : ∀ z ∈ V, 0 ≤ f z) :
    f x₁ ≤ (6 ^ d) ^ N (48 * M) * f x₂ ∧ f x₂ ≤ (6 ^ d) ^ N (48 * M) * f x₁ := by
  obtain ⟨y, hy0, hyn, hstep, hball⟩ := h.exists_chain hM hε hx₁ hx₂ h₁ h₂ h12
  have hρ : 0 < ε / (8 * M) := div_pos hε (by linarith)
  have := HarmonicOnNhd.le_pow_mul_of_chain hf hf0 (y := y) hρ hstep fun i hi ↦
    (closedBall_subset_closedBall (by linarith)).trans ((hball i hi).trans hV)
  rwa [hy0, hyn] at this

end IsNTAPatch

end EllipticBernoulli
