/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.MonotoneCone.GradientBoundSeparation
import EllipticBernoulli.Harmonic.BoundaryHarnackChain

/-!
# Harnack chains in a supergraph domain inside the cylinder

Let `e` be a unit vector, `L ≥ 2` and `φ` constant along `e` with `|φ| ≤ L - 1`. In the domain
`D = {x ∈ cylinder e (9/10) (L - 1/2) : ⟪x, e⟫ > φ x}` every nonnegative harmonic function is
comparable, at a point `x` with a ball `B_r(x)` in the supergraph, to its value at the reference
point `x₁ = (L - 5/8) e`, with a constant depending only on `d`, `L` and `r`. The chain goes up
vertically (the supergraph is invariant under `+ s e`, `s ≥ 0`) and then horizontally at the height
of `x₁`. This replaces the use of NTA domains between cylinders in De Silva–Jerison (2011),
Corollary 2.8, away from the free boundary.

## Main results

* `HarmonicOnNhd.le_pow_mul_of_dist`: Harnack's inequality along the segment `[p, q]`.
* `exists_harnack_cylinder`: the comparison with the reference point.

## References

* D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
  (2011), no. 4, 538–555; arXiv:1009.4694.
-/

open Set Metric InnerProductSpace

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- **Harnack's inequality along a segment between two points.** If `f ≥ 0` is harmonic in `V`,
the closed balls of radius `5 ρ` centred on `[p, q]` lie in `V` and `|p - q| ≤ n ρ`, then
`f p ≤ (6ᵈ)ⁿ f q` and `f q ≤ (6ᵈ)ⁿ f p`. -/
theorem HarmonicOnNhd.le_pow_mul_of_dist {V : Set (E d)} {f : E d → ℝ}
    (hf : HarmonicOnNhd f V) (hf0 : ∀ z ∈ V, 0 ≤ f z) {p q : E d} {ρ : ℝ} (hρ : 0 < ρ)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, closedBall (p + t • (q - p)) (5 * ρ) ⊆ V) {n : ℕ}
    (hn : dist p q ≤ n * ρ) :
    f p ≤ (6 ^ d) ^ n * f q ∧ f q ≤ (6 ^ d) ^ n * f p := by
  have hH : (1 : ℝ) ≤ (6 ^ d) ^ n := one_le_pow₀ (one_le_pow₀ (by norm_num))
  rcases eq_or_ne p q with rfl | hpq
  · have hp : 0 ≤ f p := hf0 p (hV 0 ⟨le_rfl, zero_le_one⟩ (by simp [le_of_lt hρ]))
    exact ⟨by nlinarith, by nlinarith⟩
  set ℓ : ℝ := ‖q - p‖ with hℓ
  have hℓ0 : 0 < ℓ := norm_pos_iff.2 (sub_ne_zero.2 hpq.symm)
  set e : E d := ℓ⁻¹ • (q - p) with he
  have he1 : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hℓ0.ne']
  have hpt : ∀ s : ℝ, p + s • e = p + (s / ℓ) • (q - p) := by
    intro s; rw [he, smul_smul, div_eq_mul_inv]
  have hseg : ∀ s ∈ Icc 0 ℓ, closedBall (p + s • e) (5 * ρ) ⊆ V := by
    intro s hs; rw [hpt]
    exact hV _ ⟨div_nonneg hs.1 hℓ0.le, (div_le_one hℓ0).2 hs.2⟩
  have hn' : ℓ ≤ n * ρ := by rwa [hℓ, ← dist_eq_norm']
  have hq : p + ℓ • e = q := by rw [hpt, div_self hℓ0.ne', one_smul, add_sub_cancel]
  have h1 := HarmonicOnNhd.le_pow_mul_of_segment hf hf0 he1 hρ hseg hn'
    (s₁ := 0) (s₂ := ℓ) ⟨le_rfl, hℓ0.le⟩ ⟨hℓ0.le, le_rfl⟩
  have h2 := HarmonicOnNhd.le_pow_mul_of_segment hf hf0 he1 hρ hseg hn'
    (s₁ := ℓ) (s₂ := 0) ⟨hℓ0.le, le_rfl⟩ ⟨le_rfl, hℓ0.le⟩
  rw [zero_smul, add_zero, hq] at h1 h2
  exact ⟨h1, h2⟩

/-- A function constant along the unit vector `e` with `|φ| ≤ L - 1` on `cylinder e 1 L` satisfies
the bound at every point with `|x'| < 1`. -/
theorem abs_le_of_cylinder {e : E d} (he : ‖e‖ = 1) {L : ℝ} (hL : 1 ≤ L) {φ : E d → ℝ}
    (hφe : ∀ x (s : ℝ), φ (x + s • e) = φ x) (hφL : ∀ x ∈ cylinder e 1 L, |φ x| ≤ L - 1)
    {x : E d} (hx : ‖x - inner ℝ x e • e‖ < 1) : |φ x| ≤ L - 1 := by
  have h := hφL (x + (-inner ℝ x e) • e)
    ⟨by rw [sub_inner_smul_add_smul he]; exact hx, by rw [inner_add_smul_self he]; simp; linarith⟩
  rwa [hφe] at h

/-- **Harnack chains to the reference point.** Let `L ≥ 2` and `0 < r ≤ 1/10`. There is
`C ≥ 1` such that: if `e` is a unit vector, `φ` is constant along `e` with `|φ| ≤ L - 1` on
`cylinder e 1 L`, and `f ≥ 0` is harmonic in `D = {x ∈ cylinder e (9/10) (L - 1/2) : φ x < ⟪x, e⟫}`,
then `f x ≤ C f(x₁)` and `f(x₁) ≤ C f x`, `x₁ = (L - 5/8) e`, at every `x` with `|x'| ≤ 8/10`,
`⟪x, e⟫ ≤ L - 5/8` and `B_r(x)` in the supergraph `{φ < ⟪·, e⟫}`. -/
theorem exists_harnack_cylinder {L r : ℝ} (hL : 2 ≤ L) (hr : 0 < r) (hr1 : r ≤ 1 / 10) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {e : E d} {φ f : E d → ℝ}, ‖e‖ = 1 →
      (∀ x (s : ℝ), φ (x + s • e) = φ x) → (∀ x ∈ cylinder e 1 L, |φ x| ≤ L - 1) →
      HarmonicOnNhd f {x ∈ cylinder e (9 / 10) (L - 1 / 2) | φ x < inner ℝ x e} →
      (∀ x ∈ {x ∈ cylinder e (9 / 10) (L - 1 / 2) | φ x < inner ℝ x e}, 0 ≤ f x) →
      ∀ x : E d, ‖x - inner ℝ x e • e‖ ≤ 8 / 10 → inner ℝ x e ≤ L - 5 / 8 →
        (∀ y ∈ ball x r, φ y < inner ℝ y e) →
        f x ≤ C * f ((L - 5 / 8) • e) ∧ f ((L - 5 / 8) • e) ≤ C * f x := by
  set ρ₁ : ℝ := r / 6 with hρ₁
  have hρ₁0 : 0 < ρ₁ := by positivity
  set N₁ : ℕ := ⌈2 * L / ρ₁⌉₊
  set N₂ : ℕ := 60
  set C : ℝ := ((6 : ℝ) ^ d) ^ (N₁ + N₂) with hC
  have hC1 : 1 ≤ C := one_le_pow₀ (one_le_pow₀ (by norm_num))
  refine ⟨C, hC1, ?_⟩
  intro e φ f he hφe hφL hf hf0 x hx' hxh hball
  set D := {x ∈ cylinder e (9 / 10) (L - 1 / 2) | φ x < inner ℝ x e} with hD
  have hφ1 : ∀ y : E d, ‖y - inner ℝ y e • e‖ < 1 → |φ y| ≤ L - 1 :=
    fun y hy ↦ abs_le_of_cylinder he (by linarith) hφe hφL hy
  -- the top point of the vertical segment
  set h := inner ℝ x e with hh
  set xt : E d := x + (L - 5 / 8 - h) • e with hxt
  set x₁ : E d := (L - 5 / 8) • e with hx₁
  have hxt' : xt - inner ℝ xt e • e = x - inner ℝ x e • e := sub_inner_smul_add_smul he _ _
  have hxth : inner ℝ xt e = L - 5 / 8 := by rw [hxt, inner_add_smul_self he]; ring
  -- vertical part: `x` to `xt`
  have hvert : ∀ t ∈ Icc (0 : ℝ) 1, closedBall (x + t • (xt - x)) (5 * ρ₁) ⊆ D := by
    intro t ht z hz
    have hxz : xt - x = (L - 5 / 8 - h) • e := by rw [hxt]; abel
    set s : ℝ := t * (L - 5 / 8 - h) with hs
    have hs0 : 0 ≤ s := mul_nonneg ht.1 (by linarith)
    have hsle : s ≤ L - 5 / 8 - h := by
      have := mul_le_mul_of_nonneg_right ht.2 (show 0 ≤ L - 5 / 8 - h by linarith)
      linarith
    have hpt : x + t • (xt - x) = x + s • e := by rw [hxz, smul_smul]
    rw [hpt, mem_closedBall] at hz
    have hzr : dist z (x + s • e) < r := by linarith
    -- `z - s e ∈ B_r(x)`, so `z` lies in the supergraph
    have hzs : z + (-s) • e ∈ ball x r := by
      rw [mem_ball, dist_eq_norm]
      have : z + (-s) • e - x = z - (x + s • e) := by rw [neg_smul]; abel
      rw [this, ← dist_eq_norm]; exact hzr
    have hsup := hball _ hzs
    rw [hφe, inner_add_smul_self he] at hsup
    have hl := norm_sub_inner_smul_le_add he (x + s • e) z
    rw [sub_inner_smul_add_smul he] at hl
    have hi := abs_inner_sub_le he z (x + s • e)
    rw [inner_add_smul_self he] at hi
    have hi' := (abs_le.1 hi).2
    refine ⟨⟨by linarith, ?_⟩, by linarith⟩
    rw [abs_lt]; constructor
    · have := (abs_le.1 (hφ1 z (by linarith))).1; linarith
    · linarith
  have hdist₁ : dist x xt ≤ N₁ * ρ₁ := by
    have h1 : 2 * L / ρ₁ ≤ N₁ := Nat.le_ceil _
    rw [div_le_iff₀ hρ₁0] at h1
    have hx0 : -(L - 1) < h := by
      have h2 := (abs_le.1 (hφ1 x (by linarith))).1
      have := hball x (mem_ball_self hr); linarith
    rw [dist_comm, hxt, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  obtain ⟨hv1, hv2⟩ := HarmonicOnNhd.le_pow_mul_of_dist hf hf0 hρ₁0 hvert hdist₁
  -- horizontal part: `xt` to `x₁`
  have hhor : ∀ t ∈ Icc (0 : ℝ) 1,
      closedBall (xt + t • (x₁ - xt)) (5 * (1 / 60)) ⊆ D := by
    intro t ht z hz
    rw [mem_closedBall] at hz
    set p := xt + t • (x₁ - xt)
    have hp : p = (1 - t) • xt + t • x₁ := by simp only [p]; module
    have hx₁' : x₁ - inner ℝ x₁ e • e = 0 := by
      rw [hx₁, inner_smul_left, real_inner_self_eq_norm_sq, he]; simp
    have hx₁h : inner ℝ x₁ e = L - 5 / 8 := by
      rw [hx₁, inner_smul_left, real_inner_self_eq_norm_sq, he]; simp
    have hph : inner ℝ p e = L - 5 / 8 := by
      rw [hp, inner_add_left, inner_smul_left, inner_smul_left, hxth, hx₁h]; simp; ring
    have hpl : p - inner ℝ p e • e = (1 - t) • (x - inner ℝ x e • e) := by
      have : p - inner ℝ p e • e =
          (1 - t) • (xt - inner ℝ xt e • e) + t • (x₁ - inner ℝ x₁ e • e) := by
        rw [hp, inner_add_left, inner_smul_left, inner_smul_left]
        simp only [RCLike.conj_to_real]
        module
      rw [this, hx₁', smul_zero, add_zero, hxt']
    have hpl' : ‖p - inner ℝ p e • e‖ ≤ 8 / 10 := by
      rw [hpl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
      nlinarith [ht.1, ht.2, norm_nonneg (x - inner ℝ x e • e)]
    have hl := norm_sub_inner_smul_le_add he p z
    have hi := (abs_le.1 (abs_inner_sub_le he z p))
    rw [hph] at hi
    refine ⟨⟨by linarith, ?_⟩, ?_⟩
    · rw [abs_lt]; constructor <;> linarith [hi.1, hi.2]
    · have := (abs_le.1 (hφ1 z (by linarith))).2; linarith [hi.1]
  have hdist₂ : dist xt x₁ ≤ N₂ * (1 / 60) := by
    have : dist xt x₁ = ‖x - inner ℝ x e • e‖ := by
      rw [dist_eq_norm, ← hxt']
      congr 1; rw [hxth, hx₁]
    rw [this]; norm_num; linarith
  obtain ⟨hh1, hh2⟩ := HarmonicOnNhd.le_pow_mul_of_dist hf hf0 (by norm_num) hhor hdist₂
  have hx₁0 : 0 ≤ f x₁ := hf0 x₁ (hhor 1 ⟨zero_le_one, le_rfl⟩
    (by rw [one_smul, add_sub_cancel]; exact mem_closedBall_self (by norm_num)))
  have hxt0 : 0 ≤ f xt := hf0 xt (hhor 0 ⟨le_rfl, zero_le_one⟩ (by simp))
  have hx0 : 0 ≤ f x := hf0 x (hvert 0 ⟨le_rfl, zero_le_one⟩
    (by rw [zero_smul, add_zero]; exact mem_closedBall_self (by positivity)))
  have hCe : C = ((6 : ℝ) ^ d) ^ N₁ * ((6 : ℝ) ^ d) ^ N₂ := by rw [hC, pow_add]
  have hA : (1 : ℝ) ≤ ((6 : ℝ) ^ d) ^ N₁ := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hB : (1 : ℝ) ≤ ((6 : ℝ) ^ d) ^ N₂ := one_le_pow₀ (one_le_pow₀ (by norm_num))
  rw [hCe]
  constructor
  · calc f x ≤ ((6 : ℝ) ^ d) ^ N₁ * f xt := hv1
      _ ≤ ((6 : ℝ) ^ d) ^ N₁ * (((6 : ℝ) ^ d) ^ N₂ * f x₁) := by gcongr
      _ = _ := by ring
  · calc f x₁ ≤ ((6 : ℝ) ^ d) ^ N₂ * f xt := hh2
      _ ≤ ((6 : ℝ) ^ d) ^ N₂ * (((6 : ℝ) ^ d) ^ N₁ * f x) := by gcongr
      _ = _ := by ring

end EllipticBernoulli
