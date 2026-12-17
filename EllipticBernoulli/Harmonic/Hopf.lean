/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Basic.Setting
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import EllipticBernoulli.Harmonic.Basic
import EllipticBernoulli.Harmonic.Comparison
import EllipticBernoulli.Harmonic.Radial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# The Hopf lemma for harmonic functions

Let `B = B_ρ(y)` be a ball and `h` harmonic in `B`, continuous on `B̄`, with `h > 0` in `B`. Then
`h` grows at least linearly away from `∂B`:

* `HarmonicOnNhd.exists_mul_sub_dist_le`: there is `c > 0` with `c (ρ - |x - y|) ≤ h(x)` on `B̄`.

At a boundary point `p` of an interior tangent ball `B_ρ(p + ρ n)` (`|n| = 1`, `n` the inner
normal), only continuity at `p` and the value `h(p) = 0` are needed:

* `HarmonicOnNhd.hopf`: `c t ≤ h(p + t n)` for `0 ≤ t ≤ ρ/2`, if `h > 0` in the ball;
* `HarmonicOnNhd.hopf_neg`: `h(p + t n) ≤ -c t` for `0 ≤ t ≤ ρ/2`, if `h < 0` in the ball; in
  particular the inward difference quotients `h(p + t n)/t` are eventually `≤ -c` as `t ↓ 0`
  (`HarmonicOnNhd.eventually_div_le_neg`), so `limsup_{t↓0} h(p + t n)/t < 0`;
* `HasFDerivAt.hopf_pos`, `HasFDerivAt.hopf_neg`: if moreover `h` is differentiable at `p`
  (no `C¹` regularity up to the boundary elsewhere is needed), then `∂_n h(p) > 0`
  (resp. `< 0`).

The function `h` need only be harmonic in the tangent ball. In applications `h` is harmonic in a
larger open set `Ω` with `B ⊆ Ω` and `p ∈ ∂Ω`; one applies the lemmas to `h` restricted to `B`.

## Proof

Comparison on the annulus `B_ρ(y) \ B̄_{ρ/2}(y)` with the subharmonic barrier
`m₀ (|x - y|^{-d} - ρ^{-d}) / ((ρ/2)^{-d} - ρ^{-d})`, where `m₀ = min_{∂B_{ρ/2}(y)} h > 0`
(Gilbarg–Trudinger, Lemma 3.4). For the tangent-ball forms, the lemma is applied on the smaller
ball `B_{ρ/2}(p + (ρ/2) n)`, whose closure lies in `B_ρ(p + ρ n) ∪ {p}`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Lemma 3.4.
-/

open Set Filter Topology Metric InnerProductSpace
open scoped Laplacian ContDiff

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- `(ρ - s) / ρ^{n+1} ≤ s^{-n} - ρ^{-n}` for `0 < s ≤ ρ` and `n ≥ 1`. -/
private theorem div_pow_succ_le_rpow_neg_sub' {n : ℕ} (hn : 1 ≤ n) {s ρ : ℝ} (hs : 0 < s)
    (hsρ : s ≤ ρ) : (ρ - s) / ρ ^ (n + 1) ≤ s ^ (-(n : ℝ)) - ρ ^ (-(n : ℝ)) := by
  have hρ : 0 < ρ := hs.trans_le hsρ
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Real.rpow_neg hs.le, Real.rpow_neg hρ.le, Real.rpow_natCast, Real.rpow_natCast,
    inv_sub_inv (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : s ^ k ≤ ρ ^ k := pow_le_pow_left₀ hs.le hsρ _
  have h3 : ρ ^ k * (ρ - s) ≤ ρ ^ (k + 1) - s ^ (k + 1) := by
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right h2 hs.le]
  have hρs : 0 ≤ ρ - s := sub_nonneg.2 hsρ
  calc (ρ - s) * (s ^ (k + 1) * ρ ^ (k + 1))
      ≤ (ρ - s) * (ρ ^ (k + 1) * ρ ^ (k + 1)) := by
        gcongr
    _ = ρ ^ k * (ρ - s) * ρ ^ (k + 1 + 1) := by ring
    _ ≤ (ρ ^ (k + 1) - s ^ (k + 1)) * ρ ^ (k + 1 + 1) := by gcongr

/-- **Linear growth away from the boundary of a ball (Hopf).** If `h` is harmonic in `B_ρ(y)`,
continuous on `B̄_ρ(y)` and positive in `B_ρ(y)`, there is `c > 0` with
`c (ρ - |x - y|) ≤ h(x)` for all `x ∈ B̄_ρ(y)`. -/
theorem HarmonicOnNhd.exists_mul_sub_dist_le (hd : 1 ≤ d) {h : E d → ℝ} {y : E d} {ρ : ℝ}
    (hρ : 0 < ρ) (hh : HarmonicOnNhd h (ball y ρ)) (hc : ContinuousOn h (closedBall y ρ))
    (hpos : ∀ x ∈ ball y ρ, 0 < h x) :
    ∃ c > 0, ∀ x ∈ closedBall y ρ, c * (ρ - dist x y) ≤ h x := by
  have : Nontrivial (E d) := nontrivial_E_of_one_le hd
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  have hρ2ρ : ρ / 2 < ρ := half_lt_self hρ
  -- `h ≥ 0` on the closed ball
  have hnn : ∀ x ∈ closedBall y ρ, 0 ≤ h x := by
    have hcl : IsClosed (closedBall y ρ ∩ h ⁻¹' Ici 0) :=
      hc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici
    have hsub : ball y ρ ⊆ closedBall y ρ ∩ h ⁻¹' Ici 0 :=
      fun x hx ↦ ⟨ball_subset_closedBall hx, (hpos x hx).le⟩
    intro x hx
    rw [← closure_ball y hρ.ne'] at hx
    exact (closure_minimal hsub hcl hx).2
  -- minima on the inner sphere and on the inner closed ball
  obtain ⟨xm, hxm, hxmin⟩ := (isCompact_sphere y (ρ / 2)).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hρ2.le) (hc.mono (sphere_subset_closedBall.trans
      (closedBall_subset_closedBall hρ2ρ.le)))
  obtain ⟨xi, hxi, hximin⟩ := (isCompact_closedBall y (ρ / 2)).exists_isMinOn
    (nonempty_closedBall.2 hρ2.le) (hc.mono (closedBall_subset_closedBall hρ2ρ.le))
  have hin : closedBall y (ρ / 2) ⊆ ball y ρ := closedBall_subset_ball hρ2ρ
  set m₀ := h xm
  have hm₀ : 0 < m₀ := hpos xm (hin (sphere_subset_closedBall hxm))
  have hm₁ : 0 < h xi := hpos xi (hin hxi)
  set γ : ℝ := (d : ℝ)
  have hγ : 0 < γ := by simp only [γ]; exact_mod_cast hd
  set Dn := (ρ / 2) ^ (-γ) - ρ ^ (-γ)
  have hDn : 0 < Dn := annulusBarrier_denom_pos hρ2 hρ2ρ hγ
  set w : E d → ℝ := m₀ • annulusBarrier y (ρ / 2) ρ γ
  set A : Set (E d) := ball y ρ \ closedBall y (ρ / 2)
  have hAopen : IsOpen A := isOpen_ball.sdiff isClosed_closedBall
  have hAne : ∀ x ∈ closedBall y ρ \ ball y (ρ / 2), x ≠ y := fun x hx hxy ↦ by
    have := hx.2
    rw [hxy, mem_ball, dist_self] at this
    exact this hρ2
  have hAne' : ∀ x ∈ A, x ≠ y := fun x hx ↦
    hAne x ⟨ball_subset_closedBall hx.1, fun h' ↦ hx.2 (ball_subset_closedBall h')⟩
  have hws : ContDiffOn ℝ ∞ w {x | x ≠ y} :=
    (contDiffOn_annulusBarrier y (ρ / 2) ρ γ).const_smul m₀
  have hcmp := le_of_sphere_le_of_laplacian_nonpos_annulus hd (z := y) (ρ₁ := ρ / 2) (ρ₂ := ρ)
    (w := w) (H := h)
    (isViscSubharmonicOn_of_laplacian_nonneg hAopen
      ((hws.mono fun x hx ↦ hAne' x hx).of_le (by norm_cast)) fun x hx ↦ by
        have hc' : ContDiffAt ℝ 2 (annulusBarrier y (ρ / 2) ρ γ) x :=
          ((contDiffOn_annulusBarrier y (ρ / 2) ρ γ).contDiffAt
            (isOpen_ne.mem_nhds (hAne' x hx))).of_le (by norm_cast)
        rw [laplacian_smul _ hc']
        exact mul_nonneg hm₀.le (laplacian_annulusBarrier_pos (hAne' x hx) hρ2 hρ2ρ hγ
          (by simp only [γ]; linarith)).le)
    (hws.continuousOn.mono fun x hx ↦ hAne x hx)
    ((HarmonicOnNhd.contDiffOn_top isOpen_ball hh).mono fun x hx ↦ hx.1)
    (fun x hx ↦ (hh x hx.1).2.eq_of_nhds.le)
    (hc.mono fun x hx ↦ hx.1)
    (fun x hx ↦ by
      simp only [w, Pi.smul_apply, smul_eq_mul, annulusBarrier_eq_one hρ2 hρ2ρ hγ x hx,
        mul_one]
      exact hxmin hx)
    (fun x hx ↦ by
      simp only [w, Pi.smul_apply, smul_eq_mul, annulusBarrier_eq_zero x hx, mul_zero]
      exact hnn x (sphere_subset_closedBall hx))
  refine ⟨min (m₀ / (Dn * ρ ^ (d + 1))) (h xi / ρ), lt_min (by positivity) (by positivity),
    fun x hx ↦ ?_⟩
  by_cases hxa : x ∈ ball y (ρ / 2)
  · -- inner ball
    have hd0 : 0 ≤ dist x y := dist_nonneg
    calc min (m₀ / (Dn * ρ ^ (d + 1))) (h xi / ρ) * (ρ - dist x y)
        ≤ h xi / ρ * ρ :=
          mul_le_mul (min_le_right _ _) (by linarith) (by linarith [mem_closedBall.1 hx])
            (by positivity)
      _ = h xi := by field_simp
      _ ≤ h x := hximin (ball_subset_closedBall hxa)
  · -- annulus
    have hx' : x ∈ closedBall y ρ \ ball y (ρ / 2) := ⟨hx, hxa⟩
    have hs : 0 < dist x y := dist_pos.2 (hAne x hx')
    have hsρ : dist x y ≤ ρ := hx
    have key := div_pow_succ_le_rpow_neg_sub' hd hs hsρ
    refine le_trans ?_ (hcmp x hx')
    simp only [w, Pi.smul_apply, smul_eq_mul, annulusBarrier, ← dist_eq_norm]
    calc min (m₀ / (Dn * ρ ^ (d + 1))) (h xi / ρ) * (ρ - dist x y)
        ≤ m₀ / (Dn * ρ ^ (d + 1)) * (ρ - dist x y) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
      _ = m₀ * ((ρ - dist x y) / ρ ^ (d + 1) / Dn) := by field_simp
      _ ≤ m₀ * ((dist x y ^ (-γ) - ρ ^ (-γ)) / Dn) := by gcongr

/-- The closed ball `B̄_{ρ/2}(p + (ρ/2) n)` lies in `B_ρ(p + ρ n) ∪ {p}` (`|n| = 1`). -/
private theorem closedBall_half_subset {p n : E d} (hn : ‖n‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    closedBall (p + (ρ / 2) • n) (ρ / 2) ⊆ insert p (ball (p + ρ • n) ρ) := by
  intro x hx
  set v := x - p with hv
  have hx' : ‖v - (ρ / 2) • n‖ ≤ ρ / 2 := by
    rw [mem_closedBall, dist_eq_norm] at hx
    convert hx using 2; rw [hv]; abel
  have h1 : ‖v - (ρ / 2) • n‖ ^ 2 = ‖v‖ ^ 2 - ρ * inner ℝ v n + (ρ / 2) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, inner_smul_right, hn, Real.norm_of_nonneg (by positivity)]
    ring
  have h2 : ‖v - ρ • n‖ ^ 2 = ‖v‖ ^ 2 - 2 * ρ * inner ℝ v n + ρ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, inner_smul_right, hn, Real.norm_of_nonneg hρ.le]
    ring
  have hsq : ‖v - (ρ / 2) • n‖ ^ 2 ≤ (ρ / 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hx' 2
  have hvn : ‖v‖ ^ 2 ≤ ρ * inner ℝ v n := by linarith
  rcases le_or_gt (inner ℝ v n) 0 with hle | hlt
  · left
    have : ‖v‖ ^ 2 ≤ 0 := hvn.trans (mul_nonpos_of_nonneg_of_nonpos hρ.le hle)
    have hv0 : v = 0 := by
      rw [← norm_eq_zero]; nlinarith [norm_nonneg v]
    rw [hv, sub_eq_zero] at hv0
    exact hv0
  · right
    rw [mem_ball, dist_eq_norm, show x - (p + ρ • n) = v - ρ • n by rw [hv]; abel]
    have : ‖v - ρ • n‖ ^ 2 < ρ ^ 2 := by nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hρ.le two_ne_zero).1 this

/-- `|(p + t n) - (p + (ρ/2) n)| = ρ/2 - t` for `0 ≤ t ≤ ρ/2` and `|n| = 1`. -/
private theorem dist_add_smul {p n : E d} (hn : ‖n‖ = 1) {ρ t : ℝ} (_ht : 0 ≤ t)
    (htρ : t ≤ ρ / 2) : dist (p + t • n) (p + (ρ / 2) • n) = ρ / 2 - t := by
  rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hn, mul_one, Real.norm_eq_abs,
    abs_of_nonpos (by linarith)]
  ring

/-- **Hopf lemma at a point with an interior tangent ball.** Let `|n| = 1`, `ρ > 0`, and let `h`
be harmonic and positive in `B = B_ρ(p + ρ n)`, continuous at `p` relative to `B`, with
`h(p) = 0`. Then there is `c > 0` with `c t ≤ h(p + t n)` for `0 ≤ t ≤ ρ/2`. -/
theorem HarmonicOnNhd.hopf (hd : 1 ≤ d) {h : E d → ℝ} {p n : E d} {ρ : ℝ} (hρ : 0 < ρ)
    (hn : ‖n‖ = 1) (hh : HarmonicOnNhd h (ball (p + ρ • n) ρ))
    (hpos : ∀ x ∈ ball (p + ρ • n) ρ, 0 < h x)
    (hcont : ContinuousWithinAt h (ball (p + ρ • n) ρ) p) (hp : h p = 0) :
    ∃ c > 0, ∀ t, 0 ≤ t → t ≤ ρ / 2 → c * t ≤ h (p + t • n) := by
  set y := p + (ρ / 2) • n
  have hsub := closedBall_half_subset (p := p) hn hρ
  have hball : ball y (ρ / 2) ⊆ ball (p + ρ • n) ρ := fun x hx ↦ by
    rcases hsub (ball_subset_closedBall hx) with rfl | h'
    · exfalso
      rw [mem_ball, dist_eq_norm, show x - (x + (ρ / 2) • n) = -((ρ / 2) • n) by abel,
        norm_neg, norm_smul, hn, mul_one, Real.norm_of_nonneg (by positivity)] at hx
      exact lt_irrefl _ hx
    · exact h'
  have hc : ContinuousOn h (closedBall y (ρ / 2)) := by
    intro x hx
    rcases hsub hx with rfl | h'
    · exact (continuousWithinAt_insert_self.2 hcont).mono hsub
    · exact ((hh x h').1.continuousAt).continuousWithinAt
  obtain ⟨c, hc0, hcb⟩ := HarmonicOnNhd.exists_mul_sub_dist_le hd (half_pos hρ) (hh.mono hball) hc
    (fun x hx ↦ hpos x (hball hx))
  refine ⟨c, hc0, fun t ht htρ ↦ ?_⟩
  have hmem : p + t • n ∈ closedBall y (ρ / 2) := by
    rw [mem_closedBall, dist_add_smul hn ht htρ]; linarith
  have := hcb _ hmem
  rwa [dist_add_smul hn ht htρ, sub_sub_cancel] at this

/-- **Hopf lemma, negative form.** Let `|n| = 1`, `ρ > 0`, and let `h` be harmonic and negative
in `B = B_ρ(p + ρ n)`, continuous at `p` relative to `B`, with `h(p) = 0`. Then there is `c > 0`
with `h(p + t n) ≤ -c t` for `0 ≤ t ≤ ρ/2`. -/
theorem HarmonicOnNhd.hopf_neg (hd : 1 ≤ d) {h : E d → ℝ} {p n : E d} {ρ : ℝ} (hρ : 0 < ρ)
    (hn : ‖n‖ = 1) (hh : HarmonicOnNhd h (ball (p + ρ • n) ρ))
    (hneg : ∀ x ∈ ball (p + ρ • n) ρ, h x < 0)
    (hcont : ContinuousWithinAt h (ball (p + ρ • n) ρ) p) (hp : h p = 0) :
    ∃ c > 0, ∀ t, 0 ≤ t → t ≤ ρ / 2 → h (p + t • n) ≤ -(c * t) := by
  obtain ⟨c, hc0, hc⟩ := HarmonicOnNhd.hopf hd hρ hn hh.neg (fun x hx ↦ by
    simp only [Pi.neg_apply]; linarith [hneg x hx]) hcont.neg (by simp [hp])
  exact ⟨c, hc0, fun t ht htρ ↦ by have := hc t ht htρ; simp only [Pi.neg_apply] at this; linarith⟩

/-- **Hopf lemma, difference-quotient form.** Under the hypotheses of `HarmonicOnNhd.hopf_neg`,
the inward difference quotients `h(p + t n) / t` are eventually `≤ -c < 0` as `t ↓ 0`; in
particular `limsup_{t↓0} h(p + t n)/t < 0`. -/
theorem HarmonicOnNhd.eventually_div_le_neg (hd : 1 ≤ d) {h : E d → ℝ} {p n : E d} {ρ : ℝ}
    (hρ : 0 < ρ) (hn : ‖n‖ = 1) (hh : HarmonicOnNhd h (ball (p + ρ • n) ρ))
    (hneg : ∀ x ∈ ball (p + ρ • n) ρ, h x < 0)
    (hcont : ContinuousWithinAt h (ball (p + ρ • n) ρ) p) (hp : h p = 0) :
    ∃ c > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), h (p + t • n) / t ≤ -c := by
  obtain ⟨c, hc0, hc⟩ := HarmonicOnNhd.hopf_neg hd hρ hn hh hneg hcont hp
  refine ⟨c, hc0, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos hρ)] with t ht
  rw [div_le_iff₀ ht.1]
  have := hc t ht.1.le ht.2.le
  linarith

/-- **Hopf lemma, derivative form (positive case).** Let `|n| = 1`, `ρ > 0`, `h` harmonic and
positive in `B_ρ(p + ρ n)`, differentiable at `p` with derivative `h'`, and `h(p) = 0`. Then
`h' n > 0`. -/
theorem HasFDerivAt.hopf_pos (hd : 1 ≤ d) {h : E d → ℝ} {h' : E d →L[ℝ] ℝ} {p n : E d} {ρ : ℝ}
    (hρ : 0 < ρ) (hn : ‖n‖ = 1) (hder : HasFDerivAt h h' p)
    (hh : HarmonicOnNhd h (ball (p + ρ • n) ρ)) (hpos : ∀ x ∈ ball (p + ρ • n) ρ, 0 < h x)
    (hp : h p = 0) : 0 < h' n := by
  obtain ⟨c, hc0, hc⟩ := HarmonicOnNhd.hopf hd hρ hn hh hpos
    hder.continuousAt.continuousWithinAt hp
  have hline : HasDerivAt (fun t : ℝ ↦ h (p + t • n)) (h' n) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ p + t • n) n 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add p
    have h2 : HasFDerivAt h h' (p + (0 : ℝ) • n) := by simpa using hder
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  have hlim := hline.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), c ≤ t⁻¹ • (h (p + (0 + t) • n) - h (p + (0 : ℝ) • n)) := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hρ)] with t ht
    simp only [zero_add, zero_smul, add_zero, hp, sub_zero, smul_eq_mul]
    rw [le_inv_mul_iff₀ ht.1]
    linarith [hc t ht.1.le ht.2.le]
  exact hc0.trans_le (ge_of_tendsto hlim hev)

/-- **Hopf lemma, derivative form (negative case).** Let `|n| = 1`, `ρ > 0`, `h` harmonic and
negative in `B_ρ(p + ρ n)`, differentiable at `p` with derivative `h'`, and `h(p) = 0`. Then
`h' n < 0`. -/
theorem HasFDerivAt.hopf_neg (hd : 1 ≤ d) {h : E d → ℝ} {h' : E d →L[ℝ] ℝ} {p n : E d} {ρ : ℝ}
    (hρ : 0 < ρ) (hn : ‖n‖ = 1) (hder : HasFDerivAt h h' p)
    (hh : HarmonicOnNhd h (ball (p + ρ • n) ρ)) (hneg : ∀ x ∈ ball (p + ρ • n) ρ, h x < 0)
    (hp : h p = 0) : h' n < 0 := by
  have := HasFDerivAt.hopf_pos hd hρ hn hder.neg hh.neg
    (fun x hx ↦ by simp only [Pi.neg_apply]; linarith [hneg x hx]) (by simp [hp])
  simp only [neg_apply] at this
  linarith

end EllipticBernoulli
