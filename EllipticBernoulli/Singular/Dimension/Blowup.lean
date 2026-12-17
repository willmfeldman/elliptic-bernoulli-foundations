/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Singular
public import EllipticBernoulli.Defs.Regularity
public import EllipticBernoulli.Singular.Content.Basic
import EllipticBernoulli.Singular.Content.Semicontinuity
import EllipticBernoulli.Singular.Compactness.Blowup
import EllipticBernoulli.Singular.Compactness.Homogeneity
import EllipticBernoulli.Singular.Regular.Rescale
import EllipticBernoulli.Singular.Regular.Semicontinuity

/-!
# Positive Hausdorff content of the singular set passes to blow-ups

Let `U` be open and `u ≥ 0` a continuous local minimizer of `J(v, B) = ∫_B |∇v|² + |{v > 0} ∩ B|`
in `U`.

* `mem_singularSet_blowup`: if `z + s • y` is a singular point of `u`, then `y` is a singular point
  of the blow-up `blowup u z s` in the rescaled domain.
* `exists_blowup_hausdorffContent_pos`: at a singular point `x₀` where the `s`-dimensional upper
  density `limsup_{r → 0+} r^{-s} H^s_∞(Sing u ∩ B̄_r(x₀))` is positive, some blow-up limit `u₀` of
  `u` at `x₀` is a nonnegative, one-homogeneous global minimizer with `0` on its free boundary and
  `H^s_∞(Sing u₀ ∩ B̄₁) > 0` (upper semicontinuity of the content and of the singular set).
* `IsBlowupLimit.add_eq_of_invariant`: invariance of `u` along a subspace passes to blow-up limits.

This is the compactness step of Federer's dimension reduction (Weiss (1999); Velichkov (2023),
Chapter 10).

## References

* G. S. Weiss, *Partial regularity for a minimum problem with free boundary*, J. Geom. Anal. 9
  (1999), no. 2, 317–326.
* B. Velichkov, *Regularity of the One-phase Free Boundaries*, Lecture Notes of the Unione
  Matematica Italiana 28, Springer, 2023, Chapter 10.
* E. Giusti, *Minimal Surfaces and Functions of Bounded Variation*, Birkhäuser, 1984, Chapter 11.
-/

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- **Singular points of blow-ups.** If `z + s • y` is a singular free-boundary point of `u` in
`U`, then `y` is a singular free-boundary point of `blowup u z s` in `(z + s ·)⁻¹ U`. -/
theorem mem_singularSet_blowup {U : Set (E d)} {u : E d → ℝ} (z : E d) {s : ℝ} (hs : 0 < s)
    {y : E d} (h : z + s • y ∈ singularSet U u) :
    y ∈ singularSet ((fun w ↦ z + s • w) ⁻¹' U) (blowup u z s) :=
  ⟨(mem_freeBoundary_blowup_iff z hs y).2 h.1, fun hreg ↦ h.2 (hreg.of_blowup hs)⟩

/-- **Invariance passes to blow-up limits.** If `u (x + v) = u x` for all `v` in a submodule `V`,
then every blow-up limit of `u` (at any point) has the same invariance. -/
theorem IsBlowupLimit.add_eq_of_invariant {u v : E d → ℝ} {x₀ : E d} (h : IsBlowupLimit u x₀ v)
    {V : Submodule ℝ (E d)} (hinv : ∀ x, ∀ a ∈ V, u (x + a) = u x) (x : E d) {a : E d}
    (ha : a ∈ V) : v (x + a) = v x := by
  obtain ⟨r, -, -, hconv⟩ := h
  have hconv' := tendstoLocallyUniformlyOn_univ.2 hconv
  have h1 := hconv'.tendsto_at (mem_univ (x + a))
  have h2 := hconv'.tendsto_at (mem_univ x)
  have heq : (fun n ↦ blowup u x₀ (r n) (x + a)) = fun n ↦ blowup u x₀ (r n) x := by
    funext n
    simp only [blowup, smul_add, ← add_assoc]
    rw [hinv _ _ (V.smul_mem _ ha)]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- A sequence `r k → 0⁺` along which a positive `limsup` at `0⁺` is beaten by `c`. -/
private theorem exists_seq_lt_of_lt_limsup {f : ℝ → ℝ≥0∞} {c : ℝ≥0∞}
    (hc : c < limsup f (𝓝[>] 0)) :
    ∃ r : ℕ → ℝ, (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0) ∧ ∀ k, c < f (r k) := by
  have hfr : ∃ᶠ x in 𝓝[>] (0 : ℝ), c < f x := frequently_lt_of_lt_limsup (by isBoundedDefault) hc
  have hfr' : ∃ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ c < f x :=
    (hfr.and_eventually self_mem_nhdsWithin).mono fun x hx ↦ ⟨hx.2, hx.1⟩
  obtain ⟨r, hrt, hr⟩ := exists_seq_forall_of_frequently hfr'
  exact ⟨r, fun k ↦ (hr k).1, tendsto_nhds_of_tendsto_nhdsWithin hrt, fun k ↦ (hr k).2⟩

/-- Rescaled content: `H^s_∞(A⁻¹(S ∩ B̄_ρ(x₀))) = ρ^{-s} H^s_∞(S ∩ B̄_ρ(x₀))` for
`A y = x₀ + ρ • y`. -/
private theorem hausdorffContent_preimage_eq {s : ℝ} (hs : 0 ≤ s) (S : Set (E d)) (x₀ : E d)
    {ρ : ℝ} (hρ : 0 < ρ) :
    hausdorffContent s ((fun y ↦ x₀ + ρ • y) ⁻¹' (S ∩ closedBall x₀ ρ)) =
      hausdorffContent s (S ∩ closedBall x₀ ρ) / ENNReal.ofReal ρ ^ s := by
  set T := S ∩ closedBall x₀ ρ
  have hsurj : Function.Surjective fun y : E d ↦ x₀ + ρ • y := fun z ↦
    ⟨ρ⁻¹ • (z - x₀), by simp [smul_smul, mul_inv_cancel₀ hρ.ne']⟩
  have himg := hausdorffContent_image_add_smul_of_pos x₀ hρ hs
    ((fun y : E d ↦ x₀ + ρ • y) ⁻¹' T)
  rw [image_preimage_eq _ hsurj] at himg
  have h0 : ENNReal.ofReal ρ ^ s ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hρ) ENNReal.ofReal_ne_top).ne'
  have htop : ENNReal.ofReal ρ ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs ENNReal.ofReal_ne_top
  rw [himg, mul_comm, ENNReal.mul_div_cancel_right h0 htop]

/-- **Positive content of the singular set passes to blow-ups** (Federer's dimension reduction;
Weiss (1999), Velichkov (2023), Chapter 10). Let `d ≥ 2`, `0 ≤ s`, `U` open, `u ≥ 0` continuous on
`U` and a local minimizer of `J` in `U`, and `x₀ ∈ singularSet U u` with
`limsup_{r → 0+} r^{-s} H^s_∞(singularSet U u ∩ B̄_r(x₀)) > 0`. Then some blow-up limit `u₀` of `u`
at `x₀` is a continuous, nonnegative, one-homogeneous global minimizer of `J` with
`0 ∈ freeBoundary u₀ univ` and `H^s_∞(singularSet univ u₀ ∩ B̄₁(0)) > 0`. -/
theorem exists_blowup_hausdorffContent_pos (hd : 2 ≤ d) {s : ℝ} (hs : 0 ≤ s) {U : Set (E d)}
    {u : E d → ℝ} (hU : IsOpen U) (hc : ContinuousOn u U) (hnn : ∀ y ∈ U, 0 ≤ u y)
    (hmin : IsLocalEnergyMinimizer U (fun _ ↦ 1) u) {x₀ : E d} (hx₀ : x₀ ∈ singularSet U u)
    (hdens : 0 < limsup (fun r : ℝ ↦
      hausdorffContent s (singularSet U u ∩ closedBall x₀ r) / ENNReal.ofReal r ^ s) (𝓝[>] 0)) :
    ∃ u₀ : E d → ℝ, IsBlowupLimit u x₀ u₀ ∧ Continuous u₀ ∧
      IsLocalEnergyMinimizer univ (fun _ ↦ 1) u₀ ∧ (∀ y, 0 ≤ u₀ y) ∧
      0 ∈ freeBoundary u₀ univ ∧ (∀ t : ℝ, 0 < t → ∀ y, u₀ (t • y) = t * u₀ y) ∧
      0 < hausdorffContent s (singularSet univ u₀ ∩ closedBall 0 1) := by
  set S := singularSet U u
  obtain ⟨c, hc0, hclt⟩ := exists_between hdens
  obtain ⟨r, hr, hr0, hrc⟩ := exists_seq_lt_of_lt_limsup hclt
  obtain ⟨φ, hφ, u₀, L, hL, hconv, hmin₀, hnn₀, -, hfb, hhom⟩ :=
    exists_blowup_limit_homogeneous hd hU hc hnn hmin hx₀.1 hr hr0
  set ρ : ℕ → ℝ := fun k ↦ r (φ k) with hρdef
  have hρ : ∀ k, 0 < ρ k := fun k ↦ hr _
  have hρ0 : Tendsto ρ atTop (𝓝 0) := hr0.comp hφ.tendsto_atTop
  have hx₀U : x₀ ∈ U := hx₀.1.2
  refine ⟨u₀, ⟨ρ, hρ, hρ0, hconv⟩, hL.continuous, hmin₀, hnn₀, hfb, hhom, ?_⟩
  set K : ℕ → Set (E d) := fun k ↦ (fun y ↦ x₀ + ρ k • y) ⁻¹' (S ∩ closedBall x₀ (ρ k))
    with hKdef
  have hKc : ∀ k, c < hausdorffContent s (K k) := fun k ↦ by
    rw [hKdef, hausdorffContent_preimage_eq hs S x₀ (hρ k)]
    exact hrc (φ k)
  have hKB : ∀ k, K k ⊆ closedBall 0 1 := fun k y hy ↦ by
    have h := hy.2
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (hρ k).le] at h
    rw [mem_closedBall, dist_zero_right]
    exact (mul_le_iff_le_one_right (hρ k)).1 (by simpa using h)
  have hkur : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ (y : ℕ → E d) (y₀ : E d),
      (∀ j, y j ∈ K (ψ j)) → Tendsto y atTop (𝓝 y₀) →
        y₀ ∈ singularSet univ u₀ ∩ closedBall 0 1 := by
    intro ψ hψ y y₀ hy hylim
    refine ⟨?_, isClosed_closedBall.mem_of_tendsto hylim
      (Eventually.of_forall fun j ↦ hKB _ (hy j))⟩
    have hρψ : Tendsto (fun j ↦ ρ (ψ j)) atTop (𝓝 0) := hρ0.comp hψ.tendsto_atTop
    have hconvψ : TendstoLocallyUniformly (fun j ↦ blowup u x₀ (ρ (ψ j))) u₀ atTop := by
      intro V hV x
      obtain ⟨t, ht, hev⟩ := hconv V hV x
      exact ⟨t, ht, hψ.tendsto_atTop.eventually hev⟩
    refine mem_singularSet_of_tendsto hd isOpen_univ
      (V := fun j ↦ (fun w ↦ x₀ + ρ (ψ j) • w) ⁻¹' U) (fun j ↦ hU.preimage (by fun_prop))
      (fun j ↦ ?_) (fun j w hw ↦ div_nonneg (hnn _ hw) (hρ _).le)
      (fun j ↦ blowup_isLocalEnergyMinimizer hU hmin x₀ (hρ _))
      (fun w t _ ↦ eventually_closedBall_subset_preimage hU hx₀U tendsto_const_nhds
        (fun j ↦ hρ (ψ j)) hρψ w t)
      (tendstoLocallyUniformlyOn_univ.2 hconvψ) hL.continuous.continuousOn (mem_univ _)
      (fun j ↦ mem_singularSet_blowup x₀ (hρ _) (hy j).1) hylim
    exact (hc.comp (by fun_prop : Continuous fun w : E d ↦ x₀ + ρ (ψ j) • w).continuousOn
      fun w hw ↦ hw).div_const _
  have hls := limsup_hausdorffContent_le_of_kuratowski hs (isCompact_closedBall 0 1) hKB hkur
  have hcle : c ≤ limsup (fun k ↦ hausdorffContent s (K k)) atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall fun k ↦ (hKc k).le) (by isBoundedDefault)
  exact hc0.trans_le (hcle.trans hls)

end EllipticBernoulli
