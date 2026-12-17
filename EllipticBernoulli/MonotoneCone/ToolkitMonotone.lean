/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Basic.Setting
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import EllipticBernoulli.Harmonic.StrongMax
import EllipticBernoulli.Harmonic.GradientEstimate
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Supergraph geometry and monotonicity along a direction

Let `e ∈ ℝᵈ`.

* `infDist_compl_le_infDist_compl_add`: if `D + a ⊆ D`, then
  `dist(x, Dᶜ) ≤ dist(x + a, Dᶜ)`. For a positive phase `D = {u > 0}` invariant under the
  translations `s e`, `s ≥ 0` (a supergraph in the direction `e`), the distance to the free
  boundary is non-decreasing along `e`.
* `le_of_hasDerivAt_nonneg_of_pos`: a continuous `g ≥ 0` on `[a, b]` with `g' ≥ 0` wherever
  `g > 0` satisfies `g(a) ≤ g(b)`.
* `fderiv_apply_nonneg_iff_monotone`: for `u ≥ 0` continuous on an open convex set `C` and
  differentiable in `{u > 0}`, monotonicity along `e` in integrated form
  (`u x ≤ u (x + s e)` for `s ≥ 0`) is equivalent to `∂_e u ≥ 0` in `{u > 0}`.
* `HarmonicOnNhd.fderiv_apply_pos_or_eq_zero` (strong maximum principle): if `u` is harmonic in
  the open set `D` and `∂_e u ≥ 0` there, then on each connected component of `D` either
  `∂_e u > 0` or `∂_e u ≡ 0`; in the second case `u` is invariant along `e` in that component
  (`eq_add_smul_of_fderiv_apply_eq_zero`).

These are the elementary facts behind the monotonicity hypotheses of De Silva–Jerison, *A gradient
bound for free boundary graphs*, Comm. Pure Appl. Math. 64 (2011), §2.
-/

open Set Filter Topology Metric InnerProductSpace

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-! ### Distance to the complement of a translation-invariant set -/

/-- If `D + a ⊆ D`, then `dist(x, Dᶜ) ≤ dist(x + a, Dᶜ)`. -/
theorem infDist_compl_le_infDist_compl_add {D : Set (E d)} {a : E d}
    (hD : ∀ x ∈ D, x + a ∈ D) (x : E d) : infDist x Dᶜ ≤ infDist (x + a) Dᶜ := by
  rcases Dᶜ.eq_empty_or_nonempty with h | h
  · rw [h, infDist_empty, infDist_empty]
  refine (le_infDist h).2 fun z hz ↦ ?_
  have hz' : z - a ∈ Dᶜ := fun h' ↦ hz (by simpa using hD _ h')
  calc infDist x Dᶜ ≤ dist x (z - a) := infDist_le_dist_of_mem hz'
    _ = dist (x + a) z := by rw [dist_eq_norm, dist_eq_norm]; congr 1; abel

/-- **Distance to the free boundary is non-decreasing along `e`.** If `D` is invariant under the
translations `s e`, `s ≥ 0`, then `s ↦ dist(x + s e, Dᶜ)` is non-decreasing on `[0, ∞)`. -/
theorem infDist_compl_le_infDist_compl_add_smul {D : Set (E d)} {e : E d}
    (hD : ∀ x ∈ D, ∀ s : ℝ, 0 ≤ s → x + s • e ∈ D) (x : E d) {s : ℝ} (hs : 0 ≤ s) :
    infDist x Dᶜ ≤ infDist (x + s • e) Dᶜ :=
  infDist_compl_le_infDist_compl_add (fun y hy ↦ hD y hy s hs) x

/-! ### Monotonicity from a one-sided derivative condition -/

/-- **Monotonicity on `{g > 0}` gives monotonicity.** Let `g ≥ 0` be continuous on `[a, b]`, with
`g' (t) ≥ 0` at every `t ∈ (a, b)` where `g(t) > 0`. Then `g(a) ≤ g(b)`. -/
theorem le_of_hasDerivAt_nonneg_of_pos {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn g (Icc a b)) (hnn : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hder : ∀ t ∈ Ioo a b, 0 < g t → HasDerivAt g (g' t) t ∧ 0 ≤ g' t) : g a ≤ g b := by
  by_contra hlt
  push Not at hlt
  set S := {t ∈ Icc a b | g t ≤ g b} with hSdef
  have hSc : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hbS : b ∈ S := ⟨⟨hab, le_rfl⟩, le_rfl⟩
  have hSb : BddBelow S := ⟨a, fun t ht ↦ ht.1.1⟩
  set τ := sInf S
  have hτ : τ ∈ S := hSc.csInf_mem ⟨b, hbS⟩ hSb
  have haτ : a < τ := by
    refine lt_of_le_of_ne hτ.1.1 fun h ↦ ?_
    have := hτ.2
    rw [← h] at this
    linarith
  -- on `[a, τ)`, `g > g b ≥ 0`
  have hgt : ∀ t ∈ Ico a τ, g b < g t := by
    intro t ht
    by_contra hle
    push Not at hle
    have : τ ≤ t := csInf_le hSb ⟨⟨ht.1, ht.2.le.trans hτ.1.2⟩, hle⟩
    linarith [ht.2]
  have hmono : MonotoneOn g (Icc a τ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc a τ)
      (hc.mono (Icc_subset_Icc le_rfl hτ.1.2)) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      have hpos : 0 < g t := lt_of_le_of_lt (hnn b ⟨hab, le_rfl⟩) (hgt t ⟨ht.1.le, ht.2⟩)
      exact (hder t ⟨ht.1, ht.2.trans_le hτ.1.2⟩ hpos).1.hasDerivWithinAt
    · rw [interior_Icc] at ht
      have hpos : 0 < g t := lt_of_le_of_lt (hnn b ⟨hab, le_rfl⟩) (hgt t ⟨ht.1.le, ht.2⟩)
      exact (hder t ⟨ht.1, ht.2.trans_le hτ.1.2⟩ hpos).2
  have := hmono ⟨le_rfl, haτ.le⟩ ⟨haτ.le, le_rfl⟩ haτ.le
  linarith [hτ.2]

/-- The line `t ↦ u(x + t e)` has derivative `∂_e u(x + t₀ e)` at `t₀` when `u` is differentiable
at `x + t₀ e`. -/
theorem hasDerivAt_fderiv_apply_line {u : E d → ℝ} {x e : E d} {t₀ : ℝ}
    (hu : DifferentiableAt ℝ u (x + t₀ • e)) :
    HasDerivAt (fun t : ℝ ↦ u (x + t • e)) (fderiv ℝ u (x + t₀ • e) e) t₀ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ x + t • e) e t₀ := by
    simpa using ((hasDerivAt_id t₀).smul_const e).const_add x
  exact hu.hasFDerivAt.comp_hasDerivAt t₀ h1

/-- **`∂_e u ≥ 0` gives integrated monotonicity.** Let `u ≥ 0` be continuous on `C`, and
differentiable with `∂_e u ≥ 0` at every point of `C` where `u > 0`. If the segment
`[x, x + s e]` (`s ≥ 0`) lies in `C`, then `u(x) ≤ u(x + s e)`. -/
theorem le_add_smul_of_fderiv_apply_nonneg {C : Set (E d)} {u : E d → ℝ} {e x : E d} {s : ℝ}
    (hs : 0 ≤ s) (hseg : ∀ t ∈ Icc 0 s, x + t • e ∈ C) (hc : ContinuousOn u C)
    (hnn : ∀ y ∈ C, 0 ≤ u y)
    (hder : ∀ y ∈ C, 0 < u y → DifferentiableAt ℝ u y ∧ 0 ≤ fderiv ℝ u y e) :
    u x ≤ u (x + s • e) := by
  have h := le_of_hasDerivAt_nonneg_of_pos (g := fun t : ℝ ↦ u (x + t • e))
    (g' := fun t ↦ fderiv ℝ u (x + t • e) e) hs
    (hc.comp (by fun_prop) fun t ht ↦ hseg t ht) (fun t ht ↦ hnn _ (hseg t ht))
    (fun t ht hpos ↦
      ⟨hasDerivAt_fderiv_apply_line (hder _ (hseg t (Ioo_subset_Icc_self ht)) hpos).1,
        (hder _ (hseg t (Ioo_subset_Icc_self ht)) hpos).2⟩)
  simpa using h

/-- **Integrated monotonicity gives `∂_e u ≥ 0`.** If `C` is open, `u(y) ≤ u(y + s e)` whenever
`y, y + s e ∈ C` and `s ≥ 0`, and `u` is differentiable at `x ∈ C`, then `∂_e u(x) ≥ 0`. -/
theorem fderiv_apply_nonneg_of_monotone {C : Set (E d)} {u : E d → ℝ} {e x : E d}
    (hC : IsOpen C) (hmono : ∀ y ∈ C, ∀ s : ℝ, 0 ≤ s → y + s • e ∈ C → u y ≤ u (y + s • e))
    (hx : x ∈ C) (hu : DifferentiableAt ℝ u x) : 0 ≤ fderiv ℝ u x e := by
  have hline : HasDerivAt (fun t : ℝ ↦ u (x + t • e)) (fderiv ℝ u x e) 0 := by
    simpa using hasDerivAt_fderiv_apply_line (x := x) (e := e) (t₀ := 0) (by simpa using hu)
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • e ∈ C := by
    have : ContinuousAt (fun t : ℝ ↦ x + t • e) 0 := by fun_prop
    exact this.preimage_mem_nhds (by simpa using hC.mem_nhds hx)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 ≤ t⁻¹ • (u (x + (0 + t) • e) - u (x + (0 : ℝ) • e)) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with t (ht : 0 < t) hxt
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 ht.le) (sub_nonneg.2 (hmono x hx t ht.le hxt))
  exact ge_of_tendsto hline.tendsto_slope_zero_right hev

/-- **Integrated monotonicity ⇔ `∂_e u ≥ 0` in the positive phase.** Let `C` be open and convex,
`u ≥ 0` continuous on `C` and differentiable in `{u > 0} ∩ C` (for instance harmonic there).
Then `u(x) ≤ u(x + s e)` for all `x, x + s e ∈ C` with `s ≥ 0` iff `∂_e u ≥ 0` in
`{u > 0} ∩ C`. -/
theorem fderiv_apply_nonneg_iff_monotone {C : Set (E d)} {u : E d → ℝ} {e : E d}
    (hC : IsOpen C) (hCc : Convex ℝ C) (hc : ContinuousOn u C) (hnn : ∀ y ∈ C, 0 ≤ u y)
    (hdiff : ∀ y ∈ posSet u C, DifferentiableAt ℝ u y) :
    (∀ x ∈ C, ∀ s : ℝ, 0 ≤ s → x + s • e ∈ C → u x ≤ u (x + s • e)) ↔
      ∀ x ∈ posSet u C, 0 ≤ fderiv ℝ u x e := by
  refine ⟨fun h x hx ↦ fderiv_apply_nonneg_of_monotone hC h hx.1 (hdiff x hx),
    fun h x hx s hs hxs ↦ le_add_smul_of_fderiv_apply_nonneg hs (fun t ht ↦ ?_) hc hnn
      fun y hy hpos ↦ ⟨hdiff y ⟨hy, hpos⟩, h y ⟨hy, hpos⟩⟩⟩
  rcases hs.lt_or_eq with hs' | rfl
  · have : x + t • e = (1 - t / s) • x + (t / s) • (x + s • e) := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ hs'.ne', sub_smul, one_smul]; abel
    rw [this]
    exact hCc hx hxs (sub_nonneg.2 ((div_le_one hs').2 ht.2)) (div_nonneg ht.1 hs'.le)
      (by ring)
  · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    simpa using hx

/-! ### Strict monotonicity on components -/

/-- **Strict monotonicity on components** (strong maximum principle). If `u` is harmonic in the
open set `D` and `∂_e u ≥ 0` in `D`, then on the connected component of `D` containing `x₀`
either `∂_e u > 0` everywhere or `∂_e u ≡ 0`. -/
theorem HarmonicOnNhd.fderiv_apply_pos_or_eq_zero {D : Set (E d)} (hD : IsOpen D)
    {u : E d → ℝ} (hu : HarmonicOnNhd u D) {e : E d} (hnn : ∀ x ∈ D, 0 ≤ fderiv ℝ u x e)
    (x₀ : E d) :
    (∀ x ∈ connectedComponentIn D x₀, 0 < fderiv ℝ u x e) ∨
      ∀ x ∈ connectedComponentIn D x₀, fderiv ℝ u x e = 0 := by
  set Ω := connectedComponentIn D x₀
  have hΩD : Ω ⊆ D := connectedComponentIn_subset _ _
  have hΩo : IsOpen Ω := hD.connectedComponentIn
  have hw : HarmonicOnNhd (fun x ↦ fderiv ℝ u x e) Ω :=
    (HarmonicOnNhd.fderiv_apply hD hu e).mono hΩD
  by_cases h : ∃ x₁ ∈ Ω, fderiv ℝ u x₁ e ≠ 0
  · obtain ⟨x₁, hx₁, hne⟩ := h
    exact Or.inl (HarmonicOnNhd.pos_of_nonneg hΩo isPreconnected_connectedComponentIn hw
      (fun y hy ↦ hnn y (hΩD hy)) hx₁ hne)
  · push Not at h
    exact Or.inr h

/-- **Invariance along `e` where `∂_e u ≡ 0`.** If `u` is differentiable on `C` with
`∂_e u = 0` there and the segment `[x, x + s e]` (`s ≥ 0`) lies in `C`, then
`u(x + s e) = u(x)`. -/
theorem eq_add_smul_of_fderiv_apply_eq_zero {C : Set (E d)} {u : E d → ℝ} {e x : E d} {s : ℝ}
    (hs : 0 ≤ s) (hseg : ∀ t ∈ Icc 0 s, x + t • e ∈ C)
    (hdiff : ∀ y ∈ C, DifferentiableAt ℝ u y) (h0 : ∀ y ∈ C, fderiv ℝ u y e = 0) :
    u (x + s • e) = u x := by
  have hc : ContinuousOn (fun t : ℝ ↦ u (x + t • e)) (Icc 0 s) := fun t ht ↦
    (hasDerivAt_fderiv_apply_line (hdiff _ (hseg t ht))).continuousAt.continuousWithinAt
  have := constant_of_has_deriv_right_zero hc (fun t ht ↦ by
    have := hasDerivAt_fderiv_apply_line (hdiff _ (hseg t (Ico_subset_Icc_self ht)))
    rw [h0 _ (hseg t (Ico_subset_Icc_self ht))] at this
    exact this.hasDerivWithinAt) s ⟨hs, le_rfl⟩
  simpa using this

end EllipticBernoulli
