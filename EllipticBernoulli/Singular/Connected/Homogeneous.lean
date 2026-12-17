/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Basic.Setting
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import EllipticBernoulli.Defs.TwoPhase
import EllipticBernoulli.Singular.Component
import EllipticBernoulli.TwoPhase.Homogeneous
import EllipticBernoulli.TwoPhase.Rescaling.TwoPlane

/-!
# Connectedness of the positive phase of a homogeneous function

Let `f ≥ 0` be Lipschitz, positively `1`-homogeneous, and harmonic on `{f > 0}`. If `{f = 0}` has
positive Lebesgue measure, then `{f > 0}` is preconnected.

This is the homogeneous step of Edelen–Spolaor–Velichkov, Theorem 2.3, proved without
minimality: if `Ω` is a connected component of `{f > 0}` and `{f > 0} \ Ω ≠ ∅`, then
`v = f` on `Ω`, `v = -f` off `Ω` is Lipschitz, `1`-homogeneous (components of an open cone are
cones) and harmonic in both phases, so it is a two-plane function, whose zero set is null.

## Main results

* `isPreconnected_of_forall_mem_connectedComponentIn`: a set is preconnected if each of its points
  lies in the connected component of each other point.
* `smul_mem_connectedComponentIn_of_homogeneous`: components of `{f > 0}` are cones.
* `isPreconnected_posSet_of_homogeneous`: the homogeneous case.

## References

* N. Edelen, L. Spolaor, B. Velichkov, *A strong maximum principle for minimizers of the one-phase
  Bernoulli problem*, Indiana Univ. Math. J. 73 (2024); arXiv:2205.00401.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped NNReal

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- A set `F` is preconnected if every point of `F` lies in the connected component in `F` of
every other point of `F`. -/
theorem isPreconnected_of_forall_mem_connectedComponentIn {X : Type*} [TopologicalSpace X]
    {F : Set X} (h : ∀ p ∈ F, ∀ q ∈ F, q ∈ connectedComponentIn F p) : IsPreconnected F := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact isPreconnected_empty
  · have hF : F = connectedComponentIn F p :=
      Subset.antisymm (fun q hq ↦ h p hp q hq) (connectedComponentIn_subset _ _)
    rw [hF]
    exact isPreconnected_connectedComponentIn

/-- **Components of an open cone are cones.** If `f` is positively `1`-homogeneous and
`f x > 0`, then `t • x` lies in the component of `{f > 0}` through `x` for every `t > 0`. -/
theorem smul_mem_connectedComponentIn_of_homogeneous {f : E d → ℝ}
    (hhom : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t * f x) {x : E d} (hx : 0 < f x) {t : ℝ}
    (ht : 0 < t) : t • x ∈ connectedComponentIn {y | 0 < f y} x := by
  have hS : IsPreconnected ((fun s : ℝ ↦ s • x) '' Icc (min 1 t) (max 1 t)) :=
    isPreconnected_Icc.image _ (continuous_id.smul continuous_const).continuousOn
  have hsub : (fun s : ℝ ↦ s • x) '' Icc (min 1 t) (max 1 t) ⊆ {y | 0 < f y} := by
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : 0 < s := lt_of_lt_of_le (lt_min one_pos ht) hs.1
    simp only [mem_ofPred_eq, hhom s hs0]
    positivity
  refine hS.subset_connectedComponentIn ⟨1, ⟨min_le_left _ _, le_max_left _ _⟩, one_smul _ _⟩
    hsub ⟨t, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩

/-- **The homogeneous case** (Edelen–Spolaor–Velichkov, Theorem 2.3, Step 1, by a two-phase
argument). Let `f ≥ 0` be Lipschitz, positively `1`-homogeneous and harmonic on `{f > 0}`, with
`|{f = 0}| ≠ 0`. Then `{f > 0}` is preconnected. -/
theorem isPreconnected_posSet_of_homogeneous {f : E d → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hnn : ∀ x, 0 ≤ f x) (hhom : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t * f x)
    (hH : HarmonicOnNhd f {x | 0 < f x}) (hzero : volume {x | f x = 0} ≠ 0) :
    IsPreconnected {x | 0 < f x} := by
  classical
  set P : Set (E d) := {x | 0 < f x} with hPdef
  have hPo : IsOpen P := isOpen_lt continuous_const hf.continuous
  refine isPreconnected_of_forall_mem_connectedComponentIn fun a ha b hb ↦ ?_
  by_contra hba
  set Ω := connectedComponentIn P a with hΩdef
  have hΩo : IsOpen Ω := hPo.connectedComponentIn
  have hΩP : Ω ⊆ P := connectedComponentIn_subset _ _
  have hcl : ∀ z ∈ P, z ∈ closure Ω → z ∈ Ω := fun z hzP hz ↦
    mem_connectedComponentIn_of_mem_closure hPo hz hzP
  have hz0 : ∀ c, c ∈ closure Ω → c ∉ Ω → f c = 0 := fun c hc hcΩ ↦
    le_antisymm (not_lt.1 fun h ↦ hcΩ (hcl c h hc)) (hnn c)
  have hw : LipschitzWith L (Ω.indicator f) :=
    lipschitzOnWith_univ.1 (LipschitzOnWith.indicator_of_convex convex_univ hΩo
      (hf.lipschitzOnWith (s := univ)) fun c _ hc hcΩ ↦ hz0 c hc hcΩ)
  set v : E d → ℝ := fun x ↦ Ω.indicator f x + Ω.indicator f x - f x with hvdef
  have hv : LipschitzWith (L + L + L) v := (hw.add hw).sub hf
  have hvx : ∀ y, v y = if y ∈ Ω then f y else -f y := fun y ↦ by
    by_cases hy : y ∈ Ω <;> simp [hvdef, indicator, hy]
  -- `Ω` is a cone
  have hcone : ∀ x ∈ P, ∀ t : ℝ, 0 < t → (t • x ∈ Ω ↔ x ∈ Ω) := by
    intro x hx t ht
    constructor
    · intro htx
      have htxP : 0 < f (t • x) := hΩP htx
      rw [hΩdef, connectedComponentIn_eq htx]
      have := smul_mem_connectedComponentIn_of_homogeneous hhom htxP (inv_pos.2 ht)
      rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
    · intro hxΩ
      rw [hΩdef, connectedComponentIn_eq hxΩ]
      exact smul_mem_connectedComponentIn_of_homogeneous hhom hx ht
  have hvhom : ∀ t : ℝ, 0 < t → ∀ x, v (t • x) = t * v x := by
    intro t ht x
    by_cases hxP : x ∈ P
    · rw [hvx, hvx, hhom t ht]
      by_cases hxΩ : x ∈ Ω
      · simp [(hcone x hxP t ht).2 hxΩ, hxΩ]
      · simp only [show t • x ∉ Ω from fun h ↦ hxΩ ((hcone x hxP t ht).1 h), hxΩ, ↓reduceIte]
        ring
    · have hfx : f x = 0 := le_antisymm (not_lt.1 hxP) (hnn x)
      have hftx : f (t • x) = 0 := by rw [hhom t ht, hfx, mul_zero]
      rw [hvx, hvx, hftx, hfx]
      split_ifs <;> simp
  have hvpos : {x | 0 < v x} = Ω := by
    ext y
    simp only [mem_ofPred_eq, hvx]
    split_ifs with hy
    · exact ⟨fun _ ↦ hy, fun _ ↦ hΩP hy⟩
    · exact ⟨fun h ↦ absurd (hnn y) (by linarith), fun h ↦ absurd h hy⟩
  have hvneg : {x | v x < 0} = P \ closure Ω := by
    ext y
    simp only [mem_ofPred_eq, hvx, Set.mem_sdiff]
    split_ifs with hy
    · exact ⟨fun h ↦ absurd (hnn y) (by linarith), fun h ↦ absurd (subset_closure hy) h.2⟩
    · refine ⟨fun h ↦ ⟨show 0 < f y by linarith, fun hc ↦ hy (hcl y (by
        change 0 < f y; linarith) hc)⟩, fun h ↦ by have : 0 < f y := h.1; linarith⟩
  have hHpos : HarmonicOnNhd v {x | 0 < v x} := by
    rw [hvpos]
    intro y hy
    refine (harmonicAt_congr_nhds ?_).2 (hH y (hΩP hy))
    filter_upwards [hΩo.mem_nhds hy] with z hz
    simp [hvx, hz]
  have hHneg : HarmonicOnNhd v {x | v x < 0} := by
    rw [hvneg]
    intro y hy
    refine (harmonicAt_congr_nhds ?_).2 (hH y hy.1).neg
    filter_upwards [(hPo.sdiff isClosed_closure).mem_nhds hy] with z hz
    have hzΩ : z ∉ Ω := fun h ↦ hz.2 (subset_closure h)
    simp [hvx, hzΩ]
  have hva : 0 < v a := by
    have haΩ : a ∈ Ω := mem_connectedComponentIn ha
    have h : a ∈ {x | 0 < v x} := hvpos ▸ haΩ
    exact h
  have hvb : v b < 0 := by
    have h : b ∈ {x | v x < 0} := hvneg ▸ ⟨hb, fun hc ↦ hba (hcl b hb hc)⟩
    exact h
  obtain ⟨e, α, β, he, hα, hβ, hvtp⟩ :=
    homogeneousTwoPhaseIn d v _ hv hvhom hHpos hHneg ⟨a, hva⟩ ⟨b, hvb⟩
  refine hzero (measure_mono_null (fun x hx ↦ ?_) (volume_setOf_twoPlane_eq_zero he hα hβ))
  have hx' : f x = 0 := hx
  change twoPlane α β e 0 x = 0
  rw [← hvtp, hvx, hx']
  split_ifs <;> simp

end EllipticBernoulli
