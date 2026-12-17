/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Basic.Setting
import Mathlib.Topology.Order.Compact
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# The continuity method of De Silva–Jerison

An abstract form of the deformation argument of De Silva–Jerison (2011), Step 3 of the proof of
Theorem 1.3. Let `v ≤ w` on an open set `B`, `0 ≤ g ≤ 1` and `T > 0`. Suppose failures of
`v ≤ (w - t g)⁺` can only occur in a compact `K ⊆ B`, and that whenever `v ≤ (w - t₀ g)⁺` holds on
`B` with `t₀ < T`, the inequality is strict, `v < w - t₀ g`, on `K ∩ closure {v > 0}`. Then
`v ≤ (w - T g)⁺` on `B`: the set of admissible `t` is closed, contains `0`, and is open in
`[0, T]` by a compactness argument.

## Main results

* `deformation`.

## References

* D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
  (2011), no. 4, 538–555; arXiv:1009.4694.
-/

open Set Filter Topology

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- **The continuity method.** See the module docstring. -/
theorem deformation {B K : Set (E d)} (hK : IsCompact K) (hKB : K ⊆ B) {v w g : E d → ℝ}
    (hv : ContinuousOn v B) (hw : ContinuousOn w B) (hg : ContinuousOn g B)
    (hg0 : ∀ x ∈ B, 0 ≤ g x) (hg1 : ∀ x ∈ B, g x ≤ 1) {T : ℝ} (hT : 0 < T)
    (h0 : ∀ x ∈ B, v x ≤ w x)
    (hout : ∀ t ∈ Icc 0 T, ∀ x ∈ B, x ∉ K → 0 < v x → v x ≤ w x - t * g x)
    (hstrict : ∀ t₀ ∈ Ico 0 T, (∀ x ∈ B, v x ≤ max (w x - t₀ * g x) 0) →
      ∀ x ∈ K ∩ closure {x ∈ B | 0 < v x}, 0 < w x - t₀ * g x - v x) :
    ∀ x ∈ B, v x ≤ max (w x - T * g x) 0 := by
  set S : Set ℝ := Icc 0 T ∩ ⋂ x ∈ B, {t : ℝ | v x ≤ max (w x - t * g x) 0} with hS
  have hSc : IsClosed S := by
    refine isClosed_Icc.inter (isClosed_biInter fun x _ ↦ ?_)
    exact isClosed_le continuous_const
      ((continuous_const.sub (continuous_id.mul continuous_const)).max continuous_const)
  have hmemS : ∀ t, t ∈ S ↔ t ∈ Icc 0 T ∧ ∀ x ∈ B, v x ≤ max (w x - t * g x) 0 := by
    intro t; simp [hS]
  have h0S : (0 : ℝ) ∈ S := (hmemS 0).2 ⟨⟨le_rfl, hT.le⟩, fun x hx ↦ by
    simp only [zero_mul, sub_zero]; exact (h0 x hx).trans (le_max_left _ _)⟩
  have hbdd : BddAbove S := ⟨T, fun t ht ↦ ((hmemS t).1 ht).1.2⟩
  set t₀ := sSup S with ht₀
  have ht₀S : t₀ ∈ S := hSc.csSup_mem ⟨0, h0S⟩ hbdd
  obtain ⟨⟨ht₀0, ht₀T⟩, hP₀⟩ := (hmemS t₀).1 ht₀S
  rcases ht₀T.lt_or_eq with hlt | heq
  · exfalso
    -- a uniform gap on the compact set `K' = K ∩ closure {v > 0}`
    set K' := K ∩ closure {x ∈ B | 0 < v x} with hK'
    have hK'c : IsCompact K' := hK.inter_right isClosed_closure
    have hF : ∀ x ∈ K', 0 < w x - t₀ * g x - v x := hstrict t₀ ⟨ht₀0, hlt⟩ hP₀
    obtain ⟨η, hη, hηK⟩ : ∃ η > 0, ∀ x ∈ K', η ≤ w x - t₀ * g x - v x := by
      rcases K'.eq_empty_or_nonempty with hE | hne
      · exact ⟨1, one_pos, by simp [hE]⟩
      · have hcont : ContinuousOn (fun x ↦ w x - t₀ * g x - v x) K' :=
          ((hw.sub (continuousOn_const.mul hg)).sub hv).mono (inter_subset_left.trans hKB)
        obtain ⟨xm, hxm, hmin⟩ := hK'c.exists_isMinOn hne hcont
        exact ⟨_, hF xm hxm, fun x hx ↦ hmin hx⟩
    set t := min T (t₀ + η / 2) with ht
    have htt₀ : t₀ < t := lt_min hlt (by linarith)
    have htS : t ∈ S := by
      refine (hmemS t).2 ⟨⟨by linarith, min_le_left _ _⟩, fun x hx ↦ ?_⟩
      by_cases hvx : 0 < v x
      · by_cases hxK : x ∈ K
        · have hxK' : x ∈ K' := ⟨hxK, subset_closure ⟨hx, hvx⟩⟩
          have h1 := hηK x hxK'
          have h2 : (t - t₀) * g x ≤ η / 2 := by
            have : t - t₀ ≤ η / 2 := by linarith [min_le_right T (t₀ + η / 2)]
            calc (t - t₀) * g x ≤ (η / 2) * 1 :=
                  mul_le_mul this (hg1 x hx) (hg0 x hx) (by positivity)
              _ = η / 2 := mul_one _
          exact le_max_of_le_left (by nlinarith)
        · exact le_max_of_le_left (hout t ⟨by linarith, min_le_left _ _⟩ x hx hxK hvx)
      · exact (not_lt.1 hvx).trans (le_max_right _ _)
    exact absurd (le_csSup hbdd htS) (not_le.2 htt₀)
  · rw [← heq]; exact hP₀

end EllipticBernoulli
