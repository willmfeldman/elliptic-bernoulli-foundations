/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff content for real exponents

For a real `s` and `δ ∈ (0, ∞]`, `hausdorffPre s δ` is the outer measure
`H^s_δ(A) = inf { ∑ diam(t_n)^s : A ⊆ ⋃ t_n, diam t_n ≤ δ }`, and the **Hausdorff content** is
`hausdorffContent s = H^s_∞` (covers of arbitrary diameter). We use the normalisation `diam^s`, so
`μH[s] = sup_{δ > 0} H^s_δ` is Mathlib's Hausdorff measure (Federer 2.10.1 uses `ω_s 2^{-s} diam^s`;
the constant is irrelevant for null sets and dimension).

## Main results

* `hausdorffContent_eq_zero_iff`: for `0 ≤ s`, `H^s_∞(A) = 0 ↔ μH[s] A = 0`.
* `hausdorffPre_le_hausdorffContent`: if `H^s_∞(A) < δ^s` then `H^s_δ(A) ≤ H^s_∞(A)` (`0 < s`).
* `hausdorffContent_image_le`: Lipschitz images; `hausdorffContent_image_add_smul`:
  `H^s_∞(x + c • A) = ‖c‖^s H^s_∞(A)`; `hausdorffContent_image_isometryEquiv`.
* `dimH_le_of_hausdorffMeasure_eq_zero`, `dimH_le_natCast_of_hausdorffMeasure_eq_zero`: the bridge
  from `μH[s] A = 0` for all `s > t` to `dimH A ≤ t`.
-/

open Set Filter Topology MeasureTheory Metric ENNReal NNReal

@[expose] public noncomputable section

namespace EllipticBernoulli

section Defs

variable {X : Type*} [EMetricSpace X]

/-- The `s`-dimensional Hausdorff premeasure at scale `δ`:
`H^s_δ(A) = inf { ∑ diam(t_n)^s : A ⊆ ⋃ t_n, diam t_n ≤ δ }`. -/
def hausdorffPre (s : ℝ) (δ : ℝ≥0∞) : OuterMeasure X :=
  OuterMeasure.mkMetric'.pre (fun t : Set X ↦ ediam t ^ s) δ

/-- The `s`-dimensional **Hausdorff content** `H^s_∞(A) = inf { ∑ diam(t_n)^s : A ⊆ ⋃ t_n }`. -/
def hausdorffContent (s : ℝ) : OuterMeasure X :=
  hausdorffPre s ⊤

end Defs

variable {X : Type*} [EMetricSpace X] {s : ℝ} {δ δ' : ℝ≥0∞} {A B : Set X}

theorem hausdorffPre_le_ediam_rpow (h : ediam A ≤ δ) : hausdorffPre s δ A ≤ ediam A ^ s :=
  OuterMeasure.mkMetric'.pre_le h

theorem hausdorffContent_le_ediam_rpow (A : Set X) : hausdorffContent s A ≤ ediam A ^ s :=
  hausdorffPre_le_ediam_rpow le_top

/-- `H^s_δ` is antitone in `δ`. -/
theorem hausdorffPre_anti (h : δ ≤ δ') (A : Set X) : hausdorffPre s δ' A ≤ hausdorffPre s δ A :=
  OuterMeasure.mkMetric'.mono_pre _ h A

theorem hausdorffContent_le_hausdorffPre (δ : ℝ≥0∞) (A : Set X) :
    hausdorffContent s A ≤ hausdorffPre s δ A :=
  hausdorffPre_anti le_top A

/-- Hausdorff measure is the supremum of the premeasures `H^s_δ`, `δ > 0`. -/
theorem hausdorffMeasure_eq_iSup_hausdorffPre [MeasurableSpace X] [BorelSpace X] (s : ℝ)
    (A : Set X) : μH[s] A = ⨆ δ > 0, hausdorffPre s δ A := by
  rw [Measure.hausdorffMeasure, ← OuterMeasure.coe_mkMetric]
  simp only [OuterMeasure.mkMetric, OuterMeasure.mkMetric', OuterMeasure.iSup_apply, hausdorffPre]

theorem hausdorffPre_le_hausdorffMeasure [MeasurableSpace X] [BorelSpace X] (hδ : 0 < δ)
    (A : Set X) : hausdorffPre s δ A ≤ μH[s] A := by
  rw [hausdorffMeasure_eq_iSup_hausdorffPre]
  exact le_iSup₂ (f := fun δ (_ : 0 < δ) ↦ hausdorffPre s δ A) δ hδ

theorem hausdorffContent_le_hausdorffMeasure [MeasurableSpace X] [BorelSpace X] (A : Set X) :
    hausdorffContent s A ≤ μH[s] A :=
  (hausdorffContent_le_hausdorffPre 1 A).trans (hausdorffPre_le_hausdorffMeasure one_pos A)

/-- A formula for the Hausdorff content as an infimum over countable covers. -/
theorem hausdorffContent_apply (s : ℝ) (A : Set X) :
    hausdorffContent s A = ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n),
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s := by
  simp [hausdorffContent, hausdorffPre, OuterMeasure.mkMetric'.pre, OuterMeasure.boundedBy_apply,
    extend]

theorem hausdorffContent_le_tsum {t : ℕ → Set X} (ht : A ⊆ ⋃ n, t n) :
    hausdorffContent s A ≤ ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s := by
  rw [hausdorffContent_apply]
  exact iInf₂_le t ht

theorem exists_cover_tsum_lt {c : ℝ≥0∞} (h : hausdorffContent s A < c) :
    ∃ t : ℕ → Set X, A ⊆ ⋃ n, t n ∧ ∑' n, (⨆ _ : (t n).Nonempty, ediam (t n) ^ s) < c := by
  have := (hausdorffContent_apply s A).symm.trans_lt h
  simpa only [iInf_lt_iff, exists_prop] using this

/-- If `H^s_∞(A) < δ^s`, then near-optimal covers consist of sets of diameter `< δ`, so
`H^s_δ(A) ≤ H^s_∞(A)` (and hence equality). -/
theorem hausdorffPre_le_hausdorffContent (hs : 0 < s) (h : hausdorffContent s A < δ ^ s) :
    hausdorffPre s δ A ≤ hausdorffContent s A := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hne : hausdorffContent s A ≠ ⊤ := ne_top_of_lt h
  obtain ⟨t, htA, hsum⟩ := exists_cover_tsum_lt (s := s) (A := A)
    (lt_min (ENNReal.lt_add_right (b := (ε : ℝ≥0∞)) hne (by exact_mod_cast hε.ne')) h)
  have hterm : ∀ n, hausdorffPre s δ (t n) ≤ ⨆ _ : (t n).Nonempty, ediam (t n) ^ s := by
    intro n
    rcases (t n).eq_empty_or_nonempty with he | hne'
    · simp [he]
    · rw [iSup_pos hne']
      refine hausdorffPre_le_ediam_rpow ?_
      have h1 : ediam (t n) ^ s < δ ^ s := by
        have := (le_tsum (fun n ↦ ⨆ _ : (t n).Nonempty, ediam (t n) ^ s) n).trans_lt
          (hsum.trans_le (min_le_right _ _))
        simpa [iSup_pos hne'] using this
      exact ((ENNReal.rpow_lt_rpow_iff hs).1 h1).le
  calc hausdorffPre s δ A ≤ hausdorffPre s δ (⋃ n, t n) := measure_mono htA
    _ ≤ ∑' n, hausdorffPre s δ (t n) := measure_iUnion_le _
    _ ≤ ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s := tsum_le_tsum hterm
    _ ≤ _ := (hsum.trans_le (min_le_left _ _)).le

/-- For `s = 0`, the content of a nonempty set is at least `1`. -/
theorem one_le_hausdorffContent_zero (hA : A.Nonempty) : 1 ≤ hausdorffContent 0 A := by
  rw [hausdorffContent_apply]
  refine le_iInf₂ fun t ht ↦ ?_
  obtain ⟨x, hx⟩ := hA
  obtain ⟨n, hn⟩ := mem_iUnion.1 (ht hx)
  calc (1 : ℝ≥0∞) = ⨆ _ : (t n).Nonempty, ediam (t n) ^ (0 : ℝ) := by
        rw [iSup_pos ⟨x, hn⟩, ENNReal.rpow_zero]
    _ ≤ _ := le_tsum (fun n ↦ ⨆ _ : (t n).Nonempty, ediam (t n) ^ (0 : ℝ)) n

/-- **Null sets.** For `0 ≤ s`, `H^s_∞(A) = 0` iff `μH[s] A = 0`. -/
theorem hausdorffContent_eq_zero_iff [MeasurableSpace X] [BorelSpace X] (hs : 0 ≤ s) :
    hausdorffContent s A = 0 ↔ μH[s] A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm (h ▸ hausdorffContent_le_hausdorffMeasure A) bot_le⟩
  rcases hs.eq_or_lt with rfl | hs
  · rcases A.eq_empty_or_nonempty with rfl | hA
    · exact measure_empty
    · exact absurd h (one_pos.trans_le (one_le_hausdorffContent_zero hA)).ne'
  · rw [hausdorffMeasure_eq_iSup_hausdorffPre]
    refine le_antisymm (iSup₂_le fun δ hδ ↦ ?_) bot_le
    have hδ1 : 0 < min δ 1 := lt_min hδ one_pos
    have hδt : min δ 1 ≠ ⊤ := ne_top_of_le_ne_top one_ne_top (min_le_right _ _)
    calc hausdorffPre s δ A ≤ hausdorffPre s (min δ 1) A := hausdorffPre_anti (min_le_left _ _) A
      _ ≤ hausdorffContent s A :=
        hausdorffPre_le_hausdorffContent hs (h ▸ ENNReal.rpow_pos hδ1 hδt)
      _ = 0 := h

theorem hausdorffMeasure_eq_zero_of_hausdorffContent [MeasurableSpace X] [BorelSpace X]
    (hs : 0 ≤ s) (h : hausdorffContent s A = 0) : μH[s] A = 0 :=
  (hausdorffContent_eq_zero_iff hs).1 h

/-! ### Images, translations and dilations -/

section Image

variable {Y : Type*} [EMetricSpace Y]

/-- Lipschitz images: `H^s_∞(f(A)) ≤ K^s H^s_∞(A)` for `0 ≤ s`. -/
theorem hausdorffContent_image_le {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f) (hs : 0 ≤ s)
    (A : Set X) : hausdorffContent s (f '' A) ≤ (K : ℝ≥0∞) ^ s * hausdorffContent s A := by
  have hcover : ∀ t : ℕ → Set X, A ⊆ ⋃ n, t n → hausdorffContent s (f '' A) ≤
      (K : ℝ≥0∞) ^ s * ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s := by
    intro t ht
    rw [← ENNReal.tsum_mul_left]
    refine (hausdorffContent_le_tsum (t := fun n ↦ f '' t n) ?_).trans
      (tsum_le_tsum fun n ↦ ?_)
    · rw [← image_iUnion]; exact image_mono ht
    · rcases (t n).eq_empty_or_nonempty with he | hne
      · simp [he]
      · rw [iSup_pos (hne.image f), iSup_pos hne, ← ENNReal.mul_rpow_of_nonneg _ _ hs]
        exact ENNReal.rpow_le_rpow (hf.ediam_image_le _) hs
  by_cases hK : (K : ℝ≥0∞) ^ s = 0
  · rcases hs.eq_or_lt with rfl | hs'
    · simp at hK
    have hK0 : K = 0 := by
      by_contra hK0
      exact (ENNReal.rpow_pos (by simpa [pos_iff_ne_zero] using hK0) coe_ne_top).ne' hK
    rw [hK, zero_mul]
    refine (hausdorffContent_le_ediam_rpow (f '' A)).trans ?_
    have : ediam (f '' A) = 0 := le_antisymm ((hf.ediam_image_le A).trans (by simp [hK0])) bot_le
    rw [this, ENNReal.zero_rpow_of_pos hs']
  · rw [hausdorffContent_apply s A, ENNReal.mul_iInf_of_ne hK
      (ENNReal.rpow_ne_top_of_nonneg hs coe_ne_top)]
    refine le_iInf fun t ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hK (ENNReal.rpow_ne_top_of_nonneg hs coe_ne_top)]
    exact le_iInf (hcover t)

/-- Isometric equivalences preserve the Hausdorff content. -/
theorem hausdorffContent_image_isometryEquiv (e : X ≃ᵢ Y) (hs : 0 ≤ s) (A : Set X) :
    hausdorffContent s (e '' A) = hausdorffContent s A := by
  refine le_antisymm ?_ ?_
  · simpa using hausdorffContent_image_le e.isometry.lipschitzWith hs A
  · have := hausdorffContent_image_le e.symm.isometry.lipschitzWith hs (e '' A)
    rwa [show e.symm '' (e '' A) = A from e.toEquiv.symm_image_image A, ENNReal.coe_one,
      ENNReal.one_rpow, one_mul] at this

end Image

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem lipschitzWith_add_smul (x : V) (c : ℝ) : LipschitzWith ‖c‖₊ fun y : V ↦ x + c • y :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    simp [dist_eq_norm, ← smul_sub, norm_smul]

/-- **Scaling and translation.** `H^s_∞(x + c • A) = |c|^s H^s_∞(A)` for `c ≠ 0`, `0 ≤ s`. -/
theorem hausdorffContent_image_add_smul (x : V) {c : ℝ} (hc : c ≠ 0) (hs : 0 ≤ s) (A : Set V) :
    hausdorffContent s ((fun y ↦ x + c • y) '' A) = (‖c‖₊ : ℝ≥0∞) ^ s * hausdorffContent s A := by
  refine le_antisymm (hausdorffContent_image_le (lipschitzWith_add_smul x c) hs A) ?_
  set f : V → V := fun y ↦ x + c • y
  have hg : LipschitzWith ‖c⁻¹‖₊ fun y : V ↦ -(c⁻¹ • x) + c⁻¹ • y := lipschitzWith_add_smul _ _
  have hgf : (fun y : V ↦ -(c⁻¹ • x) + c⁻¹ • y) '' (f '' A) = A := by
    rw [image_image]
    convert image_id A using 2 with y
    simp [f, smul_add, smul_smul, inv_mul_cancel₀ hc]
  have h := hausdorffContent_image_le hg hs (f '' A)
  rw [hgf] at h
  have hc0 : (‖c‖₊ : ℝ≥0∞) ≠ 0 := by simpa using hc
  have hcinv : ((‖c⁻¹‖₊ : ℝ≥0) : ℝ≥0∞) = (‖c‖₊ : ℝ≥0∞)⁻¹ := by
    rw [nnNorm_inv, ENNReal.coe_inv (by simpa using hc)]
  rw [hcinv, ENNReal.inv_rpow] at h
  calc (‖c‖₊ : ℝ≥0∞) ^ s * hausdorffContent s A
      ≤ (‖c‖₊ : ℝ≥0∞) ^ s * (((‖c‖₊ : ℝ≥0∞) ^ s)⁻¹ * hausdorffContent s (f '' A)) := by gcongr
    _ = hausdorffContent s (f '' A) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc0)
        coe_ne_top).ne' (ENNReal.rpow_ne_top_of_nonneg hs coe_ne_top), one_mul]

/-- Dilation by `r > 0` about the origin followed by translation by `x`. -/
theorem hausdorffContent_image_add_smul_of_pos (x : V) {r : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (A : Set V) : hausdorffContent s ((fun y ↦ x + r • y) '' A) =
      ENNReal.ofReal r ^ s * hausdorffContent s A := by
  rw [hausdorffContent_image_add_smul x hr.ne' hs, Real.nnNorm_of_nonneg hr.le,
    ENNReal.ofReal_eq_coe_nnreal hr.le]

/-- Translation invariance. -/
theorem hausdorffContent_image_add (x : V) (hs : 0 ≤ s) (A : Set V) :
    hausdorffContent s ((fun y ↦ x + y) '' A) = hausdorffContent s A := by
  simpa using hausdorffContent_image_add_smul x one_ne_zero hs A

end Normed

/-! ### Hausdorff dimension -/

/-- **Dimension bound.** If `μH[s] A = 0` for every real `s > t`, then `dimH A ≤ t`. -/
theorem dimH_le_of_hausdorffMeasure_eq_zero [MeasurableSpace X] [BorelSpace X] {t : ℝ≥0}
    (h : ∀ s : ℝ, (t : ℝ) < s → μH[s] A = 0) : dimH A ≤ t := by
  refine dimH_le fun d hd ↦ ?_
  by_contra hlt
  have : (t : ℝ) < d := by exact_mod_cast not_le.1 hlt
  exact top_ne_zero (hd.symm.trans (h d this))

/-- The integer form used for dimension reduction: `μH[s] A = 0` for every `s > m` gives
`dimH A ≤ m`. -/
theorem dimH_le_natCast_of_hausdorffMeasure_eq_zero [MeasurableSpace X] [BorelSpace X]
    {m : ℕ} (h : ∀ s : ℝ, (m : ℝ) < s → μH[s] A = 0) : dimH A ≤ (m : ℝ≥0∞) := by
  exact_mod_cast dimH_le_of_hausdorffMeasure_eq_zero (t := (m : ℝ≥0)) (by exact_mod_cast h)

end EllipticBernoulli
