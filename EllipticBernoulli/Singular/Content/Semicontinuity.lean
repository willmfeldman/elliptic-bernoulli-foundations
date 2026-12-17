/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Singular.Content.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Sequences

/-!
# Upper semicontinuity of the Hausdorff content

* `exists_isOpen_hausdorffContent_le`: `H^s_∞` is outer regular by open sets: every `A` lies in an
  open `U` with `H^s_∞(U) ≤ H^s_∞(A) + ε` (enlarge each set of a near-optimal cover to a small
  open thickening).
* `limsup_hausdorffContent_le`: if every open `U ⊇ K₀` eventually contains `K i`, then
  `limsup H^s_∞(K i) ≤ H^s_∞(K₀)`.
* `eventually_subset_of_kuratowski`: inside a fixed compact set, the Kuratowski upper-limit
  condition (every subsequential limit of points `x_j ∈ K_{φ j}` lies in `K₀`) gives that
  hypothesis; `limsup_hausdorffContent_le_of_kuratowski` combines the two.

This is the upper semicontinuity of `H^s_∞` used in Federer's dimension reduction
(Federer 2.10.19, 2.10.25; Giusti, *Minimal surfaces and functions of bounded variation*, 11.5).
-/

open Set Filter Topology MeasureTheory Metric ENNReal NNReal

public section

namespace EllipticBernoulli

variable {X : Type*} [EMetricSpace X] {s : ℝ}

/-- A small open thickening increases `diam^s` by at most `η`. -/
private lemma exists_thickening_ediam_rpow_le (hs : 0 ≤ s) (t : Set X) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ediam (thickening δ t) ^ s ≤ ediam t ^ s + η := by
  by_cases htop : ediam t ^ s = ⊤
  · exact ⟨1, one_pos, by simp [htop]⟩
  have hcont : Continuous fun x : ℝ≥0 ↦ (ediam t + 2 * (x : ℝ≥0∞)) ^ s :=
    ENNReal.continuous_rpow_const.comp (continuous_const.add
      ((ENNReal.continuous_const_mul (by simp)).comp ENNReal.continuous_coe))
  have h0 : (fun x : ℝ≥0 ↦ (ediam t + 2 * (x : ℝ≥0∞)) ^ s) 0 < ediam t ^ s + η := by
    simpa using ENNReal.lt_add_right htop hη.ne'
  have hev : ∀ᶠ x : ℝ≥0 in 𝓝[>] 0, (ediam t + 2 * ((x : ℝ≥0) : ℝ≥0∞)) ^ s < ediam t ^ s + η :=
    nhdsWithin_le_nhds (hcont.continuousAt.eventually (gt_mem_nhds h0))
  obtain ⟨δ, hδ, hδpos⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨δ, hδpos, (ENNReal.rpow_le_rpow (ediam_thickening_le δ) hs).trans hδ.le⟩

/-- **Outer regularity.** For `0 ≤ s`, every set `A` lies in an open set `U` with
`H^s_∞(U) ≤ H^s_∞(A) + ε`. -/
theorem exists_isOpen_hausdorffContent_le (hs : 0 ≤ s) (A : Set X) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ U, IsOpen U ∧ A ⊆ U ∧ hausdorffContent s U ≤ hausdorffContent s A + ε := by
  by_cases hA : hausdorffContent s A = ⊤
  · exact ⟨univ, isOpen_univ, subset_univ _, by simp [hA]⟩
  have hε2 : ε / 2 ≠ 0 := by simpa using hε.ne'
  obtain ⟨η, hη, hηsum⟩ := ENNReal.exists_pos_sum_of_countable hε2 ℕ
  obtain ⟨t, htA, hsum⟩ := exists_cover_tsum_lt (s := s) (A := A) (ENNReal.lt_add_right hA hε2)
  choose δ hδ hδle using fun n ↦
    exists_thickening_ediam_rpow_le hs (t n) (η := η n) (by exact_mod_cast hη n)
  refine ⟨⋃ n, thickening (δ n) (t n), isOpen_iUnion fun n ↦ isOpen_thickening,
    htA.trans (iUnion_mono fun n ↦ self_subset_thickening (by exact_mod_cast hδ n) _), ?_⟩
  have hterm : ∀ n, hausdorffContent s (thickening (δ n) (t n)) ≤
      (⨆ _ : (t n).Nonempty, ediam (t n) ^ s) + η n := by
    intro n
    rcases (t n).eq_empty_or_nonempty with he | hne
    · simp [he]
    · rw [iSup_pos hne]
      exact (hausdorffContent_le_ediam_rpow _).trans (hδle n)
  calc hausdorffContent s (⋃ n, thickening (δ n) (t n))
      ≤ ∑' n, hausdorffContent s (thickening (δ n) (t n)) := measure_iUnion_le _
    _ ≤ ∑' n, ((⨆ _ : (t n).Nonempty, ediam (t n) ^ s) + η n) := tsum_le_tsum hterm
    _ = (∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s) + ∑' n, (η n : ℝ≥0∞) := tsum_add
    _ ≤ (hausdorffContent s A + ε / 2) + ε / 2 := add_le_add hsum.le hηsum.le
    _ = hausdorffContent s A + ε := by rw [add_assoc, ENNReal.add_halves]

/-- **Upper semicontinuity.** If every open neighbourhood of `K₀` eventually contains `K i`, then
`limsup H^s_∞(K i) ≤ H^s_∞(K₀)`. -/
theorem limsup_hausdorffContent_le {ι : Type*} {l : Filter ι} {K : ι → Set X} {K₀ : Set X}
    (hs : 0 ≤ s) (h : ∀ U, IsOpen U → K₀ ⊆ U → ∀ᶠ i in l, K i ⊆ U) :
    limsup (fun i ↦ hausdorffContent s (K i)) l ≤ hausdorffContent s K₀ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨U, hU, hKU, hUle⟩ :=
    exists_isOpen_hausdorffContent_le hs K₀ (ε := ε) (by exact_mod_cast hε)
  exact limsup_le_of_le (by isBoundedDefault)
    ((h U hU hKU).mono fun i hi ↦ (measure_mono hi).trans hUle)

/-- Inside a fixed compact set `C`, the Kuratowski upper-limit condition (every limit of a
sequence `x_j ∈ K_{φ j}` along a subsequence `φ` lies in `K₀`) implies that every open `U ⊇ K₀`
eventually contains `K k`. -/
theorem eventually_subset_of_kuratowski {K : ℕ → Set X} {K₀ C : Set X} (hC : IsCompact C)
    (hKC : ∀ k, K k ⊆ C)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (x : ℕ → X) (y : X), (∀ j, x j ∈ K (φ j)) →
      Tendsto x atTop (𝓝 y) → y ∈ K₀)
    {U : Set X} (hU : IsOpen U) (hK₀U : K₀ ⊆ U) : ∀ᶠ k in atTop, K k ⊆ U := by
  by_contra hne
  rw [not_eventually] at hne
  obtain ⟨φ, hφ, hφK⟩ := extraction_of_frequently_atTop hne
  have hx : ∀ n, ∃ x, x ∈ K (φ n) ∧ x ∉ U := fun n ↦ not_subset.1 (hφK n)
  choose x hxK hxU using hx
  obtain ⟨y, -, ψ, hψ, hlim⟩ := hC.tendsto_subseq fun n ↦ hKC _ (hxK n)
  have hy : y ∈ K₀ := h (φ ∘ ψ) (hφ.comp hψ) (x ∘ ψ) y (fun j ↦ hxK (ψ j)) hlim
  exact hU.isClosed_compl.mem_of_tendsto hlim (Eventually.of_forall fun j ↦ hxU (ψ j)) (hK₀U hy)

/-- **Upper semicontinuity under Kuratowski upper limits** inside a fixed compact set:
`limsup_k H^s_∞(K k) ≤ H^s_∞(K₀)`. -/
theorem limsup_hausdorffContent_le_of_kuratowski {K : ℕ → Set X} {K₀ C : Set X} (hs : 0 ≤ s)
    (hC : IsCompact C) (hKC : ∀ k, K k ⊆ C)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (x : ℕ → X) (y : X), (∀ j, x j ∈ K (φ j)) →
      Tendsto x atTop (𝓝 y) → y ∈ K₀) :
    limsup (fun k ↦ hausdorffContent s (K k)) atTop ≤ hausdorffContent s K₀ :=
  limsup_hausdorffContent_le hs fun _ hU hK₀U ↦ eventually_subset_of_kuratowski hC hKC h hU hK₀U

end EllipticBernoulli
