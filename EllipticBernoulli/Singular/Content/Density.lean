/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Singular.Content.Basic

/-!
# Upper density of the Hausdorff content

**Upper density lemma** (Federer 2.10.19(2); Giusti, *Minimal surfaces and functions of bounded
variation*, Prop. 11.3). For `0 < s` and `μH[s]`-almost every `x ∈ A`,
`limsup_{r → 0+} r^{-s} H^s_∞(A ∩ B̄_r(x)) ≥ 1`.

With our normalisation (`H^s_∞` built from `diam^s`) the constant is `1`. Federer builds the content
from `ω_s (diam/2)^s`, which multiplies it by `ω_s 2^{-s}`, and divides by `ω_s r^s`; this turns `1`
into his `2^{-s}`.

## Proof

Fix `c < 1` and let `A_k` be the set of `x ∈ A' ⊆ A` with `H^s_∞(A ∩ B̄_r(x)) ≤ c r^s` for all
`0 < r ≤ ρ = 1/(k+1)`. If a set `t` with `diam t ≤ ρ` meets `A_k` at `z`, then
`t ∩ A_k ⊆ A ∩ B̄_{diam t}(z)`, so `H^s_∞(t ∩ A_k) ≤ c diam(t)^s < ρ^s` and, since near-optimal
covers of a set of small content have small pieces, `H^s_ρ(t ∩ A_k) ≤ c diam(t)^s`. Hence
`c⁻¹ H^s_ρ(· ∩ A_k) ≤ H^s_ρ` (`le_pre`), i.e. `H^s_ρ(B) ≤ c H^s_ρ(B)` for `B ⊆ A_k`. For
`B = A_k ∩ B̄_ρ(y)`, `y ∈ A_k`, the same argument gives `H^s_ρ(B) < ∞`, so `H^s_ρ(B) = 0`, hence
`H^s_∞(B) = 0` and `μH[s] B = 0`. Countably many such balls cover `A_k` (second countability).
-/

open Set Filter Topology MeasureTheory Metric ENNReal NNReal TopologicalSpace

public section

namespace EllipticBernoulli

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] {s : ℝ}

private lemma mul_lt_self_of_lt_one {c a : ℝ≥0∞} (hc : c < 1) (ha0 : a ≠ 0) (ha : a ≠ ⊤) :
    c * a < a := by
  calc c * a < 1 * a := by
        exact (ENNReal.mul_lt_mul_iff_left ha0 ha).2 hc
    _ = a := one_mul a

/-- The core estimate at a fixed scale: on the set `Ak` of points with small content ratio at all
radii `≤ ρ`, `H^s_ρ(B) = 0` for `B = Ak ∩ B̄_ρ(y)`, `y ∈ Ak`. -/
private lemma hausdorffMeasure_eq_zero_of_forall_le_aux (hs : 0 < s) {c : ℝ≥0∞} (hc0 : 0 < c)
    (hc : c < 1) {A Ak : Set X} (hAk : Ak ⊆ A) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ x ∈ Ak, ∀ r, 0 < r → r ≤ ρ →
      hausdorffContent s (A ∩ closedBall x r) ≤ c * ENNReal.ofReal r ^ s) :
    μH[s] Ak = 0 := by
  set δ : ℝ≥0∞ := ENNReal.ofReal ρ with hδdef
  have hδ0 : 0 < δ := ENNReal.ofReal_pos.2 hρ
  have hδtop : δ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hctop : c ≠ ⊤ := ne_top_of_lt hc
  -- Step (b): pieces of diameter `≤ ρ`.
  have hpiece : ∀ t : Set X, ediam t ≤ δ →
      c⁻¹ * hausdorffPre s δ (t ∩ Ak) ≤ ediam t ^ s := by
    intro t ht
    rcases (t ∩ Ak).eq_empty_or_nonempty with he | ⟨z, hzt, hzA⟩
    · simp [he]
    by_cases hD : ediam t = 0
    · have h0 : ediam (t ∩ Ak) = 0 :=
        le_antisymm ((ediam_mono inter_subset_left).trans hD.le) bot_le
      have := hausdorffPre_le_ediam_rpow (s := s) (h0.le.trans hδ0.le)
      rw [h0, ENNReal.zero_rpow_of_pos hs] at this
      rw [nonpos_iff_eq_zero.1 this, mul_zero]
      exact bot_le
    have hDtop : ediam t ≠ ⊤ := ne_top_of_le_ne_top hδtop ht
    set r := (ediam t).toReal with hr
    have hr0 : 0 < r := ENNReal.toReal_pos hD hDtop
    have hrρ : r ≤ ρ := ENNReal.toReal_le_of_le_ofReal hρ.le ht
    have hrD : ENNReal.ofReal r = ediam t := ENNReal.ofReal_toReal hDtop
    have hsub : t ∩ Ak ⊆ A ∩ closedBall z r := by
      intro w ⟨hwt, hwA⟩
      refine ⟨hAk hwA, ?_⟩
      rw [mem_closedBall, dist_edist]
      exact ENNReal.toReal_mono hDtop (edist_le_ediam_of_mem hwt hzt)
    have hcont : hausdorffContent s (t ∩ Ak) ≤ c * ediam t ^ s := by
      rw [← hrD]
      exact (measure_mono hsub).trans (h z hzA r hr0 hrρ)
    have hDs0 : ediam t ^ s ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hD) hDtop).ne'
    have hDstop : ediam t ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs.le hDtop
    have hlt : hausdorffContent s (t ∩ Ak) < δ ^ s :=
      hcont.trans_lt ((mul_lt_self_of_lt_one hc hDs0 hDstop).trans_le
        (ENNReal.rpow_le_rpow ht hs.le))
    calc c⁻¹ * hausdorffPre s δ (t ∩ Ak) ≤ c⁻¹ * (c * ediam t ^ s) := by
          gcongr
          exact (hausdorffPre_le_hausdorffContent hs hlt).trans hcont
      _ = ediam t ^ s := ENNReal.inv_mul_cancel_left hc0.ne' hctop
  -- Step (c): `c⁻¹ H^s_δ(B) ≤ H^s_δ(B)` for `B ⊆ Ak`.
  have hle : c⁻¹ • OuterMeasure.restrict Ak (hausdorffPre s δ) ≤ hausdorffPre (X := X) s δ := by
    refine OuterMeasure.mkMetric'.le_pre.2 fun t ht ↦ ?_
    simpa [OuterMeasure.restrict_apply] using hpiece t ht
  have hB : ∀ B ⊆ Ak, c⁻¹ * hausdorffPre s δ B ≤ hausdorffPre s δ B := by
    intro B hB
    have := hle B
    simpa [OuterMeasure.restrict_apply, inter_eq_left.2 hB] using this
  -- Step (d): balls of radius `ρ` centred in `Ak`.
  have hball : ∀ y ∈ Ak, μH[s] (Ak ∩ closedBall y ρ) = 0 := by
    intro y hy
    set B := Ak ∩ closedBall y ρ
    have hcB : hausdorffContent s B ≤ c * δ ^ s :=
      (measure_mono (inter_subset_inter_left _ hAk)).trans (h y hy ρ hρ le_rfl)
    have hδs0 : δ ^ s ≠ 0 := (ENNReal.rpow_pos hδ0 hδtop).ne'
    have hδstop : δ ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs.le hδtop
    have hlt : hausdorffContent s B < δ ^ s :=
      hcB.trans_lt (mul_lt_self_of_lt_one hc hδs0 hδstop)
    have hpre : hausdorffPre s δ B ≤ hausdorffContent s B := hausdorffPre_le_hausdorffContent hs hlt
    have hfin : hausdorffPre s δ B ≠ ⊤ := ne_top_of_le_ne_top hδstop (hpre.trans hlt.le)
    have hzero : hausdorffPre s δ B = 0 := by
      by_contra hne
      have h1 : 1 * hausdorffPre s δ B < c⁻¹ * hausdorffPre s δ B :=
        (ENNReal.mul_lt_mul_iff_left hne hfin).2 (ENNReal.one_lt_inv.2 hc)
      rw [one_mul] at h1
      exact (hB B inter_subset_left).not_gt h1
    exact hausdorffMeasure_eq_zero_of_hausdorffContent hs.le
      (le_antisymm ((hausdorffContent_le_hausdorffPre δ B).trans hzero.le) bot_le)
  obtain ⟨T, hTA, hTc, hcov⟩ := countable_cover_nhdsWithin (s := Ak)
    (f := fun y ↦ closedBall y ρ) fun y _ ↦ mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds y hρ)
  have hsub : Ak ⊆ ⋃ y ∈ T, Ak ∩ closedBall y ρ := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
    exact mem_iUnion₂.2 ⟨y, hy, hx, hxy⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff hTc).2 fun y hy ↦ hball y (hTA hy))

/-- **Null sets of low upper density.** Let `0 < s`, `c < 1` and `A' ⊆ A`. If every `x ∈ A'`
satisfies `H^s_∞(A ∩ B̄_r(x)) ≤ c r^s` for all small `r > 0`, then `μH[s] A' = 0`. -/
theorem hausdorffMeasure_eq_zero_of_eventually_le (hs : 0 < s) {c : ℝ≥0∞} (hc : c < 1)
    {A A' : Set X} (hA' : A' ⊆ A)
    (h : ∀ x ∈ A', ∀ᶠ r in 𝓝[>] (0 : ℝ),
      hausdorffContent s (A ∩ closedBall x r) ≤ c * ENNReal.ofReal r ^ s) :
    μH[s] A' = 0 := by
  -- Replace `c` by `c' = max c 2⁻¹ ∈ (0, 1)`.
  set c' : ℝ≥0∞ := max c 2⁻¹
  have hc'0 : 0 < c' := lt_max_of_lt_right (by simp)
  have hc'1 : c' < 1 := max_lt hc (ENNReal.inv_lt_one.2 one_lt_two)
  set Ak : ℕ → Set X := fun k ↦ {x ∈ A' | ∀ r : ℝ, 0 < r → r ≤ 1 / (k + 1) →
    hausdorffContent s (A ∩ closedBall x r) ≤ c' * ENNReal.ofReal r ^ s}
  have hcover : A' ⊆ ⋃ k, Ak k := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (h x hx)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine mem_iUnion.2 ⟨k, hx, fun r hr hrk ↦ ?_⟩
    have hmem : r ∈ ball (0 : ℝ) ε ∩ Ioi 0 :=
      ⟨by rw [mem_ball, Real.dist_0_eq_abs, abs_of_pos hr]; linarith, hr⟩
    exact (hball hmem).trans (by gcongr; exact le_max_left _ _)
  refine measure_mono_null hcover (measure_iUnion_null fun k ↦ ?_)
  exact hausdorffMeasure_eq_zero_of_forall_le_aux hs hc'0 hc'1
    (fun x hx ↦ hA' hx.1) (by positivity) fun x hx r hr hrk ↦ hx.2 r hr hrk

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
/-- If the upper density ratio `limsup_{r → 0+} H^s_∞(A ∩ B̄_r(x)) / r^s` is `< c`, then
`H^s_∞(A ∩ B̄_r(x)) ≤ c r^s` for all small `r > 0`. -/
private lemma eventually_le_of_limsup_lt {A : Set X} {x : X} {c : ℝ≥0∞}
    (h : limsup (fun r : ℝ ↦ hausdorffContent s (A ∩ closedBall x r) / ENNReal.ofReal r ^ s)
      (𝓝[>] 0) < c) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      hausdorffContent s (A ∩ closedBall x r) ≤ c * ENNReal.ofReal r ^ s := by
  filter_upwards [eventually_lt_of_limsup_lt h, self_mem_nhdsWithin] with r hr hr0
  have hpos : ENNReal.ofReal r ^ s ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hr0) ENNReal.ofReal_ne_top).ne'
  have htop : ENNReal.ofReal r ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg' (ENNReal.ofReal_pos.2 hr0) ENNReal.ofReal_ne_top
  exact ((ENNReal.div_lt_iff (Or.inl hpos) (Or.inl htop)).1 hr).le

/-- **Upper density lemma** (Federer 2.10.19(2), Giusti Prop. 11.3), almost-everywhere form: for
`0 < s`, the points `x ∈ A` with `limsup_{r → 0+} r^{-s} H^s_∞(A ∩ B̄_r(x)) < 1` form a
`μH[s]`-null set. -/
theorem hausdorffMeasure_setOf_limsup_lt_one (hs : 0 < s) (A : Set X) :
    μH[s] {x ∈ A | limsup (fun r : ℝ ↦
      hausdorffContent s (A ∩ closedBall x r) / ENNReal.ofReal r ^ s) (𝓝[>] 0) < 1} = 0 := by
  set c : ℕ → ℝ≥0∞ := fun n ↦ 1 - (n : ℝ≥0∞)⁻¹
  have hc : ∀ n, c n < 1 := fun n ↦
    ENNReal.sub_lt_self one_ne_top one_ne_zero (by simp)
  have hsub : {x ∈ A | limsup (fun r : ℝ ↦
      hausdorffContent s (A ∩ closedBall x r) / ENNReal.ofReal r ^ s) (𝓝[>] 0) < 1} ⊆
      ⋃ n, {x ∈ A | limsup (fun r : ℝ ↦
        hausdorffContent s (A ∩ closedBall x r) / ENNReal.ofReal r ^ s) (𝓝[>] 0) < c n} := by
    intro x ⟨hxA, hx⟩
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt hx).ne'
    refine mem_iUnion.2 ⟨n, hxA, ?_⟩
    rw [lt_tsub_iff_left] at hn
    rw [lt_tsub_iff_left, add_comm]
    exact hn
  refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
  exact hausdorffMeasure_eq_zero_of_eventually_le hs (hc n) (fun x hx ↦ hx.1)
    fun x hx ↦ eventually_le_of_limsup_lt hx.2

/-- **Upper density lemma**, almost-everywhere form with `∀ᵐ`. -/
theorem ae_one_le_limsup_hausdorffContent (hs : 0 < s) (A : Set X) :
    ∀ᵐ x ∂(μH[s] : Measure X), x ∈ A → 1 ≤ limsup (fun r : ℝ ↦
      hausdorffContent s (A ∩ closedBall x r) / ENNReal.ofReal r ^ s) (𝓝[>] 0) := by
  refine measure_mono_null (fun x hx ↦ ?_) (hausdorffMeasure_setOf_limsup_lt_one hs A)
  have hx' : ¬(x ∈ A → _) := hx
  exact ⟨(Classical.not_imp.1 hx').1, not_le.1 (Classical.not_imp.1 hx').2⟩

/-- **Upper density lemma**, existence form: if `μH[s] A ≠ 0` (`0 < s`), some `x ∈ A` has
`limsup_{r → 0+} r^{-s} H^s_∞(A ∩ B̄_r(x)) ≥ 1`. -/
theorem exists_one_le_limsup_hausdorffContent (hs : 0 < s) {A : Set X} (hA : μH[s] A ≠ 0) :
    ∃ x ∈ A, 1 ≤ limsup (fun r : ℝ ↦
      hausdorffContent s (A ∩ closedBall x r) / ENNReal.ofReal r ^ s) (𝓝[>] 0) := by
  by_contra hne
  push Not at hne
  refine hA (measure_mono_null ?_ (hausdorffMeasure_setOf_limsup_lt_one hs A))
  exact fun x hx ↦ ⟨hx, hne x hx⟩

end EllipticBernoulli
