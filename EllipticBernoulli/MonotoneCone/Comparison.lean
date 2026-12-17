/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Statements.Variational
import EllipticBernoulli.Sobolev.Closure
import EllipticBernoulli.Sobolev.Compactness
import EllipticBernoulli.Sobolev.Energy
import EllipticBernoulli.Sobolev.SobolevInequality
import EllipticBernoulli.Sobolev.Uniqueness

/-!
# Obstacle problems on bounded sets

The direct method of `Variational/Existence.lean` on a bounded measurable set `B` with
`closure B ⊆ U` in place of a ball (for instance a cylinder):

* `integral_sq_le_of_ae_eq_zero_off`: the Poincaré inequality `∫_B v² ≤ C ∫_B |∇v|²` for
  `v ∈ H¹_loc(U)` vanishing a.e. on `U \ B` (zero extension and the Poincaré inequality on a ball
  containing `closure B`);
* `exists_isObstacleMinimizer_of_isBounded`: for bounded measurable `Q`, `u ∈ H¹_loc(U)` and
  closed constraint sets `K y ∋ u y`, there is an obstacle minimizer of `J_Q(·; B)`
  (`IsObstacleMinimizer U B Q u K`).

The proof is that of `exists_isObstacleMinimizer`; the only changes are that the weak gradients
of admissible functions agree with `∇u` a.e. off `B` by Stampacchia's lemma (instead of
uniqueness on the open set off a closed ball) and the Poincaré inequality above.

This is the existence step for the comparison function of De Silva–Jerison, Step 2a of the proof
of Theorem 1.3, which is obtained here by constrained Dirichlet minimization.

## References

* D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
  (2011), 538–555; arXiv:1009.4694.
* H. W. Alt, L. A. Caffarelli, *Existence and regularity for a minimum problem with free
  boundary*, J. Reine Angew. Math. 325 (1981), 105–144.
-/

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

namespace EllipticBernoulli

variable {d : ℕ}

section Helpers

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]

private theorem eLpNorm_two_le_of_lintegral_le' {μ : Measure X} {f : X → F} {M : ℝ≥0∞}
    (hf : AEStronglyMeasurable f μ) (h : ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ ≤ M) :
    eLpNorm f 2 μ ≤ M ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow (le_trans (le_of_eq ?_) h) (by norm_num)
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), ENNReal.rpow_two]

private theorem eLpNorm_two_le_of_integral_le' {μ : Measure X} {f : X → ℝ} (hf : MemLp f 2 μ)
    {A : ℝ} (h : ∫ x, f x ^ 2 ∂μ ≤ A) : eLpNorm f 2 μ ≤ ENNReal.ofReal (A ^ (1 / 2 : ℝ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [one_div]
  exact Real.rpow_le_rpow (integral_nonneg fun x ↦ sq_nonneg _) h (by norm_num)

private theorem TendstoWeakL2.comp_strictMono' {μ : Measure X} [InnerProductSpace ℝ F]
    {Ω : Set X} {f : ℕ → X → F} {f₀ : X → F} (h : TendstoWeakL2 μ Ω f f₀ atTop) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : TendstoWeakL2 μ Ω (fun n ↦ f (φ n)) f₀ atTop :=
  ⟨fun _ ↦ h.1 _, h.2.1, fun g hg ↦ (h.2.2 g hg).comp hφ.tendsto_atTop⟩

end Helpers

public section

/-- **Gradients off the support.** If `v = 0` a.e. on `U \ B`, a weak gradient of `v` vanishes
a.e. on `U \ B` (Stampacchia's lemma). -/
theorem HasWeakGradient.ae_eq_zero_off {U B : Set (E d)} (hU : IsOpen U) {v : E d → ℝ}
    {G : E d → E d} (hv : HasWeakGradient U v G)
    (h0 : ∀ᵐ y ∂(volume.restrict (U \ B)), v y = 0) :
    ∀ᵐ y ∂(volume.restrict (U \ B)), G y = 0 := by
  have hst := hv.ae_eq_zero_of_eq_zero hU
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hst, h0] with y h1 h2
  exact h1 h2

/-- **Uniqueness of weak gradients off `B`.** If `f = g` a.e. on `U \ B`, their weak gradients
agree a.e. on `U \ B` (Stampacchia's lemma; `B` arbitrary). -/
theorem HasWeakGradient.ae_eq_off {U B : Set (E d)} (hU : IsOpen U) {f g : E d → ℝ}
    {G₁ G₂ : E d → E d} (hf : HasWeakGradient U f G₁) (hg : HasWeakGradient U g G₂)
    (hfg : ∀ᵐ y ∂(volume.restrict (U \ B)), f y = g y) :
    ∀ᵐ y ∂(volume.restrict (U \ B)), G₁ y = G₂ y := by
  have h := (hf.sub hg).ae_eq_zero_off hU (B := B)
    (by filter_upwards [hfg] with y hy; rw [hy, sub_self])
  filter_upwards [h] with y hy using sub_eq_zero.1 hy

/-- **Poincaré inequality on a bounded set.** For `d ≥ 1` and a bounded measurable `B` there is
`C ≥ 0` such that every `v ∈ H¹_loc(U)` (`U` open, `closure B ⊆ U`) with weak gradient `G` that
vanishes a.e. on `U \ B` satisfies `∫_B v² ≤ C ∫_B |G|²`. -/
theorem integral_sq_le_of_ae_eq_zero_off (hd : 1 ≤ d) {B : Set (E d)} (hBm : MeasurableSet B)
    (hBb : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set (E d)) (v : E d → ℝ) (G : E d → E d), IsOpen U →
      closure B ⊆ U → MemH1Loc U v G → (∀ᵐ y ∂(volume.restrict (U \ B)), v y = 0) →
      ∫ y in B, v y ^ 2 ≤ C * ∫ y in B, ‖G y‖ ^ 2 := by
  obtain ⟨CP, hCP, hP⟩ := integral_sq_le_of_ae_eq_zero_off_ball hd
  obtain ⟨R, hRpos, hRB⟩ : ∃ R > 0, closure B ⊆ ball (0 : E d) R := by
    obtain ⟨R, hR⟩ := hBb.closure.subset_ball (0 : E d)
    exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left _ _))⟩
  refine ⟨CP * R ^ 2, by positivity, fun U v G hU hBU hv h0 ↦ ?_⟩
  set K := closure B with hKdef
  have hK : IsCompact K := hBb.isCompact_closure
  have hBK : B ⊆ K := subset_closure
  have hG0 := hv.1.ae_eq_zero_off hU h0
  have h0K : ∀ᵐ y ∂(volume.restrict (U \ K)), v y = 0 :=
    ae_restrict_of_ae_restrict_of_subset (sdiff_subset_sdiff_right hBK) h0
  have hext := hv.1.univ_of_ae_eq_zero hU hK hBU h0K
  rw [ae_restrict_iff' (hU.measurableSet.diff hBm)] at h0 hG0
  have hgU : U.indicator v =ᵐ[volume] B.indicator v := by
    filter_upwards [h0] with x hx
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem (hBU (hBK hxB)), indicator_of_mem hxB]
    · by_cases hxU : x ∈ U
      · rw [indicator_of_mem hxU, indicator_of_notMem hxB, hx ⟨hxU, hxB⟩]
      · rw [indicator_of_notMem hxU, indicator_of_notMem hxB]
  have hGU : U.indicator G =ᵐ[volume] B.indicator G := by
    filter_upwards [hG0] with x hx
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem (hBU (hBK hxB)), indicator_of_mem hxB]
    · by_cases hxU : x ∈ U
      · rw [indicator_of_mem hxU, indicator_of_notMem hxB, hx ⟨hxU, hxB⟩]
      · rw [indicator_of_notMem hxU, indicator_of_notMem hxB]
  have hvK := hv.2 K hBU hK
  have hvB : MemLp v 2 (volume.restrict B) := hvK.1.mono_measure (Measure.restrict_mono hBK le_rfl)
  have hGB : MemLp G 2 (volume.restrict B) := hvK.2.mono_measure (Measure.restrict_mono hBK le_rfl)
  have hgL : MemLp (U.indicator v) 2 volume :=
    ((memLp_indicator_iff_restrict hBm.nullMeasurableSet).2 hvB).ae_eq hgU.symm
  have hΓL : MemLp (U.indicator G) 2 volume :=
    ((memLp_indicator_iff_restrict hBm.nullMeasurableSet).2 hGB).ae_eq hGU.symm
  have hH : MemH1Loc univ (U.indicator v) (U.indicator G) :=
    ⟨hext, fun K' _ _ ↦ ⟨hgL.restrict K', hΓL.restrict K'⟩⟩
  have hoff : ∀ᵐ y ∂(volume.restrict (univ \ ball (0 : E d) R)), U.indicator v y = 0 := by
    rw [ae_restrict_iff' (MeasurableSet.univ.diff measurableSet_ball)]
    filter_upwards [hgU] with y hy hyb
    rw [hy, indicator_of_notMem fun h ↦ hyb.2 (hRB (hBK h))]
  have key := hP univ (U.indicator v) (U.indicator G) 0 R isOpen_univ hH hRpos (subset_univ _) hoff
  have hBb' : B ⊆ ball (0 : E d) R := hBK.trans hRB
  have e1 : ∫ y in ball (0 : E d) R, U.indicator v y ^ 2 = ∫ y in B, v y ^ 2 := by
    rw [setIntegral_congr_ae₀ measurableSet_ball.nullMeasurableSet 
      (g := B.indicator fun y ↦ v y ^ 2)
      (by filter_upwards [hgU] with y hy _; rw [hy]; by_cases h : y ∈ B <;> simp [h]),
      setIntegral_indicator hBm, inter_eq_right.2 hBb']
  have e2 : ∫ y in ball (0 : E d) R, ‖U.indicator G y‖ ^ 2 = ∫ y in B, ‖G y‖ ^ 2 := by
    rw [setIntegral_congr_ae₀ measurableSet_ball.nullMeasurableSet
      (g := B.indicator fun y ↦ ‖G y‖ ^ 2)
      (by filter_upwards [hGU] with y hy _; rw [hy]; by_cases h : y ∈ B <;> simp [h]),
      setIntegral_indicator hBm, inter_eq_right.2 hBb']
  rw [e1, e2] at key
  linarith

/-- **Uniform local `L²` bounds for admissible sequences** on a bounded `B`. -/
private theorem bdd_of_admissible' (hd : 1 ≤ d) {U : Set (E d)} (hU : IsOpen U) {u : E d → ℝ}
    {Gu : E d → E d} (hu : MemH1Loc U u Gu) {B : Set (E d)} (hBm : MeasurableSet B)
    (hBb : Bornology.IsBounded B) (hBU : closure B ⊆ U) {v : ℕ → E d → ℝ} {G : ℕ → E d → E d}
    (hv : ∀ k, MemH1Loc U (v k) (G k))
    (hvu : ∀ k, ∀ᵐ y ∂(volume.restrict (U \ B)), v k y = u y) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (hGM : ∀ k, ∫⁻ x in B, ENNReal.ofReal (‖G k x‖ ^ 2) ≤ M) :
    ∀ K ⊆ U, IsCompact K → ∃ C : ℝ, ∀ n, eLpNorm (v n) 2 (volume.restrict K) ≤ ENNReal.ofReal C ∧
      eLpNorm (G n) 2 (volume.restrict K) ≤ ENNReal.ofReal C := by
  have hBK : volume.restrict B ≤ volume.restrict (closure B) :=
    Measure.restrict_mono subset_closure le_rfl
  have hKc : IsCompact (closure B) := hBb.isCompact_closure
  have hcb := hu.2 _ hBU hKc
  have hvcb : ∀ k, MemLp (v k) 2 (volume.restrict (closure B)) ∧
      MemLp (G k) 2 (volume.restrict (closure B)) := fun k ↦ (hv k).2 _ hBU hKc
  have hGu : ∀ k, ∀ᵐ y ∂(volume.restrict (U \ B)), G k y = Gu y :=
    fun k ↦ (hv k).1.ae_eq_off hU hu.1 (hvu k)
  set A : ℝ≥0∞ := M ^ (1 / 2 : ℝ) with hAdef
  have hAtop : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM
  have hGB : ∀ k, eLpNorm (G k) 2 (volume.restrict B) ≤ A :=
    fun k ↦ eLpNorm_two_le_of_lintegral_le'
      ((hvcb k).2.mono_measure hBK).aestronglyMeasurable (hGM k)
  have hGuB : MemLp Gu 2 (volume.restrict B) := hcb.2.mono_measure hBK
  set A' : ℝ := (A + eLpNorm Gu 2 (volume.restrict B)).toReal with hA'def
  have hGdiff : ∀ k, eLpNorm (G k - Gu) 2 (volume.restrict B) ≤ ENNReal.ofReal A' := by
    intro k
    rw [hA'def, ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨hAtop, hGuB.ne⟩)]
    refine (eLpNorm_sub_le (by norm_num)).trans ?_
    gcongr
    exact hGB k
  obtain ⟨CP, hCP, hP⟩ := integral_sq_le_of_ae_eq_zero_off hd hBm hBb
  set A'' : ℝ := CP * max A' 0 ^ 2 with hA''def
  have hvB : ∀ k, eLpNorm (v k - u) 2 (volume.restrict B) ≤ ENNReal.ofReal (A'' ^ (1 / 2 : ℝ)) := by
    intro k
    have hmem : MemLp (v k - u) 2 (volume.restrict B) :=
      ((hvcb k).1.sub hcb.1).mono_measure hBK
    refine eLpNorm_two_le_of_integral_le' hmem ?_
    have h0 : ∀ᵐ y ∂(volume.restrict (U \ B)), (v k - u) y = 0 := by
      filter_upwards [hvu k] with y hy
      simp [hy]
    refine (hP U (v k - u) (G k - Gu) hU hBU ((hv k).sub hu) h0).trans ?_
    rw [hA''def]
    have hGm : MemLp (G k - Gu) 2 (volume.restrict B) :=
      ((hvcb k).2.mono_measure hBK).sub hGuB
    have := integral_norm_sq_le_of_eLpNorm_le hGm (hGdiff k)
    gcongr
  intro K hKU hK
  have hdecv : ∀ k, v k =ᵐ[volume.restrict K] B.indicator (v k - u) + u := by
    intro k
    have h1 : ∀ᵐ y ∂volume, y ∈ U \ B → v k y = u y :=
      (ae_restrict_iff' (hU.measurableSet.diff hBm)).1 (hvu k)
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem hK.measurableSet] with y hy hyK
    by_cases hyB : y ∈ B
    · simp [indicator_of_mem hyB]
    · simp [indicator_of_notMem hyB, hy ⟨hKU hyK, hyB⟩]
  have hdecG : ∀ k, G k =ᵐ[volume.restrict K] B.indicator (G k) + Bᶜ.indicator Gu := by
    intro k
    have h1 : ∀ᵐ y ∂volume, y ∈ U \ B → G k y = Gu y :=
      (ae_restrict_iff' (hU.measurableSet.diff hBm)).1 (hGu k)
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem hK.measurableSet] with y hy hyK
    by_cases hyB : y ∈ B
    · simp [hyB]
    · simp [hyB, hy ⟨hKU hyK, hyB⟩]
  have huK := hu.2 K hKU hK
  set Cv : ℝ≥0∞ := ENNReal.ofReal (A'' ^ (1 / 2 : ℝ)) + eLpNorm u 2 (volume.restrict K)
  set CG : ℝ≥0∞ := A + eLpNorm Gu 2 (volume.restrict K)
  have hCv : Cv ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, huK.1.ne⟩
  have hCG : CG ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hAtop, huK.2.ne⟩
  refine ⟨max Cv.toReal CG.toReal, fun n ↦ ⟨?_, ?_⟩⟩
  · rw [eLpNorm_congr_ae (hdecv n)]
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    refine le_trans ?_ ((ENNReal.ofReal_toReal hCv).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    refine add_le_add ?_ le_rfl
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hBm.nullMeasurableSet]
    exact hvB n
  · rw [eLpNorm_congr_ae (hdecG n)]
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    refine le_trans ?_ ((ENNReal.ofReal_toReal hCG).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    refine add_le_add ?_ ?_
    · refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hBm.nullMeasurableSet]
      exact hGB n
    · exact eLpNorm_indicator_le _ hBm.compl.nullMeasurableSet

/-- **Existence for the obstacle problem on a bounded set** (direct method; Alt–Caffarelli, §1).
For `1 ≤ d`, bounded measurable `Q`, `u ∈ H¹_loc(U)`, a bounded measurable `B` with
`closure B ⊆ U` and closed constraint sets `K y ∋ u y` (`y ∈ U`), there is an obstacle minimizer of
`J_Q(·; B)`, a good representative equal to `u` on `U \ B` and with values in `K y` pointwise. -/
theorem exists_isObstacleMinimizer_of_isBounded (hd : 1 ≤ d) {U : Set (E d)}
    {Q u : E d → ℝ} {Gu : E d → E d} {K : E d → Set ℝ} {B : Set (E d)} (hU : IsOpen U)
    (hQb : ∃ C, ∀ x ∈ U, |Q x| ≤ C) (hQm : Measurable Q) (hu : MemH1Loc U u Gu)
    (hBm : MeasurableSet B) (hBb : Bornology.IsBounded B) (hBU : closure B ⊆ U)
    (hK : ∀ y, IsClosed (K y)) (huK : ∀ y ∈ U, u y ∈ K y) :
    ∃ (w : E d → ℝ) (Gw : E d → E d), IsObstacleMinimizer U B Q u K w Gw := by
  classical
  have hcbc : IsCompact (closure B) := hBb.isCompact_closure
  have hBK : volume.restrict B ≤ volume.restrict (closure B) :=
    Measure.restrict_mono subset_closure le_rfl
  let Adm : (E d → ℝ) × (E d → E d) → Prop := fun p ↦ MemH1Loc U p.1 p.2 ∧
    (∀ᵐ y ∂(volume.restrict (U \ B)), p.1 y = u y) ∧ (∀ᵐ y ∂(volume.restrict U), p.1 y ∈ K y)
  set m : ℝ≥0∞ := ⨅ p : {p // Adm p}, energyJ B Q p.1.1 p.1.2 with hmdef
  have hm_le : ∀ v Gv, Adm (v, Gv) → m ≤ energyJ B Q v Gv :=
    fun v Gv h ↦ iInf_le_of_le ⟨(v, Gv), h⟩ le_rfl
  have huAdm : Adm (u, Gu) :=
    ⟨hu, ae_of_all _ fun _ ↦ rfl, (ae_restrict_iff' hU.measurableSet).2 (ae_of_all _ huK)⟩
  obtain ⟨CQ, hCQ⟩ := hQb
  have hJu : energyJ B Q u Gu < ⊤ :=
    energyJ_lt_top hu hcbc hBU (fun x hx ↦ hCQ x (hBU (subset_closure hx)))
  have hmtop : m ≠ ⊤ := ((hm_le u Gu huAdm).trans_lt hJu).ne
  have hseq : ∀ k : ℕ, ∃ p : {p // Adm p},
      energyJ B Q p.1.1 p.1.2 < m + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    fun k ↦ iInf_lt_iff.1 (ENNReal.lt_add_right hmtop (ENNReal.inv_ne_zero.2
      (ENNReal.natCast_ne_top _)))
  choose p hp using hseq
  set v : ℕ → E d → ℝ := fun k ↦ (p k).1.1 with hvdef
  set G : ℕ → E d → E d := fun k ↦ (p k).1.2 with hGdef
  have hvAdm : ∀ k, Adm (v k, G k) := fun k ↦ (p k).2
  have hJtend : Tendsto (fun k ↦ energyJ B Q (v k) (G k)) atTop (𝓝 m) := by
    have h2 : Tendsto (fun k : ℕ ↦ m + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 m) := by
      simpa using tendsto_const_nhds.add
        (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun k ↦ hm_le _ _ (hvAdm k)) (fun k ↦ (hp k).le)
  set M : ℝ≥0∞ := energyJ B Q u Gu + 1 with hMdef
  have hMtop : M ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hJu.ne, ENNReal.one_ne_top⟩
  have hGM : ∀ k, ∫⁻ x in B, ENNReal.ofReal (‖G k x‖ ^ 2) ≤ M := by
    intro k
    calc ∫⁻ x in B, ENNReal.ofReal (‖G k x‖ ^ 2) ≤ energyJ B Q (v k) (G k) := by
          refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
          have : 0 ≤ Q x ^ 2 * (posSet (v k) B).indicator 1 x :=
            mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          linarith
      _ ≤ m + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := (hp k).le
      _ ≤ M := add_le_add (hm_le u Gu huAdm)
          (ENNReal.inv_le_one.2 (Nat.one_le_cast.2 (Nat.succ_pos k)))
  have hbdd := bdd_of_admissible' hd hU hu hBm hBb hBU (fun k ↦ (hvAdm k).1)
    (fun k ↦ (hvAdm k).2.1) hMtop hGM
  obtain ⟨φ₁, hφ₁, G₀, hG₀⟩ := exists_tendstoWeakL2Loc_subseq hU G
    (fun n K' hK'U hK' ↦ ((hvAdm n).1.2 K' hK'U hK').2)
    (fun K' hK'U hK' ↦ let ⟨C, hC⟩ := hbdd K' hK'U hK'; ⟨C, fun n ↦ (hC n).2⟩)
  obtain ⟨φ₂, hφ₂, w₀, hw₀m, hw₀⟩ := exists_tendstoLpLoc_subseq_of_H1Loc hU
    (fun n ↦ v (φ₁ n)) (fun n ↦ G (φ₁ n)) (fun n ↦ (hvAdm _).1)
    (fun K' hK'U hK' ↦ let ⟨C, hC⟩ := hbdd K' hK'U hK'; ⟨C, fun n ↦ hC (φ₁ n)⟩)
  obtain ⟨φ₃, hφ₃, hae⟩ := hw₀.exists_subseq_ae_tendsto hBU hcbc
    (fun k ↦ ((hvAdm _).1.2 _ hBU hcbc).1.aestronglyMeasurable) hw₀m.aestronglyMeasurable
  set ψ : ℕ → ℕ := fun n ↦ φ₁ (φ₂ (φ₃ n)) with hψdef
  have hψ : StrictMono ψ := hφ₁.comp (hφ₂.comp hφ₃)
  have hGψ : ∀ K' ⊆ U, IsCompact K' → TendstoWeakL2 volume K' (fun n ↦ G (ψ n)) G₀ atTop :=
    fun K' hK'U hK' ↦ (hG₀ K' hK'U hK').comp_strictMono' (hφ₂.comp hφ₃)
  have hw₀K : ∀ᵐ y ∂(volume.restrict (closure B)), w₀ y ∈ K y := by
    have hvK : ∀ᵐ y ∂(volume.restrict (closure B)), ∀ k, v k y ∈ K y :=
      ae_all_iff.2 fun k ↦ ae_restrict_of_ae_restrict_of_subset hBU (hvAdm k).2.2
    filter_upwards [hae, hvK] with y hy hyK
    exact (hK y).mem_of_tendsto hy (Eventually.of_forall fun i ↦ hyK _)
  have hw₀K' : ∀ᵐ y ∂volume, y ∈ B → w₀ y ∈ K y :=
    (ae_restrict_iff' hBm).1 (ae_restrict_of_ae_restrict_of_subset subset_closure hw₀K)
  set w : E d → ℝ := fun y ↦ if y ∈ B ∧ w₀ y ∈ K y then w₀ y else u y with hwdef
  have hwB : ∀ᵐ y ∂volume, y ∈ B → w y = w₀ y := by
    filter_upwards [hw₀K'] with y hy hyB
    simp [hwdef, hyB, hy hyB]
  have hwoff : ∀ y ∈ U \ B, w y = u y := fun y hy ↦ by simp [hwdef, hy.2]
  have hwK : ∀ y ∈ U, w y ∈ K y := by
    intro y hy
    by_cases h : y ∈ B ∧ w₀ y ∈ K y
    · simp only [hwdef, ite_eq_left h]; exact h.2
    · simp only [hwdef, ite_eq_right h]; exact huK y hy
  have hwm : AEStronglyMeasurable w (volume.restrict U) := by
    have hpw : AEStronglyMeasurable (B.piecewise w₀ u) (volume.restrict U) :=
      AEStronglyMeasurable.piecewise hBm.nullMeasurableSet hw₀m.aestronglyMeasurable.restrict
        hu.1.1.aestronglyMeasurable.restrict
    refine hpw.congr ?_
    filter_upwards [ae_restrict_of_ae hwB] with y hy
    by_cases hyB : y ∈ B
    · rw [piecewise_eq_of_mem _ _ _ hyB, hy hyB]
    · rw [piecewise_eq_of_notMem _ _ _ hyB]; simp [hwdef, hyB]
  have hvw : TendstoLpLoc 2 volume U (fun n ↦ v (ψ n)) w atTop := by
    intro K' hK'U hK'
    have h0 := (hw₀ K' hK'U hK').comp hφ₃.tendsto_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
      fun n ↦ eLpNorm_mono_ae (((hvAdm (ψ n)).1.2 K' hK'U hK').1.aestronglyMeasurable.sub
        (hwm.mono_measure (Measure.restrict_mono hK'U le_rfl))) ?_
    have h1 : ∀ᵐ y ∂volume, y ∈ U \ B → v (ψ n) y = u y :=
      (ae_restrict_iff' (hU.measurableSet.diff hBm)).1 (hvAdm _).2.1
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae hwB,
      ae_restrict_mem hK'.measurableSet] with y hy1 hy2 hyK
    by_cases hyB : y ∈ B
    · simp [hψdef, hy2 hyB]
    · simp [hy1 ⟨hK'U hyK, hyB⟩, hwoff y ⟨hK'U hyK, hyB⟩]
  have hwg : HasWeakGradient U w G₀ :=
    HasWeakGradient.of_tendsto hU (fun k ↦ (hvAdm (ψ k)).1.1) hwm hvw hGψ
  have hwH : MemH1Loc U w G₀ := by
    refine ⟨hwg, fun K' hK'U hK' ↦ ⟨?_, (hGψ K' hK'U hK').2.1⟩⟩
    obtain ⟨n, hn⟩ := ((hvw K' hK'U hK').eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
    have hvn := ((hvAdm (ψ n)).1.2 K' hK'U hK').1
    have hdiff : MemLp (v (ψ n) - w) 2 (volume.restrict K') := hn
    simpa using hvn.sub hdiff
  have hlsc : energyJ B Q w G₀ ≤ m := by
    have h := energyJ_le_liminf hBm hQm.aemeasurable (v := fun k ↦ v (ψ k)) (v₀ := w)
      (fun k ↦ ((hvAdm _).1.2 _ hBU hcbc).1.aestronglyMeasurable.aemeasurable.mono_measure hBK) ?_
      ((hGψ _ hBU hcbc).mono_set hBm subset_closure)
    · have h2 : Tendsto (fun k ↦ energyJ B Q (v (ψ k)) (G (ψ k))) atTop (𝓝 m) :=
        hJtend.comp hψ.tendsto_atTop
      rwa [h2.liminf_eq] at h
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset subset_closure hae,
        ae_restrict_of_ae hwB, ae_restrict_mem hBm] with y hy1 hy2 hyB
      rw [hy2 hyB]
      exact hy1
  exact ⟨w, G₀, hwH, hwoff, hwK, fun v' Gv' hv' hbd hKv' ↦
    hlsc.trans (hm_le v' Gv' ⟨hv', hbd, hKv'⟩)⟩

end

end EllipticBernoulli
