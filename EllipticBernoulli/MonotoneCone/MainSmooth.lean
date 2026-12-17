/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.MonotoneCone.MainLocal
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import EllipticBernoulli.MonotoneCone.LipschitzCone
import EllipticBernoulli.MonotoneCone.Toolkit
import EllipticBernoulli.Singular.Compactness.Homogeneity
import EllipticBernoulli.Singular.Compactness.Blowup
import EllipticBernoulli.Hodograph.Chart
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Smoothness of monotone free-boundary graphs

Let `u` be a local minimizer in `C_L = cylinder e 1 L`, non-decreasing along `e`, whose positive
phase is the strict supergraph of a continuous function `φ` constant along `e` with
`|φ| ≤ L - ε`, so that the free boundary is the graph of `φ`.

* `contDiffAt_of_graph`: `φ` is `C^∞` at every point of `C_L`.

## Proof

At a graph point `p`, `φ` is Lipschitz near `p` (`exists_lipschitzOnWith_local`). A homogeneous
blow-up `u₀` of `u` at `p` is therefore monotone along `e`, and its positive phase is invariant
under the cone `Γ = {a : M |a'| < a · e}` (positivity passes to the limit through interior
non-degeneracy, `exists_mul_le_of_ball_subset_posSet`). So `u₀ = (x · ν)₊` with `e · ν > 0`
(`exists_flat_inner_pos`), and the flat-chart theorem (`flat_chart`) gives a smooth `F` near `p`
with `u = max(F, 0)`. Comparing blow-ups along `e` gives `∂_e F(p) = e · ν > 0`, and the implicit
function theorem writes `{F = 0}` as a smooth graph over `e⊥` near `p`, which is the graph of `φ`.

This is the regularity part of De Silva–Jerison (2011), Theorem 1.1 (there: Lipschitz free
boundaries are `C^{1,α}` by L. Caffarelli, *A Harnack inequality approach to the regularity of free
boundaries. Part I*, Rev. Mat. Iberoam. 3 (1987), and then smooth by D. Kinderlehrer,
L. Nirenberg, *Regularity in free boundary problems*, Ann. Sc. Norm. Sup. Pisa 4 (1977)).

## References

* D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
  (2011), no. 4, 538–555.
-/

open Set Filter Topology Metric InnerProductSpace
open scoped ContDiff

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- A free-boundary point inside a chart `u = max(F, 0)` is a zero of `F`. -/
theorem eq_zero_of_mem_freeBoundary_of_chart {C B : Set (E d)} (hC : IsOpen C) (hB : IsOpen B)
    {u F : E d → ℝ} (hFc : ContinuousOn F B) (huF : ∀ x ∈ B, u x = max (F x) 0) {w : E d}
    (hwB : w ∈ B) (hw : w ∈ freeBoundary u C) : F w = 0 := by
  have hFw : ContinuousAt F w := hFc.continuousAt (hB.mem_nhds hwB)
  rcases lt_trichotomy (F w) 0 with h | h | h
  · exfalso
    have hW : ∀ᶠ y in 𝓝 w, y ∈ B ∧ F y < 0 :=
      (show ∀ᶠ y in 𝓝 w, y ∈ B from hB.mem_nhds hwB).and (hFw.eventually (gt_mem_nhds h))
    obtain ⟨y, hy, hyp⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hw.1) _ hW
    have := hyp.2
    rw [huF y hy.1, max_eq_right hy.2.le] at this
    exact lt_irrefl _ this
  · exact h
  · exfalso
    have hW : ∀ᶠ y in 𝓝 w, (y ∈ B ∧ y ∈ C) ∧ 0 < F y :=
      ((show ∀ᶠ y in 𝓝 w, y ∈ B from hB.mem_nhds hwB).and
        (show ∀ᶠ y in 𝓝 w, y ∈ C from hC.mem_nhds hw.2)).and (hFw.eventually (lt_mem_nhds h))
    apply hw.1.2
    refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset hW fun y hy ↦ ⟨hy.1.2, ?_⟩)
    rw [huF y hy.1.1, max_eq_left hy.2.le]
    exact hy.2

/-- **Smoothness of the graph** at a free-boundary point (De Silva–Jerison (2011), Theorem 1.1,
regularity part). -/
theorem contDiffAt_of_graph (hd : 2 ≤ d) {L ε : ℝ} (hε : 0 < ε) (hεL : ε < L) {u : E d → ℝ}
    {e : E d} {φ : E d → ℝ} (he : ‖e‖ = 1) (hu : ContinuousOn u (cylinder e 1 L))
    (hnn : ∀ x ∈ cylinder e 1 L, 0 ≤ u x)
    (hmin : IsLocalEnergyMinimizer (cylinder e 1 L) (fun _ ↦ 1) u)
    (hmono : ∀ x ∈ cylinder e 1 L, ∀ t : ℝ, 0 ≤ t → x + t • e ∈ cylinder e 1 L →
      u x ≤ u (x + t • e))
    (hφc : ContinuousOn φ (cylinder e 1 L)) (hφe : ∀ x (t : ℝ), φ (x + t • e) = φ x)
    (hφL : ∀ x ∈ cylinder e 1 L, |φ x| ≤ L - ε)
    (hFB : freeBoundary u (cylinder e 1 L) = {x ∈ cylinder e 1 L | inner ℝ x e = φ x})
    (hposset : {x ∈ cylinder e 1 L | 0 < u x} = {x ∈ cylinder e 1 L | φ x < inner ℝ x e})
    {p : E d} (hp : p ∈ cylinder e 1 L) (hpφ : inner ℝ p e = φ p) : ContDiffAt ℝ ∞ φ p := by
  set CL := cylinder e 1 L with hCL
  have hCo : IsOpen CL := isOpen_cylinder e 1 L
  have hpos := pos_iff_of_setOf_eq hposset
  have hpFB : p ∈ freeBoundary u CL := by rw [hFB]; exact ⟨hp, hpφ⟩
  /- Step 1: `φ` is `M`-Lipschitz on a neighbourhood `N` of `p`. -/
  set c := p - inner ℝ p e • e with hcdef
  have hc : inner ℝ c e = 0 := by
    rw [hcdef, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
  have hc1 : ‖c‖ < 1 := hp.1
  set s := min ε (1 - ‖c‖) / 2 with hsdef
  have hs : 0 < s := by have := lt_min hε (sub_pos.2 hc1); positivity
  have hsε : s ≤ ε := by have := min_le_left ε (1 - ‖c‖); rw [hsdef]; linarith
  have hsL : 2 * s ≤ L := by have := min_le_left ε (1 - ‖c‖); rw [hsdef]; linarith
  have hcs : ‖c‖ + s ≤ 1 := by have := min_le_right ε (1 - ‖c‖); rw [hsdef]; linarith
  obtain ⟨M, hM, hlipM⟩ := exists_lipschitzOnWith_local hd hs hsε hsL (L := L)
  set N := {z : E d | ‖z - inner ℝ z e • e - c‖ < s / 2 ∧ |inner ℝ z e| < L} with hN
  have hlip : LipschitzOnWith (Real.toNNReal M) φ N :=
    hlipM he hu hnn hmin hmono hφc hφe hφL hposset hc hcs
  have hNC : N ⊆ CL := by
    intro z hz
    refine ⟨?_, hz.2⟩
    have := norm_sub_le_norm_sub_add_norm_sub (z - inner ℝ z e • e) c 0
    simp only [sub_zero] at this
    linarith [hz.1]
  set η := min (s / 2) (L - |inner ℝ p e|) with hηdef
  have hη : 0 < η := lt_min (by positivity) (sub_pos.2 hp.2)
  have hballN : ball p η ⊆ N := by
    intro z hz
    rw [mem_ball] at hz
    refine ⟨?_, ?_⟩
    · have := norm_sub_inner_smul_sub_le he z p
      rw [← hcdef] at this
      linarith [min_le_left (s / 2) (L - |inner ℝ p e|)]
    · have h1 := abs_inner_sub_le he z p
      have h2 : |inner ℝ z e| ≤ |inner ℝ p e| + |inner ℝ z e - inner ℝ p e| := by
        have := abs_add_le (inner ℝ p e) (inner ℝ z e - inner ℝ p e)
        rwa [add_sub_cancel] at this
      linarith [min_le_right (s / 2) (L - |inner ℝ p e|)]
  have hsmall : ∀ {ρ R : ℝ} {y : E d}, 0 ≤ ρ → ‖y‖ ≤ R → ρ * R < η → p + ρ • y ∈ N := by
    intro ρ R y hρ hy hρR
    refine hballN ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ]
    nlinarith
  /- Step 2: a homogeneous blow-up at `p`. -/
  set r : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) with hrdef
  have hr : ∀ k, 0 < r k := fun k ↦ by positivity
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨σ, hσ, u₀, K, hK, hconv, hmin₀, hnn₀, -, hfb₀, hhom₀⟩ :=
    exists_blowup_limit_homogeneous hd hCo hu hnn hmin hpFB hr hr0
  set ρ : ℕ → ℝ := fun k ↦ r (σ k) with hρdef
  have hρ : ∀ k, 0 < ρ k := fun k ↦ hr _
  have hρ0 : Tendsto ρ atTop (𝓝 0) := hr0.comp hσ.tendsto_atTop
  have hu₀c : Continuous u₀ := hK.continuous
  have hpt : ∀ x, Tendsto (fun k ↦ blowup u p (ρ k) x) atTop (𝓝 (u₀ x)) := fun x ↦
    (hconv.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)
  have hev : ∀ R : ℝ, 0 < R → ∀ᶠ k in atTop, ρ k * R < η := by
    intro R hR
    filter_upwards [hρ0.eventually (gt_mem_nhds (div_pos hη hR))] with k hk
    rwa [lt_div_iff₀ hR] at hk
  /- Step 3: the blow-up is a Lipschitz cone. -/
  set Γ := {a : E d | M * ‖a - inner ℝ a e • e‖ < inner ℝ a e} with hΓ
  obtain ⟨cnd, hcnd, hnd⟩ := exists_mul_le_of_ball_subset_posSet hd (d := d)
  have hinv : ∀ x, 0 < u₀ x → ∀ a ∈ Γ, 0 < u₀ (x + a) := by
    intro x hx a ha
    have ha' : M * ‖a - inner ℝ a e • e‖ < inner ℝ a e := ha
    obtain ⟨ρ₁, hρ₁, hρ₁u⟩ := Metric.eventually_nhds_iff.1
      (hu₀c.continuousAt.eventually (lt_mem_nhds (half_lt_self hx)))
    have hunif := (tendstoLocallyUniformly_iff_forall_isCompact.1 hconv) _
      (isCompact_closedBall x ρ₁)
    have hev₁ := Metric.tendstoUniformlyOn_iff.1 hunif _ (half_pos hx)
    set R := ‖x‖ + ρ₁ + 2 * ‖a‖ + 1 with hR
    have hR0 : 0 < R := by positivity
    have hae : |inner ℝ a e| ≤ ‖a‖ := by
      have := abs_real_inner_le_norm a e
      rwa [he, mul_one] at this
    have hlow : ∀ᶠ k in atTop, cnd * ρ₁ ≤ blowup u p (ρ k) (x + a) := by
      filter_upwards [hev₁, hev R hR0] with k hk₁ hk₂
      have hρk := hρ k
      refine hnd ((fun y ↦ p + ρ k • y) ⁻¹' CL) (blowup u p (ρ k)) (x + a) ρ₁
        (hCo.preimage (by fun_prop))
        ((hu.comp (by fun_prop : Continuous fun y : E d ↦ p + ρ k • y).continuousOn
          fun y hy ↦ hy).div_const _)
        (fun y hy ↦ div_nonneg (hnn _ hy) hρk.le)
        (blowup_isLocalEnergyMinimizer hCo hmin p hρk) hρ₁ ?_ ?_
      · intro z hz
        rw [mem_ball] at hz
        obtain ⟨w, hw⟩ : ∃ w, w = z - a := ⟨_, rfl⟩
        have hwx : dist w x < ρ₁ := by
          rw [hw, dist_eq_norm, sub_sub, add_comm a x, ← dist_eq_norm]; exact hz
        have hwpos : 0 < blowup u p (ρ k) w := by
          have h1 := hk₁ w (mem_closedBall.2 hwx.le)
          have h2 := hρ₁u hwx
          rw [Real.dist_eq] at h1
          linarith [(abs_lt.1 h1).2]
        have hwn : ‖w‖ ≤ ‖x‖ + ρ₁ := by
          have := norm_le_norm_add_norm_sub' w x
          have h2 := hwx
          rw [dist_eq_norm] at h2
          linarith
        have hzw : z = w + a := by rw [hw, sub_add_cancel]
        have hN1 : p + ρ k • w ∈ N := hsmall hρk.le (by linarith [norm_nonneg a]) hk₂
        have hN2 : p + ρ k • w + ρ k • a ∈ N := by
          rw [add_assoc, ← smul_add]
          exact hsmall hρk.le ((norm_add_le _ _).trans (by linarith [hR, norm_nonneg a])) hk₂
        have hN3 : p + ρ k • w + ρ k • a - inner ℝ (ρ k • a) e • e ∈ N := by
          have h3eq : p + ρ k • w + ρ k • a - inner ℝ (ρ k • a) e • e =
              p + ρ k • (w + (a - inner ℝ a e • e)) := by
            simp only [real_inner_smul_left, smul_add, smul_sub, smul_smul]; abel
          rw [h3eq]
          refine hsmall hρk.le ?_ hk₂
          refine (norm_add_le _ _).trans ?_
          have : ‖a - inner ℝ a e • e‖ ≤ 2 * ‖a‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_smul, he, mul_one, Real.norm_eq_abs]
            linarith
          linarith
        have hupos : 0 < u (p + ρ k • w) := (div_pos_iff_of_pos_right hρk).1 hwpos
        have := pos_add_of_lipschitzOnWith hM.le hpos hNC hφe hlip hN1 hN2 hN3 hupos
          (smul_mem_verticalCone hρk ha')
        refine ⟨hNC ?_, ?_⟩
        · change p + ρ k • z ∈ N
          rw [hzw, smul_add, ← add_assoc]; exact hN2
        · change 0 < u (p + ρ k • z) / ρ k
          rw [hzw, smul_add, ← add_assoc]
          exact div_pos this hρk
      · intro z hz
        rw [mem_closedBall, dist_eq_norm] at hz
        refine hNC (hsmall hρk.le ?_ hk₂)
        have h1 := norm_le_norm_add_norm_sub' z (x + a)
        linarith [norm_add_le x a, hR, norm_nonneg a]
    exact lt_of_lt_of_le (by positivity) (ge_of_tendsto (hpt (x + a)) hlow)
  have hmono₀ : ∀ x, ∀ t : ℝ, 0 ≤ t → u₀ x ≤ u₀ (x + t • e) := by
    intro x t ht
    set R := ‖x‖ + t + 1 with hR
    have hR0 : 0 < R := by positivity
    refine le_of_tendsto_of_tendsto (hpt x) (hpt (x + t • e)) ?_
    filter_upwards [hev R hR0] with k hk
    have hρk := hρ k
    have h1 : p + ρ k • x ∈ N := hsmall hρk.le (by linarith) hk
    have h2 : p + ρ k • (x + t • e) ∈ N := by
      refine hsmall hρk.le ((norm_add_le _ _).trans ?_) hk
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg ht]
      linarith
    have h3 : p + ρ k • (x + t • e) = p + ρ k • x + (ρ k * t) • e := by
      rw [smul_add, smul_smul, add_assoc]
    have := hmono _ (hNC h1) (ρ k * t) (by positivity) (h3 ▸ hNC h2)
    rw [← h3] at this
    exact div_le_div_of_nonneg_right this hρk.le
  have hex : ∃ x, 0 < u₀ x := by
    obtain ⟨z, hz⟩ := closure_nonempty_iff.1 ⟨0, frontier_subset_closure hfb₀.1⟩
    exact ⟨z, hz.2⟩
  have heΓ : e ∈ Γ := by
    change M * ‖e - inner ℝ e e • e‖ < inner ℝ e e
    rw [real_inner_self_eq_norm_sq, he]
    simp
  obtain ⟨ν, hν, hflat, heν⟩ := exists_flat_inner_pos hu₀c hnn₀ hmin₀ hhom₀ hex
    (isOpen_verticalCone e M) (convex_verticalCone e hM.le)
    (fun t ht a ha ↦ smul_mem_verticalCone ht ha) heΓ hinv hmono₀
  /- Step 4: the flat chart at `p`. -/
  have hblow : IsBlowupLimit u p (fun y ↦ max (inner ℝ y ν) 0) := by
    refine ⟨ρ, hρ, hρ0, ?_⟩
    rw [show (fun y ↦ max (inner ℝ y ν) 0) = u₀ from funext fun y ↦ (hflat y).symm]
    exact hconv
  obtain ⟨ρc, hρc, hρcC, F, hF, huF, -, -, -, -⟩ :=
    flat_chart hd hCo hu hnn hmin hpFB hν hblow
  have hFp : F p = 0 :=
    eq_zero_of_mem_freeBoundary_of_chart hCo isOpen_ball hF.continuousOn huF
      (mem_ball_self hρc) hpFB
  have hFcd : ContDiffAt ℝ ∞ F p := hF.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρc))
  have hFd : HasFDerivAt F (fderiv ℝ F p) p :=
    (hFcd.differentiableAt (by simp)).hasFDerivAt
  /- Step 5: `∂_e F(p) = e · ν > 0`. -/
  have hFe : 0 < fderiv ℝ F p e := by
    have hg : HasDerivAt (fun t : ℝ ↦ F (p + t • e)) (fderiv ℝ F p e) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ p + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
      exact hFd.comp_hasDerivAt_of_eq (x := (0 : ℝ)) h1 (by simp)
    have hsl := hg.tendsto_slope_zero_right
    have hρw : Tendsto ρ atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hρ0, Eventually.of_forall hρ⟩
    have hmax : Continuous fun t : ℝ ↦ max t 0 := continuous_id.max continuous_const
    have hlim := (hmax.tendsto _).comp (hsl.comp hρw)
    have hlim' : Tendsto (fun k ↦ blowup u p (ρ k) e) atTop
        (𝓝 (max (fderiv ℝ F p e) 0)) := by
      refine hlim.congr' ?_
      filter_upwards [hρ0.eventually (gt_mem_nhds hρc)] with k hk
      have hk' : p + ρ k • e ∈ ball p ρc := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
          Real.norm_of_nonneg (hρ k).le]
        exact hk
      simp only [Function.comp_apply, zero_add, zero_smul, add_zero, hFp, sub_zero,
        smul_eq_mul, blowup]
      rw [huF _ hk', ← max_div_div_right (hρ k).le, zero_div, inv_mul_eq_div]
    have heq := tendsto_nhds_unique hlim' (hpt e)
    rw [hflat e, max_eq_left heν.le] at heq
    by_contra hle
    push Not at hle
    rw [max_eq_right hle] at heq
    linarith
  /- Step 6: the implicit function theorem. -/
  set f : E d × ℝ → ℝ := fun q ↦ F (q.1 + q.2 • e) with hfdef
  have hg' : HasFDerivAt (fun q : E d × ℝ ↦ q.1 + q.2 • e)
      (ContinuousLinearMap.fst ℝ (E d) ℝ + (ContinuousLinearMap.snd ℝ (E d) ℝ).smulRight e)
      (p, 0) := by
    have := (ContinuousLinearMap.fst ℝ (E d) ℝ +
      (ContinuousLinearMap.snd ℝ (E d) ℝ).smulRight e).hasFDerivAt (x := (p, (0 : ℝ)))
    convert this using 1
    funext q
    simp
  have hfd : HasFDerivAt f (fderiv ℝ F p ∘L (ContinuousLinearMap.fst ℝ (E d) ℝ +
      (ContinuousLinearMap.snd ℝ (E d) ℝ).smulRight e)) (p, 0) :=
    by
      have hFd2 : HasFDerivAt F (fderiv ℝ F p) ((fun q : E d × ℝ ↦ q.1 + q.2 • e) (p, 0)) := by
        simpa using hFd
      exact hFd2.comp (p, (0 : ℝ)) hg'
  have cdf : ContDiffAt ℝ ∞ f (p, 0) :=
    by
      have hFcd2 : ContDiffAt ℝ ∞ F ((fun q : E d × ℝ ↦ q.1 + q.2 • e) (p, 0)) := by
        simpa using hFcd
      exact hFcd2.comp (p, (0 : ℝ)) (by fun_prop)
  have pn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have if₂ : (fderiv ℝ f (p, 0) ∘L .inr ℝ (E d) ℝ).IsInvertible := by
    refine ⟨(LinearEquiv.smulOfNeZero ℝ ℝ _ hFe.ne').toContinuousLinearEquiv, ?_⟩
    refine ContinuousLinearMap.ext_ring ?_
    rw [hfd.fderiv]
    simp
  set ψ := cdf.implicitFunction pn if₂ with hψdef
  have hψ : ContDiffAt ℝ ∞ ψ p := cdf.contDiffAt_implicitFunction pn if₂
  have hiff := cdf.eventually_apply_eq_iff_implicitFunction pn if₂
  have hf0 : f (p, 0) = 0 := by simp [hfdef, hFp]
  rw [hf0] at hiff
  -- `φ = ⟪·, e⟫ + ψ` near `p`
  have hφp : ContinuousAt φ p := hφc.continuousAt (hCo.mem_nhds hp)
  have hinner : ContinuousAt (fun y : E d ↦ inner ℝ y e) p :=
    (continuous_id.inner continuous_const).continuousAt
  have hdiff : ContinuousAt (fun y ↦ φ y - inner ℝ y e) p := hφp.sub hinner
  have hv : Tendsto (fun y ↦ (y, φ y - inner ℝ y e)) (𝓝 p) (𝓝 (p, (0 : ℝ))) := by
    have h := (continuousAt_id.prodMk hdiff)
    simpa [ContinuousAt, ← hpφ] using h
  have hw : Tendsto (fun y ↦ y + (φ y - inner ℝ y e) • e) (𝓝 p) (𝓝 p) := by
    have h : ContinuousAt (fun y ↦ y + (φ y - inner ℝ y e) • e) p :=
      continuousAt_id.add (hdiff.smul continuousAt_const)
    simpa [ContinuousAt, ← hpφ] using h
  have heq : φ =ᶠ[𝓝 p] fun y ↦ inner ℝ y e + ψ y := by
    filter_upwards [hv.eventually hiff, hw.eventually (isOpen_ball.mem_nhds (mem_ball_self hρc)),
      hCo.mem_nhds hp] with y hy hyB hyC
    have hwC : y + (φ y - inner ℝ y e) • e ∈ CL := hρcC hyB
    have hwFB : y + (φ y - inner ℝ y e) • e ∈ freeBoundary u CL := by
      rw [hFB]
      refine ⟨hwC, ?_⟩
      rw [hφe, inner_add_smul_self he]
      ring
    have hF0 := eq_zero_of_mem_freeBoundary_of_chart hCo isOpen_ball hF.continuousOn huF hyB hwFB
    have h' : ψ y = φ y - inner ℝ y e := hy.1 hF0
    rw [h']
    ring
  exact ((contDiffAt_id.inner ℝ contDiffAt_const).add hψ).congr_of_eventuallyEq heq

end EllipticBernoulli
