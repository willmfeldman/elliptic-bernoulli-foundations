/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.MonotoneCone.GradientBoundBasic
import EllipticBernoulli.MonotoneCone.GradientBoundStep3
import EllipticBernoulli.MonotoneCone.GradientBoundProfile
import EllipticBernoulli.MonotoneCone.GradientBoundChain
import EllipticBernoulli.MonotoneCone.Toolkit
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The gradient bound for free-boundary graphs

`deSilvaJerisonLipschitz : DeSilvaJerisonLipschitzStatement` (De Silva–Jerison (2011),
Theorem 1.3, normalized, for local minimizers whose positive phase is a supergraph).

From the deformation (`exists_deformation`): for `0 < ε ≤ ε₀`, `u(· - ε e) = 0` wherever
`w ≤ c₄ ε g`; since `w ≤ u ≤ K dist(·, F(u))` and `g ≥ g₀` on `|x'| ≤ 1/2`, every point within
`c₆ ε` of a free-boundary point `P` in the half cylinder lies at most `ε` above the graph. Applied
at the height of `P` this is the one-sided bound `φ(P) ≤ φ(y) + |y' - P'|/c₆`, hence the Lipschitz
bound (De Silva–Jerison (2011), end of the proof of Theorem 1.3).

## References

* D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
  (2011), no. 4, 538–555; arXiv:1009.4694.
-/

open Set Metric InnerProductSpace

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- **The cone condition.** For `d ≥ 2`, `L ≥ 2` there are `c₆, r₀ > 0` such that, in the normalized
setting, `φ x ≤ φ y + |y' - x'| / c₆` for `x, y ∈ cylinder e (1/2) L` with `|y' - x'| ≤ r₀`. -/
theorem exists_cone (hd : 2 ≤ d) {L : ℝ} (hL : 2 ≤ L) :
    ∃ c₆ r₀ : ℝ, 0 < c₆ ∧ 0 < r₀ ∧ ∀ {u : E d → ℝ} {e : E d} {φ : E d → ℝ}, ‖e‖ = 1 →
      ContinuousOn u (cylinder e 1 L) → (∀ x ∈ cylinder e 1 L, 0 ≤ u x) →
      IsLocalEnergyMinimizer (cylinder e 1 L) (fun _ ↦ 1) u →
      (∀ x ∈ cylinder e 1 L, ∀ s : ℝ, 0 ≤ s → x + s • e ∈ cylinder e 1 L →
        u x ≤ u (x + s • e)) →
      ContinuousOn φ (cylinder e 1 L) →
      (∀ x (s : ℝ), φ (x + s • e) = φ x) → (∀ x ∈ cylinder e 1 L, |φ x| ≤ L - 1) →
      (∀ x ∈ cylinder e 1 L, 0 < u x ↔ φ x < inner ℝ x e) →
      ∀ x ∈ cylinder e (1 / 2) L, ∀ y ∈ cylinder e (1 / 2) L,
        ‖(y - inner ℝ y e • e) - (x - inner ℝ x e • e)‖ ≤ r₀ →
        φ x ≤ φ y + ‖(y - inner ℝ y e • e) - (x - inner ℝ x e • e)‖ / c₆ := by
  obtain ⟨ε₀, c₄, hε₀, hc₄, hdef⟩ := exists_deformation hd hL
  obtain ⟨K, hK, hlip⟩ := exists_le_mul_dist_of_eq_zero (d := d) (by omega)
  have hd1 : 1 ≤ d := by omega
  have hL0 : 0 < L := by linarith
  set a : ℝ := 1 / (10 * L) with ha
  set κ : ℝ := a ^ 2 / (4 * d) with hκ
  obtain ⟨ha0, hκ0⟩ := liftProfile_params hd1 (L := L) (by linarith)
  set g₀ : ℝ := expNegInvGlue (κ / 50) with hg₀
  have hg₀0 : 0 < g₀ := expNegInvGlue.pos_of_pos (by positivity)
  set c₆ : ℝ := c₄ * g₀ / (K + 1) with hc₆
  have hc₆0 : 0 < c₆ := by positivity
  set r₀ : ℝ := min (c₆ * min ε₀ (1 / 32)) (1 / 16) with hr₀
  refine ⟨c₆, r₀, hc₆0, lt_min (by positivity) (by norm_num), ?_⟩
  intro u e φ he hcu hu0 hmin hmono hφc hφe hφL hpos x hx y hy hr
  set r := ‖(y - inner ℝ y e • e) - (x - inner ℝ x e • e)‖ with hrdef
  rcases (norm_nonneg _ : 0 ≤ r).lt_or_eq with hrpos | hr0
  · set C := cylinder e 1 L with hC
    have hCo : IsOpen C := isOpen_cylinder e 1 L
    have hxC : x ∈ C := ⟨hx.1.trans (by norm_num), hx.2⟩
    have hyC : y ∈ C := ⟨hy.1.trans (by norm_num), hy.2⟩
    have hφx := abs_le.1 (hφL x hxC)
    -- the graph point over `x'` and the point over `y'` at the same height
    set P : E d := x + (φ x - inner ℝ x e) • e with hP
    set y₁ : E d := y + (φ x - inner ℝ y e) • e with hy₁
    have hPh : inner ℝ P e = φ x := by rw [hP, inner_add_smul_self he]; ring
    have hy₁h : inner ℝ y₁ e = φ x := by rw [hy₁, inner_add_smul_self he]; ring
    have hPl : P - inner ℝ P e • e = x - inner ℝ x e • e := sub_inner_smul_add_smul he _ _
    have hy₁l : y₁ - inner ℝ y₁ e • e = y - inner ℝ y e • e := sub_inner_smul_add_smul he _ _
    have hφP : φ P = φ x := hφe _ _
    have hφy₁ : φ y₁ = φ y := hφe _ _
    have hdist : dist y₁ P = r := by
      rw [dist_eq_norm, hrdef, ← hy₁l, ← hPl, hy₁h, hPh, sub_sub_sub_cancel_right]
    have hPC : P ∈ C :=
      ⟨by rw [hPl]; linarith [hx.1], by rw [hPh, abs_lt]; constructor <;> linarith⟩
    have hPu : u P = 0 := by
      have : ¬ 0 < u P := by rw [hpos P hPC, hφP, hPh]; exact lt_irrefl _
      exact le_antisymm (not_lt.1 this) (hu0 P hPC)
    -- apply the deformation with `ε = r / c₆`
    set ε := r / c₆ with hε
    have hε0 : 0 < ε := by positivity
    have hεε' : ε ≤ min ε₀ (1 / 32) := by
      rw [hε, div_le_iff₀ hc₆0]
      nlinarith [min_le_left (c₆ * min ε₀ (1 / 32)) (1 / 16)]
    have hεε : ε ≤ ε₀ := hεε'.trans (min_le_left _ _)
    have hε32 : ε ≤ 1 / 32 := hεε'.trans (min_le_right _ _)
    obtain ⟨w, hwu, hvw⟩ := hdef he hcu hu0 hmin hmono hφc hφe hφL hpos ε hε0 hεε
    have hy₁B : y₁ ∈ cylinder e (9 / 10) (L - 1 / 2) :=
      ⟨by rw [hy₁l]; linarith [hy.1], by rw [hy₁h, abs_lt]; constructor <;> linarith⟩
    have hr16 : r ≤ 1 / 16 := hr.trans (min_le_right _ _)
    have hball : closedBall P (8 * dist y₁ P) ⊆ C := by
      rw [hdist]
      exact closedBall_subset_cylinder he (by rw [hPl]; linarith [hx.1])
        (by rw [hPh]; have := abs_le.2 ⟨hφx.1, hφx.2⟩; linarith)
    have huy₁ : u y₁ ≤ K * r := by
      rw [← hdist]; exact hlip C u y₁ P hCo hcu hu0 hmin hPu hball
    have hgy₁ : g₀ ≤ liftProfile e a κ y₁ := le_liftProfile he hL0 hκ0.le
      (by rw [hy₁h]; exact (hφL x hxC).trans (by linarith)) (by rw [hy₁l]; linarith [hy.1])
    have hw : w y₁ - c₄ * ε * liftProfile e a κ y₁ ≤ 0 := by
      have h1 : w y₁ ≤ K * r := (hwu y₁ hy₁B).trans huy₁
      have h2 : K * r ≤ c₄ * ε * g₀ := by
        have hrc : r = c₆ * ε := by rw [hε]; field_simp
        have hK1 : K / (K + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        calc K * r = (K / (K + 1)) * (c₄ * ε * g₀) := by rw [hrc, hc₆]; field_simp
          _ ≤ 1 * (c₄ * ε * g₀) := mul_le_mul_of_nonneg_right hK1 (by positivity)
          _ = c₄ * ε * g₀ := one_mul _
      have h3 : c₄ * ε * g₀ ≤ c₄ * ε * liftProfile e a κ y₁ :=
        mul_le_mul_of_nonneg_left hgy₁ (by positivity)
      linarith
    have hv := hvw y₁ hy₁B
    rw [max_eq_right hw] at hv
    -- `u(y₁ - ε e) = 0`, so `y₁` is at most `ε` above the graph
    have hsC : y₁ - ε • e ∈ C := by
      rw [sub_eq_add_neg, ← neg_smul]
      refine add_smul_mem_cylinder he ⟨hy₁B.1.trans (by norm_num), ?_⟩ ?_
      · exact hy₁B.2.trans (by linarith)
      · rw [hy₁h, abs_lt]
        constructor <;> linarith
    have hnot : ¬ 0 < u (y₁ - ε • e) := fun h ↦ absurd hv (not_le.2 h)
    rw [hpos _ hsC, sub_eq_add_neg, ← neg_smul, hφe, inner_add_smul_self he, hφy₁, hy₁h,
      not_lt] at hnot
    linarith
  · -- `y' = x'`
    have hr00 : r = 0 := hr0.symm
    have hxy' : y - inner ℝ y e • e = x - inner ℝ x e • e := by
      rw [← sub_eq_zero, ← norm_eq_zero]; exact hr00
    have hxy : φ y = φ x := by
      rw [← hφe y (-inner ℝ y e), ← hφe x (-inner ℝ x e)]
      simp only [neg_smul, ← sub_eq_add_neg]
      rw [hxy']
    rw [hxy, hr00, zero_div, add_zero]

/-- **Gradient bound for free-boundary graphs** (De Silva–Jerison (2011), Theorem 1.3, normalized
form for local minimizers). -/
theorem deSilvaJerisonLipschitz : DeSilvaJerisonLipschitzStatement := by
  intro d hd L hL
  obtain ⟨c₆, r₀, hc₆, hr₀, hcone⟩ := exists_cone hd hL
  set Cl : ℝ := max (1 / c₆) (2 * (L - 1) / r₀) with hCl
  have hCl0 : 0 < Cl := lt_max_of_lt_left (by positivity)
  refine ⟨Cl, hCl0, ?_⟩
  intro u e φ he hcu hu0 hmin hmono hφc hφe hφL hset
  have hpos := pos_iff_of_setOf_eq hset
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ hCl0.le, Real.dist_eq]
  set r := ‖(y - inner ℝ y e • e) - (x - inner ℝ x e • e)‖ with hr
  have hrxy : r ≤ dist x y := (norm_sub_inner_smul_sub_le he y x).trans_eq (dist_comm y x)
  have hr' : ‖(x - inner ℝ x e • e) - (y - inner ℝ y e • e)‖ = r := by rw [hr, norm_sub_rev]
  have hxC : x ∈ cylinder e 1 L := ⟨hx.1.trans (by norm_num), hx.2⟩
  have hyC : y ∈ cylinder e 1 L := ⟨hy.1.trans (by norm_num), hy.2⟩
  by_cases hsmall : r ≤ r₀
  · have h1 := hcone he hcu hu0 hmin hmono hφc hφe hφL hpos x hx y hy hsmall
    have h2 := hcone he hcu hu0 hmin hmono hφc hφe hφL hpos y hy x hx (by rwa [hr'])
    rw [hr'] at h2
    rw [← hr] at h1
    have h3 : r / c₆ ≤ Cl * dist x y := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul (le_max_left _ _) hrxy (norm_nonneg _) hCl0.le
    rw [abs_le]; constructor <;> linarith
  · push Not at hsmall
    have h1 := abs_le.1 (hφL x hxC)
    have h2 := abs_le.1 (hφL y hyC)
    have h3 : 2 * (L - 1) ≤ Cl * dist x y := by
      have : 2 * (L - 1) / r₀ * r₀ ≤ Cl * dist x y :=
        mul_le_mul (le_max_right _ _) (hsmall.le.trans hrxy) hr₀.le hCl0.le
      rwa [div_mul_cancel₀ _ hr₀.ne'] at this
    rw [abs_le]; constructor <;> linarith

end EllipticBernoulli
