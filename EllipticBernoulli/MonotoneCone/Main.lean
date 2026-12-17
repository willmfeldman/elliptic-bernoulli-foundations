/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Statements.MonotoneCone
import EllipticBernoulli.MonotoneCone.Graph
import EllipticBernoulli.MonotoneCone.MainLocal
import EllipticBernoulli.MonotoneCone.MainSmooth
import EllipticBernoulli.MonotoneCone.LipschitzConeRobin
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The gradient bound for monotone free boundaries in a cylinder

`deSilvaJerisonCylinder : DeSilvaJerisonCylinderStatement` (De Silva–Jerison (2011),
Theorem 1.1, for local minimizers): the free boundary of a monotone local minimizer in
`C_L = cylinder e 1 L` whose free boundary stays in `C_{L - ε}` is the graph of a smooth function
`φ`, constant along `e`, with `|∇φ| ≤ C(d, L, ε)` and `φ` `C`-Lipschitz on `cylinder e (1/2) L`.

## Proof

* The graph property (De Silva (2009), Theorem 6.3, `monotoneGraph`) gives a continuous `φ`.
* `φ` is smooth at every graph point (`contDiffAt_of_graph`), hence on `C_L` by `e`-invariance.
* With `s = min(ε, 1/2)/2`, the rescaled gradient bound (`exists_lipschitzOnWith_local`, from
  De Silva–Jerison (2011), Theorem 1.3) makes `φ` `C`-Lipschitz on a neighbourhood of every point
  of `cylinder e (1/2) L`, so `|∇φ| ≤ C` there; the cylinder is convex, so `φ` is `C`-Lipschitz on
  it (mean value theorem).

## References

* D. De Silva, *Existence and regularity of monotone solutions to a free boundary problem*, Amer. J.
  Math. 131 (2009), no. 2, 351–378.
* D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
  (2011), no. 4, 538–555.
-/

open Set Filter Topology Metric InnerProductSpace
open scoped ContDiff Gradient

public section

namespace EllipticBernoulli

/-- **Gradient bound for monotone free boundaries** (De Silva–Jerison (2011), Theorem 1.1). -/
theorem deSilvaJerisonCylinder : DeSilvaJerisonCylinderStatement := by
  intro d hd L ε hε hεL
  set s := min ε (1 / 2) / 2 with hsdef
  have hs : 0 < s := by have := lt_min hε (by norm_num : (0 : ℝ) < 1 / 2); positivity
  have hsε : s ≤ ε := by have := min_le_left ε (1 / 2); rw [hsdef]; linarith
  have hsL : 2 * s ≤ L := by have := min_le_left ε (1 / 2); rw [hsdef]; linarith
  have hs4 : s ≤ 1 / 4 := by have := min_le_right ε (1 / 2); rw [hsdef]; linarith
  obtain ⟨C, hC, hloc⟩ := exists_lipschitzOnWith_local hd hs hsε hsL (L := L)
  refine ⟨C, hC, ?_⟩
  intro u e he hu hnn hmin hmono hne hsub
  obtain ⟨φ, hφc, hφe, hφabs, hFB, hposset⟩ :=
    monotoneGraph hd hε hεL he hu hnn hmin hmono hne hsub
  have hφL : ∀ x ∈ cylinder e 1 L, |φ x| ≤ L - ε := fun x hx ↦ (hφabs x hx).le
  -- smoothness
  have hsm : ∀ x ∈ cylinder e 1 L, ContDiffAt ℝ ∞ φ x := by
    intro x hx
    set q := x + (φ x - inner ℝ x e) • e with hqdef
    have hq : q ∈ cylinder e 1 L := add_smul_mem_cylinder he hx (by
      rw [add_sub_cancel]
      have := hφabs x hx
      linarith)
    have hqφ : inner ℝ q e = φ q := by
      rw [hqdef, hφe, inner_add_smul_self he]
      ring
    have hq' := contDiffAt_of_graph hd hε hεL he hu hnn hmin hmono hφc hφe hφL hFB hposset hq hqφ
    have hcomp : ContDiffAt ℝ ∞ (fun y ↦ φ (y + (φ x - inner ℝ x e) • e)) x :=
      hq'.comp x (contDiffAt_id.add contDiffAt_const)
    simpa only [hφe] using hcomp
  have hhalf : cylinder e (1 / 2) L ⊆ cylinder e 1 L :=
    fun z hz ↦ ⟨hz.1.trans (by norm_num), hz.2⟩
  -- the gradient bound
  have hgrad : ∀ x ∈ cylinder e (1 / 2) L, ‖fderiv ℝ φ x‖ ≤ C := by
    intro x hx
    set c := x - inner ℝ x e • e with hcdef
    have hc : inner ℝ c e = 0 := by
      rw [hcdef, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
    have hcs : ‖c‖ + s ≤ 1 := by have := hx.1; linarith
    have hl := hloc he hu hnn hmin hmono hφc hφe hφL hposset hc hcs
    have hN : {z : E d | ‖z - inner ℝ z e • e - c‖ < s / 2 ∧ |inner ℝ z e| < L} ∈ 𝓝 x := by
      refine IsOpen.mem_nhds ?_ ⟨by rw [← hcdef, sub_self, norm_zero]; positivity, hx.2⟩
      have h1 : Continuous fun z : E d ↦ inner ℝ z e := continuous_id.inner continuous_const
      exact (isOpen_lt ((continuous_id.sub (h1.smul continuous_const)).sub continuous_const).norm
        continuous_const).inter (isOpen_lt h1.abs continuous_const)
    have := norm_fderiv_le_of_lipschitzOn ℝ hN hl
    rwa [Real.coe_toNNReal _ hC.le] at this
  refine ⟨φ, fun x hx ↦ (hsm x hx).contDiffWithinAt, hφe, hFB, fun x hx ↦ ?_, ?_⟩
  · rw [← norm_fderiv_eq_norm_gradient]
    exact hgrad x hx
  · refine (convex_cylinder e (1 / 2) L).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (fun x hx ↦ (hsm x (hhalf hx)).differentiableAt (by simp)) (fun x hx ↦ ?_)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC.le]
    exact hgrad x hx

end EllipticBernoulli
