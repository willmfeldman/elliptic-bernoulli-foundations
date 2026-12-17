/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.MonotoneCone
import EllipticBernoulli.MonotoneCone.GraphCylinder
import EllipticBernoulli.MonotoneCone.GraphLocal
import EllipticBernoulli.Flatness.Graph
import EllipticBernoulli.Viscosity.Basic
import EllipticBernoulli.Viscosity.Local

/-!
# Monotone free boundaries in a cylinder are continuous graphs

Let `C_L = cylinder e 1 L` (`‖e‖ = 1`) and let `u ≥ 0` be a continuous local minimizer of
`J(v, B) = ∫_B |∇v|² + |{v > 0} ∩ B|` in `C_L`, non-decreasing along `e`, with nonempty free
boundary `F(u) ⊆ C_{L - ε}`.

* `MonotoneGraphStatement`, `monotoneGraph`: `F(u)` is the graph `⟪x, e⟫ = φ x` of a continuous
  `e`-invariant function `φ` with `|φ| < L - ε` on `C_L`, and `{u > 0} ∩ C_L` is the strict
  supergraph `⟪x, e⟫ > φ x`.

This is the graph property used by De Silva–Jerison, *A gradient bound for free boundary graphs*,
Comm. Pure Appl. Math. 64 (2011), and proved by D. De Silva, *Existence and regularity of monotone
solutions to a free boundary problem*, Amer. J. Math. 131 (2009), Theorem 6.3.

## Proof

`φ x = sup {s ∈ [-b, b] : u (x' + s e) = 0}`, where `x'` is the projection of `x` on `e⊥` and
`L - ε < b < L`. Since `u = 0` on the bottom slab and `u > 0` on the top slab
(`GraphCylinder.lean`), on each vertical line `u = 0` below `φ` and `u > 0` above it. The graph
point is a free-boundary point, and a second free-boundary point below it on the same vertical
line is excluded by `not_mem_freeBoundary_add_smul` (strict monotonicity:
`lt_add_smul_of_cylinder`). Continuity of `φ` comes from the openness of `{u > 0}` and of the
interior of `{u = 0}`.
-/

open Set Filter Topology Metric InnerProductSpace

public section

namespace EllipticBernoulli

/-- **Graph property in a cylinder** (De Silva (2009), Theorem 6.3; as used in De Silva–Jerison
(2011), Theorem 1.3). Let `d ≥ 2`, `0 < ε < L`, `‖e‖ = 1`, and let `u ≥ 0` be continuous on the
cylinder `C_L = cylinder e 1 L`, a local minimizer of `J` there (`Q ≡ 1`), non-decreasing along `e`,
with nonempty free boundary contained in `cylinder e 1 (L - ε)`. Then there is a function `φ`,
continuous on `C_L` and constant along `e`, with `|φ| < L - ε` on `C_L`, such that the free boundary
is the graph `{⟪x, e⟫ = φ x}` and the positive phase in `C_L` is the strict supergraph
`{⟪x, e⟫ > φ x}`. -/
@[expose] def MonotoneGraphStatement : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {L ε : ℝ}, 0 < ε → ε < L →
    ∀ {u : E d → ℝ} {e : E d}, ‖e‖ = 1 →
      ContinuousOn u (cylinder e 1 L) → (∀ x ∈ cylinder e 1 L, 0 ≤ u x) →
      IsLocalEnergyMinimizer (cylinder e 1 L) (fun _ ↦ 1) u →
      (∀ x ∈ cylinder e 1 L, ∀ s : ℝ, 0 ≤ s → x + s • e ∈ cylinder e 1 L → u x ≤ u (x + s • e)) →
      (freeBoundary u (cylinder e 1 L)).Nonempty →
      freeBoundary u (cylinder e 1 L) ⊆ cylinder e 1 (L - ε) →
      ∃ φ : E d → ℝ, ContinuousOn φ (cylinder e 1 L) ∧ (∀ x (s : ℝ), φ (x + s • e) = φ x) ∧
        (∀ x ∈ cylinder e 1 L, |φ x| < L - ε) ∧
        freeBoundary u (cylinder e 1 L) = {x ∈ cylinder e 1 L | inner ℝ x e = φ x} ∧
        {x ∈ cylinder e 1 L | 0 < u x} = {x ∈ cylinder e 1 L | φ x < inner ℝ x e}

/-- **Graph property in a cylinder** (De Silva (2009), Theorem 6.3). -/
theorem monotoneGraph : MonotoneGraphStatement := by
  intro d hd L ε hε hεL u e he hc hnn hmin hmono hne hsub
  set C := cylinder e 1 L with hCdef
  have hCo : IsOpen C := isOpen_cylinder e 1 L
  have hbot := eq_zero_of_inner_lt_of_cylinder he hε hεL hc hnn hmono hne hsub
  have htop := pos_of_lt_inner_of_cylinder he hε hεL hc hnn hmono hne hsub
  have hstrict := lt_add_smul_of_cylinder he hε hεL hc hnn hmin hmono hne hsub
  set b : ℝ := L - ε / 2 with hb
  have hbL : b < L := by rw [hb]; linarith
  have hLb : L - ε < b := by rw [hb]; linarith
  have hb0 : 0 < b := by rw [hb]; linarith
  set φ : E d → ℝ := fun x ↦ sSup {s | s ∈ Icc (-b) b ∧ u (perpProj e x + s • e) = 0} with hφ
  have hline : ∀ x ∈ C, ∀ s : ℝ, |s| < L → perpProj e x + s • e ∈ C := fun x hx s hs ↦
    (perpProj_add_smul_mem_cylinder_iff he).2 ⟨hx.1, hs⟩
  have hshift : ∀ x : E d, ∀ s s' : ℝ,
      perpProj e x + s • e + (s' - s) • e = perpProj e x + s' • e :=
    fun x s s' ↦ by rw [add_assoc, ← add_smul, add_sub_cancel]
  have hxeq : ∀ x : E d, ∀ s : ℝ, x + (s - inner ℝ x e) • e = perpProj e x + s • e := fun x s ↦
    calc x + (s - inner ℝ x e) • e
        = perpProj e x + inner ℝ x e • e + (s - inner ℝ x e) • e := by
          rw [perpProj_add_inner_smul]
      _ = perpProj e x + s • e := hshift x _ _
  have hlmono : ∀ x ∈ C, ∀ s s' : ℝ, |s| < L → |s'| < L → s ≤ s' →
      u (perpProj e x + s • e) ≤ u (perpProj e x + s' • e) := fun x hx s s' hs hs' hss' ↦ by
    have := hmono _ (hline x hx s hs) (s' - s) (sub_nonneg.2 hss')
      (by rw [hshift]; exact hline x hx s' hs')
    rwa [hshift] at this
  have hφinv : ∀ x (s : ℝ), φ (x + s • e) = φ x := fun x s ↦ by
    simp only [hφ, perpProj_add_smul he]
  have hφline : ∀ x (s : ℝ), φ (perpProj e x + s • e) = φ x := fun x s ↦ by
    rw [hφinv]; simp only [hφ, perpProj_perpProj he]
  have hbabs : |b| < L := by rw [abs_lt]; constructor <;> linarith
  have hnbabs : |-b| < L := by rwa [abs_neg]
  -- `φ x` is attained
  have hφA : ∀ x ∈ C, φ x ∈ Icc (-b) b ∧ u (perpProj e x + φ x • e) = 0 := by
    intro x hx
    set A := Icc (-b) b ∩ (fun s ↦ u (perpProj e x + s • e)) ⁻¹' {0} with hA
    have hAc : IsClosed A := by
      refine ContinuousOn.preimage_isClosed_of_isClosed ?_ isClosed_Icc isClosed_singleton
      refine hc.comp (by fun_prop) fun s hs ↦ hline x hx s ?_
      rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
    have hA0 : -b ∈ A := ⟨⟨le_rfl, by linarith⟩,
      hbot _ (hline x hx _ hnbabs) (by rw [inner_perpProj_add_smul he]; linarith)⟩
    have := hAc.csSup_mem ⟨-b, hA0⟩ ⟨b, fun s hs ↦ hs.1.2⟩
    exact ⟨this.1, this.2⟩
  have hφabs : ∀ x ∈ C, |φ x| < L := fun x hx ↦ by
    have := (hφA x hx).1
    rw [abs_lt]; constructor <;> linarith [this.1, this.2]
  -- below the graph `u = 0`, above it `u > 0`
  have hF1 : ∀ x ∈ C, ∀ s : ℝ, |s| < L → s ≤ φ x → u (perpProj e x + s • e) = 0 := by
    intro x hx s hs hsφ
    by_cases hsb : s < -b
    · exact hbot _ (hline x hx s hs) (by rw [inner_perpProj_add_smul he]; linarith)
    · refine le_antisymm ?_ (hnn _ (hline x hx s hs))
      have := hlmono x hx s (φ x) hs (hφabs x hx) hsφ
      rwa [(hφA x hx).2] at this
  have hF2 : ∀ x ∈ C, ∀ s : ℝ, |s| < L → φ x < s → 0 < u (perpProj e x + s • e) := by
    intro x hx s hs hφs
    by_cases hsb : b < s
    · exact htop _ (hline x hx s hs) (by rw [inner_perpProj_add_smul he]; linarith)
    · push Not at hsb
      refine lt_of_le_of_ne (hnn _ (hline x hx s hs)) fun h0 ↦ ?_
      have hmem : s ∈ {s | s ∈ Icc (-b) b ∧ u (perpProj e x + s • e) = 0} :=
        ⟨⟨by linarith [(hφA x hx).1.1], hsb⟩, h0.symm⟩
      have := le_csSup (s := {s | s ∈ Icc (-b) b ∧ u (perpProj e x + s • e) = 0})
        ⟨b, fun s hs ↦ hs.1.2⟩ hmem
      change s ≤ φ x at this
      linarith
  -- the graph point is a free-boundary point
  have hgraph : ∀ x ∈ C, perpProj e x + φ x • e ∈ freeBoundary u C := by
    intro x hx
    have hyC := hline x hx _ (hφabs x hx)
    have hy0 := (hφA x hx).2
    refine ⟨⟨?_, fun hint ↦ ?_⟩, hyC⟩
    · rw [Metric.mem_closure_iff]
      intro δ hδ
      set η := min (δ / 2) ((L - b) / 2) with hη
      have hη0 : 0 < η := lt_min (by positivity) (by linarith)
      have hηb : η ≤ (L - b) / 2 := min_le_right _ _
      have hηδ : η < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hs : |φ x + η| < L := by
        rw [abs_lt]; constructor <;> linarith [(hφA x hx).1.1, (hφA x hx).1.2]
      refine ⟨perpProj e x + (φ x + η) • e, ⟨hline x hx _ hs, hF2 x hx _ hs (by linarith)⟩, ?_⟩
      have hdiff : perpProj e x + φ x • e - (perpProj e x + (φ x + η) • e) = -(η • e) := by
        rw [add_smul]; abel
      rw [dist_eq_norm, hdiff, norm_neg, norm_smul, he, mul_one, Real.norm_of_nonneg hη0.le]
      exact hηδ
    · have := (interior_subset hint).2
      rw [hy0] at this
      exact lt_irrefl _ this
  have hFeq : ∀ x, x ∈ freeBoundary u C ↔ x ∈ C ∧ inner ℝ x e = φ x := by
    intro x
    constructor
    · intro hx
      have hxC : x ∈ C := hx.2
      have hux : u x = 0 := eq_zero_of_mem_freeBoundary hCo hc hnn hx
      have hxabs : |inner ℝ x e| < L := hxC.2
      have hle : inner ℝ x e ≤ φ x := by
        by_contra hlt
        push Not at hlt
        have := hF2 x hxC _ hxabs hlt
        rw [perpProj_add_inner_smul, hux] at this
        exact lt_irrefl _ this
      refine ⟨hxC, le_antisymm hle (not_lt.1 fun hlt ↦ ?_)⟩
      have ht : 0 < φ x - inner ℝ x e := sub_pos.2 hlt
      refine not_mem_freeBoundary_add_smul hd hCo hc hnn hmin
        (fun y hy hy0 s hs hseg ↦ hstrict y hy hy0 s hs (hseg s ⟨hs.le, le_rfl⟩)) ht
        (fun τ hτ ↦ ?_) hx ?_
      · rw [add_smul_mem_cylinder_iff he]
        refine ⟨hxC.1, ?_⟩
        rw [abs_lt] at hxabs ⊢
        have := hφabs x hxC
        rw [abs_lt] at this
        constructor <;> linarith [hτ.1, hτ.2]
      · rw [hxeq]; exact hgraph x hxC
    · rintro ⟨hxC, hxφ⟩
      have := hgraph x hxC
      rwa [← hxφ, perpProj_add_inner_smul] at this
  refine ⟨φ, ?_, hφinv, fun x hx ↦ ?_, Set.ext fun x ↦ hFeq x, Set.ext fun x ↦ ?_⟩
  · -- continuity
    intro x₀ hx₀
    refine ContinuousAt.continuousWithinAt ?_
    have hm : ∀ a : ℝ, Continuous fun x : E d ↦ perpProj e x + a • e := fun a ↦ by
      unfold perpProj; fun_prop
    have hφx₀ := (hφA x₀ hx₀).1
    rw [ContinuousAt, tendsto_order]
    constructor
    · intro a ha
      set a₂ := max ((a + φ x₀) / 2) ((-L + φ x₀) / 2) with ha₂
      have ha₂a : a < a₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have ha₂φ : a₂ < φ x₀ := max_lt (by linarith) (by linarith [hφx₀.1])
      have ha₂L : |a₂| < L := by
        rw [abs_lt]; constructor
        · exact lt_of_lt_of_le (by linarith [hφx₀.1]) (le_max_right _ _)
        · linarith [hφx₀.2]
      have hw : perpProj e x₀ + a₂ • e ∈ (closure (posSet u C))ᶜ := by
        intro hcl
        have hwC := hline x₀ hx₀ a₂ ha₂L
        have hw0 := hF1 x₀ hx₀ a₂ ha₂L ha₂φ.le
        have hwF : perpProj e x₀ + a₂ • e ∈ freeBoundary u C :=
          ⟨⟨hcl, fun hint ↦ by
            have := (interior_subset hint).2
            rw [hw0] at this
            exact lt_irrefl _ this⟩, hwC⟩
        have := ((hFeq _).1 hwF).2
        rw [inner_perpProj_add_smul he, hφline] at this
        linarith
      filter_upwards [(hm a₂).continuousAt.preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds hw),
        hCo.mem_nhds hx₀] with x hx hxC
      refine lt_of_lt_of_le ha₂a (not_lt.1 fun hlt ↦ hx ?_)
      exact subset_closure ⟨hline x hxC a₂ ha₂L, hF2 x hxC a₂ ha₂L hlt⟩
    · intro a' ha'
      set a₂ := min ((a' + φ x₀) / 2) ((φ x₀ + L) / 2) with ha₂
      have ha₂a : a₂ < a' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have ha₂φ : φ x₀ < a₂ := lt_min (by linarith) (by linarith [hφx₀.2])
      have ha₂L : |a₂| < L := by
        rw [abs_lt]; constructor
        · linarith [hφx₀.1]
        · exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hφx₀.2])
      have hw : perpProj e x₀ + a₂ • e ∈ posSet u C :=
        ⟨hline x₀ hx₀ a₂ ha₂L, hF2 x₀ hx₀ a₂ ha₂L ha₂φ⟩
      filter_upwards [(hm a₂).continuousAt.preimage_mem_nhds
        ((isOpen_posSet hCo hc).mem_nhds hw), hCo.mem_nhds hx₀] with x hx hxC
      refine lt_of_lt_of_le (not_le.1 fun hle ↦ ?_) ha₂a.le
      have h1 := hF1 x hxC a₂ ha₂L hle
      have h2 : 0 < u (perpProj e x + a₂ • e) := hx.2
      rw [h1] at h2
      exact lt_irrefl _ h2
  · -- `|φ| < L - ε`
    have := (hsub (hgraph x hx)).2
    rwa [inner_perpProj_add_smul he] at this
  · -- the positive phase is the strict supergraph
    constructor
    · rintro ⟨hxC, hux⟩
      refine ⟨hxC, not_le.1 fun hle ↦ ?_⟩
      have := hF1 x hxC _ hxC.2 hle
      rw [perpProj_add_inner_smul] at this
      rw [this] at hux
      exact lt_irrefl _ hux
    · rintro ⟨hxC, hlt⟩
      refine ⟨hxC, ?_⟩
      have := hF2 x hxC _ hxC.2 hlt
      rwa [perpProj_add_inner_smul] at this

end EllipticBernoulli
