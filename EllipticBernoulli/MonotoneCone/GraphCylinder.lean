/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.MonotoneCone
public import EllipticBernoulli.Flatness.Graph
import EllipticBernoulli.MonotoneCone.ToolkitMonotone
import EllipticBernoulli.Variational.OneSided
import EllipticBernoulli.Viscosity.Basic
import EllipticBernoulli.Viscosity.Harmonic
import EllipticBernoulli.Viscosity.Local

/-!
# Monotone minimizers in a cylinder: slabs and strict monotonicity

Let `C_L = cylinder e 1 L` (`‖e‖ = 1`) and let `u ≥ 0` be a continuous local minimizer of
`J(v, B) = ∫_B |∇v|² + |{v > 0} ∩ B|` in `C_L`, non-decreasing along `e`, with nonempty free
boundary `F(u) ⊆ C_{L - ε}`.

* Cylinder geometry in terms of `perpProj e` (the projection on `e⊥`): `isOpen_cylinder`,
  `add_smul_mem_cylinder_iff`, `perpProj_add_smul_mem_cylinder_iff`, `inner_perpProj_add_smul`.
* `eq_zero_of_inner_lt_of_cylinder`: `u = 0` on the bottom slab `{⟪x, e⟫ < -(L - ε)}`.
* `pos_of_lt_inner_of_cylinder`: `u > 0` on the top slab `{⟪x, e⟫ > L - ε}`.
* `lt_add_smul_of_cylinder`: `u` is strictly increasing along `e` in `{u > 0}`.

These are the preliminary steps of the graph property (D. De Silva, *Existence and regularity of
monotone solutions to a free boundary problem*, Amer. J. Math. 131 (2009), Theorem 6.3).

## Proof

* Each slab is connected and misses `F(u)`, so it lies in `{u > 0}` or in the interior of
  `{u = 0}`; the other alternative, with monotonicity, would give `F(u) = ∅`.
* Strict monotonicity: if `u` is constant on a vertical segment in `{u > 0}`, then `∂_e u`
  vanishes at an interior point, hence on the whole component (`∂_e u ≥ 0` is harmonic,
  `HarmonicOnNhd.fderiv_apply_pos_or_eq_zero`); going down from that point, `u` stays constant
  and positive until it reaches the bottom slab, where `u = 0`.
-/

open Set Filter Topology Metric InnerProductSpace

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-! ### Cylinder geometry -/

private theorem inner_self_of_norm (e : E d) (he : ‖e‖ = 1) : inner ℝ e e = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, he]; norm_num

/-- Height of a vertical translate. -/
theorem inner_add_smul_of_norm_eq_one {e : E d} (he : ‖e‖ = 1) (x : E d) (s : ℝ) :
    inner ℝ (x + s • e) e = inner ℝ x e + s := by
  rw [inner_add_left, real_inner_smul_left, inner_self_of_norm e he, mul_one]

private theorem mem_cylinder_iff {e x : E d} {r L : ℝ} :
    x ∈ cylinder e r L ↔ ‖perpProj e x‖ < r ∧ |inner ℝ x e| < L := Iff.rfl

/-- Membership of a vertical translate in a cylinder. -/
theorem add_smul_mem_cylinder_iff {e : E d} (he : ‖e‖ = 1) {x : E d} {r L s : ℝ} :
    x + s • e ∈ cylinder e r L ↔ ‖perpProj e x‖ < r ∧ |inner ℝ x e + s| < L := by
  rw [mem_cylinder_iff, perpProj_add_smul he, inner_add_smul_of_norm_eq_one he]

/-- Cylinders are open. -/
theorem isOpen_cylinder (e : E d) (r L : ℝ) : IsOpen (cylinder e r L) := by
  have h1 : Continuous fun x : E d ↦ inner ℝ x e := continuous_id.inner continuous_const
  exact (isOpen_lt (continuous_id.sub (h1.smul continuous_const)).norm continuous_const).inter
    (isOpen_lt h1.abs continuous_const)

/-- Height of the point `x' + s e` of the vertical line through `x`. -/
theorem inner_perpProj_add_smul {e : E d} (he : ‖e‖ = 1) (x : E d) (s : ℝ) :
    inner ℝ (perpProj e x + s • e) e = s := by
  rw [inner_add_smul_of_norm_eq_one he, inner_perpProj he, zero_add]

/-- Membership of the point `x' + s e` of the vertical line through `x` in a cylinder. -/
theorem perpProj_add_smul_mem_cylinder_iff {e : E d} (he : ‖e‖ = 1) {x : E d} {r L s : ℝ} :
    perpProj e x + s • e ∈ cylinder e r L ↔ ‖perpProj e x‖ < r ∧ |s| < L := by
  rw [add_smul_mem_cylinder_iff he, perpProj_perpProj he, inner_perpProj he, zero_add]

private theorem lt_comb {a p q α β : ℝ} (hp : a < p) (hq : a < q) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β = 1) : a < α * p + β * q := by
  rcases hα.lt_or_eq with h | h
  · have key : α * p + β * q - a = α * (p - a) + β * (q - a) := by linear_combination a * hαβ
    nlinarith [mul_pos h (sub_pos.2 hp), mul_nonneg hβ (sub_pos.2 hq).le]
  · subst h; simp only [zero_add] at hαβ; subst hαβ; simpa using hq

private theorem convex_slab {e : E d} {r L : ℝ} (a b : ℝ) :
    Convex ℝ {x ∈ cylinder e r L | a < inner ℝ x e ∧ inner ℝ x e < b} := by
  intro x hx y hy α β hα hβ hαβ
  have hP : perpProj e (α • x + β • y) = α • perpProj e x + β • perpProj e y := by
    simp only [perpProj, inner_add_left, real_inner_smul_left, smul_sub, smul_smul, add_smul]
    abel
  have hI : inner ℝ (α • x + β • y) e = α * inner ℝ x e + β * inner ℝ y e := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  obtain ⟨hxC, hx3, hx4⟩ := hx
  obtain ⟨hyC, hy3, hy4⟩ := hy
  rw [mem_cylinder_iff] at hxC hyC
  obtain ⟨hx1, hx2⟩ := hxC
  obtain ⟨hy1, hy2⟩ := hyC
  rw [abs_lt] at hx2 hy2
  refine ⟨mem_cylinder_iff.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hP]
    calc ‖α • perpProj e x + β • perpProj e y‖ ≤ α * ‖perpProj e x‖ + β * ‖perpProj e y‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
      _ < r := by
          rcases hα.lt_or_eq with h | h
          · nlinarith [norm_nonneg (perpProj e x), norm_nonneg (perpProj e y)]
          · subst h; simp only [zero_add, zero_mul] at hαβ ⊢; rw [hαβ]; linarith
  · rw [hI, abs_lt]
    refine ⟨lt_comb hx2.1 hy2.1 hα hβ hαβ, ?_⟩
    have := lt_comb (neg_lt_neg hx2.2) (neg_lt_neg hy2.2) hα hβ hαβ
    linarith
  · rw [hI]; exact lt_comb hx3 hy3 hα hβ hαβ
  · rw [hI]
    have := lt_comb (neg_lt_neg hx4) (neg_lt_neg hy4) hα hβ hαβ
    linarith

/-! ### Slabs -/

/-- A connected subset of the cylinder that misses the free boundary lies in `{u > 0}` or in the
interior of `{u = 0}`. -/
private theorem slab_dichotomy {C S : Set (E d)} (hC : IsOpen C) {u : E d → ℝ}
    (hc : ContinuousOn u C) (hSC : S ⊆ C) (hS : IsPreconnected S)
    (hSF : ∀ x ∈ S, x ∉ freeBoundary u C) :
    (∀ x ∈ S, 0 < u x) ∨ (∀ x ∈ S, x ∉ closure (posSet u C)) := by
  have hO1 : IsOpen (posSet u C) := isOpen_posSet hC hc
  have hO2 : IsOpen (C \ closure (posSet u C)) := hC.sdiff isClosed_closure
  have hdisj : Disjoint (posSet u C) (C \ closure (posSet u C)) :=
    disjoint_left.2 fun x hx hx' ↦ hx'.2 (subset_closure hx)
  have hcov : S ⊆ posSet u C ∪ (C \ closure (posSet u C)) := by
    intro x hx
    by_cases hpos : 0 < u x
    · exact Or.inl ⟨hSC hx, hpos⟩
    · refine Or.inr ⟨hSC hx, fun hcl ↦ hSF x hx ⟨⟨hcl, fun hint ↦ ?_⟩, hSC hx⟩⟩
      exact hpos (interior_subset hint).2
  rcases hS.subset_or_subset hO1 hO2 hdisj hcov with h | h
  · exact Or.inl fun x hx ↦ (h hx).2
  · exact Or.inr fun x hx ↦ (h hx).2

section Cylinder

variable {L ε : ℝ} {u : E d → ℝ} {e : E d}

/-- The free boundary of `u` in an open set on which `u > 0` everywhere is empty. -/
private theorem freeBoundary_eq_empty_of_pos {C : Set (E d)} (hC : IsOpen C)
    (h : ∀ x ∈ C, 0 < u x) : freeBoundary u C = ∅ := by
  have hP : posSet u C = C := Set.ext fun x ↦ ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, h x hx⟩⟩
  ext x
  simp only [freeBoundary, hP, mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hx hxC
  rw [hC.frontier_eq] at hx
  exact hx.2 hxC

/-- **Bottom slab.** Under the hypotheses of `MonotoneGraphStatement`, `u = 0` on
`{⟪x, e⟫ < -(L - ε)}`. -/
theorem eq_zero_of_inner_lt_of_cylinder (he : ‖e‖ = 1) (hε : 0 < ε) (hεL : ε < L)
    (hc : ContinuousOn u (cylinder e 1 L)) (hnn : ∀ x ∈ cylinder e 1 L, 0 ≤ u x)
    (hmono : ∀ x ∈ cylinder e 1 L, ∀ s : ℝ, 0 ≤ s → x + s • e ∈ cylinder e 1 L →
      u x ≤ u (x + s • e))
    (hne : (freeBoundary u (cylinder e 1 L)).Nonempty)
    (hsub : freeBoundary u (cylinder e 1 L) ⊆ cylinder e 1 (L - ε)) :
    ∀ x ∈ cylinder e 1 L, inner ℝ x e < -(L - ε) → u x = 0 := by
  set C := cylinder e 1 L
  set S := {x ∈ C | -L < inner ℝ x e ∧ inner ℝ x e < -(L - ε)} with hSdef
  have hSC : S ⊆ C := fun x hx ↦ hx.1
  have hSF : ∀ x ∈ S, x ∉ freeBoundary u C := fun x hx hF ↦ by
    have := (hsub hF).2
    rw [abs_lt] at this
    linarith [hx.2.2]
  have hmemS : ∀ x ∈ C, inner ℝ x e < -(L - ε) → x ∈ S := fun x hx h ↦
    ⟨hx, (abs_lt.1 hx.2).1, h⟩
  rcases slab_dichotomy (isOpen_cylinder e 1 L) hc hSC (convex_slab _ _).isPreconnected hSF with
    h | h
  · exfalso
    refine hne.ne_empty (freeBoundary_eq_empty_of_pos (isOpen_cylinder e 1 L) fun x hx ↦ ?_)
    set s₀ : ℝ := (-L - (L - ε)) / 2 with hs₀
    have hs₀a : -L < s₀ := by rw [hs₀]; linarith
    have hs₀b : s₀ < -(L - ε) := by rw [hs₀]; linarith
    by_cases hxS : inner ℝ x e < -(L - ε)
    · exact h x (hmemS x hx hxS)
    push Not at hxS
    set y := perpProj e x + s₀ • e
    have hyC : y ∈ C := by
      rw [perpProj_add_smul_mem_cylinder_iff he]
      refine ⟨hx.1, ?_⟩
      rw [abs_lt]; constructor <;> linarith
    have hyin : inner ℝ y e = s₀ := inner_perpProj_add_smul he x s₀
    have hyS : y ∈ S := hmemS y hyC (by rw [hyin]; linarith)
    have hyx : y + (inner ℝ x e - s₀) • e = x := by
      rw [add_assoc, ← add_smul, add_sub_cancel, perpProj_add_inner_smul]
    have := hmono y hyC (inner ℝ x e - s₀) (by linarith) (by rw [hyx]; exact hx)
    rw [hyx] at this
    exact lt_of_lt_of_le (h y hyS) this
  · intro x hx hxe
    have h1 := h x (hmemS x hx hxe)
    exact le_antisymm (not_lt.1 fun hpos ↦ h1 (subset_closure ⟨hx, hpos⟩)) (hnn x hx)

/-- **Top slab.** Under the hypotheses of `MonotoneGraphStatement`, `u > 0` on
`{⟪x, e⟫ > L - ε}`. -/
theorem pos_of_lt_inner_of_cylinder (he : ‖e‖ = 1) (hε : 0 < ε) (hεL : ε < L)
    (hc : ContinuousOn u (cylinder e 1 L)) (hnn : ∀ x ∈ cylinder e 1 L, 0 ≤ u x)
    (hmono : ∀ x ∈ cylinder e 1 L, ∀ s : ℝ, 0 ≤ s → x + s • e ∈ cylinder e 1 L →
      u x ≤ u (x + s • e))
    (hne : (freeBoundary u (cylinder e 1 L)).Nonempty)
    (hsub : freeBoundary u (cylinder e 1 L) ⊆ cylinder e 1 (L - ε)) :
    ∀ x ∈ cylinder e 1 L, L - ε < inner ℝ x e → 0 < u x := by
  set C := cylinder e 1 L
  set S := {x ∈ C | L - ε < inner ℝ x e ∧ inner ℝ x e < L} with hSdef
  have hSC : S ⊆ C := fun x hx ↦ hx.1
  have hSF : ∀ x ∈ S, x ∉ freeBoundary u C := fun x hx hF ↦ by
    have := (hsub hF).2
    rw [abs_lt] at this
    linarith [hx.2.1]
  have hmemS : ∀ x ∈ C, L - ε < inner ℝ x e → x ∈ S := fun x hx h ↦
    ⟨hx, h, (abs_lt.1 hx.2).2⟩
  rcases slab_dichotomy (isOpen_cylinder e 1 L) hc hSC (convex_slab _ _).isPreconnected hSF with
    h | h
  · exact fun x hx hxe ↦ h x (hmemS x hx hxe)
  · exfalso
    have hzero : ∀ x ∈ S, u x = 0 := fun x hx ↦
      le_antisymm (not_lt.1 fun hpos ↦ h x hx (subset_closure ⟨hSC hx, hpos⟩)) (hnn x (hSC hx))
    obtain ⟨z, hz⟩ := hne
    have hz0 : z ∈ closure (posSet u C) := frontier_subset_closure hz.1
    have hempty : posSet u C = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx ↦ ?_
      set s₁ : ℝ := (L + (L - ε)) / 2 with hs₁
      have hs₁a : s₁ < L := by rw [hs₁]; linarith
      have hs₁b : L - ε < s₁ := by rw [hs₁]; linarith
      set y := perpProj e x + s₁ • e
      have hyC : y ∈ C := by
        rw [perpProj_add_smul_mem_cylinder_iff he]
        refine ⟨hx.1.1, ?_⟩
        rw [abs_lt]; constructor <;> linarith
      have hyin : inner ℝ y e = s₁ := inner_perpProj_add_smul he x s₁
      have hyS : y ∈ S := hmemS y hyC (by rw [hyin]; linarith)
      by_cases hxS : L - ε < inner ℝ x e
      · have h0 := hzero x (hmemS x hx.1 hxS)
        have h1 : 0 < u x := hx.2
        rw [h0] at h1; exact lt_irrefl _ h1
      push Not at hxS
      have hxy : x + (s₁ - inner ℝ x e) • e = y :=
        calc x + (s₁ - inner ℝ x e) • e
            = perpProj e x + inner ℝ x e • e + (s₁ - inner ℝ x e) • e := by
              rw [perpProj_add_inner_smul]
          _ = y := by rw [add_assoc, ← add_smul, add_sub_cancel]
      have := hmono x hx.1 (s₁ - inner ℝ x e) (by linarith) (by rw [hxy]; exact hyC)
      rw [hxy, hzero y hyS] at this
      exact lt_irrefl _ (lt_of_lt_of_le hx.2 this)
    rw [hempty, closure_empty] at hz0
    exact hz0

/-- **Strict monotonicity in the cylinder.** Under the hypotheses of `MonotoneGraphStatement`,
`u` is strictly increasing along `e` in `{u > 0}`. -/
theorem lt_add_smul_of_cylinder (he : ‖e‖ = 1) (hε : 0 < ε) (hεL : ε < L)
    (hc : ContinuousOn u (cylinder e 1 L)) (hnn : ∀ x ∈ cylinder e 1 L, 0 ≤ u x)
    (hmin : IsLocalEnergyMinimizer (cylinder e 1 L) (fun _ ↦ 1) u)
    (hmono : ∀ x ∈ cylinder e 1 L, ∀ s : ℝ, 0 ≤ s → x + s • e ∈ cylinder e 1 L →
      u x ≤ u (x + s • e))
    (hne : (freeBoundary u (cylinder e 1 L)).Nonempty)
    (hsub : freeBoundary u (cylinder e 1 L) ⊆ cylinder e 1 (L - ε)) :
    ∀ x ∈ cylinder e 1 L, 0 < u x → ∀ s : ℝ, 0 < s → x + s • e ∈ cylinder e 1 L →
      u x < u (x + s • e) := by
  set C := cylinder e 1 L
  have hCo : IsOpen C := isOpen_cylinder e 1 L
  have hbot := eq_zero_of_inner_lt_of_cylinder he hε hεL hc hnn hmono hne hsub
  intro x hx hux s hs hxs
  by_contra hlt
  push Not at hlt
  have hseg : ∀ τ ∈ Icc 0 s, x + τ • e ∈ C := fun τ hτ ↦ by
    rw [add_smul_mem_cylinder_iff he] at hxs ⊢
    refine ⟨hxs.1, ?_⟩
    have h1 := abs_lt.1 hx.2
    have h2 := abs_lt.1 hxs.2
    rw [abs_lt]; constructor <;> linarith [hτ.1, hτ.2]
  have hconst : ∀ τ ∈ Icc 0 s, u (x + τ • e) = u x := fun τ hτ ↦ by
    refine le_antisymm ?_ ?_
    · have h1 := hmono (x + τ • e) (hseg τ hτ) (s - τ) (by linarith [hτ.2])
        (by rw [add_assoc, ← add_smul, add_sub_cancel]; exact hxs)
      rw [add_assoc, ← add_smul, add_sub_cancel] at h1
      linarith
    · simpa using hmono x hx τ hτ.1 (hseg τ hτ)
  set D := posSet u C with hDdef
  have hDo : IsOpen D := isOpen_posSet hCo hc
  have hH : HarmonicOnNhd u D := IsViscSolution.harmonicOnNhd_posSet hCo
    (IsLocalEnergyMinimizer.isViscSolution hCo continuousOn_const (fun _ _ ↦ zero_le_one) hc hnn
      hmin)
  have hdiff : ∀ y ∈ D, DifferentiableAt ℝ u y := fun y hy ↦
    (hH y hy).1.differentiableAt (by norm_num)
  have hnn' : ∀ y ∈ D, 0 ≤ fderiv ℝ u y e := fun y hy ↦
    fderiv_apply_nonneg_of_monotone hCo hmono hy.1 (hdiff y hy)
  set x' := x + (s / 2) • e with hx'def
  have hx'D : x' ∈ D := ⟨hseg _ ⟨by positivity, by linarith⟩, by
    rw [hconst _ ⟨by positivity, by linarith⟩]; exact hux⟩
  have hder0 : fderiv ℝ u x' e = 0 := by
    have h1 := hasDerivAt_fderiv_apply_line (x := x) (e := e) (t₀ := s / 2) (hdiff _ hx'D)
    have h2 : HasDerivAt (fun τ : ℝ ↦ u (x + τ • e)) 0 (s / 2) := by
      refine (hasDerivAt_const (s / 2) (u x)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (by linarith : 0 < s / 2) (by linarith : s / 2 < s)] with τ hτ
      exact hconst τ (Ioo_subset_Icc_self hτ)
    exact h1.unique h2
  rcases HarmonicOnNhd.fderiv_apply_pos_or_eq_zero hDo hH hnn' x' with hpos | hzero
  · have := hpos x' (mem_connectedComponentIn hx'D)
    rw [hder0] at this
    exact lt_irrefl _ this
  -- go down from `x'` inside the component
  set Ω₀ := connectedComponentIn D x' with hΩ₀
  have hΩ₀o : IsOpen Ω₀ := hDo.connectedComponentIn
  have hΩ₀D : Ω₀ ⊆ D := connectedComponentIn_subset _ _
  set b : ℝ := L - ε / 2 with hb
  set h' := inner ℝ x' e with hh'
  have hux' : u x' = u x := hconst _ ⟨by positivity, by linarith⟩
  have hh'L : h' < L := (abs_lt.1 hx'D.1.2).2
  have hh'b : -(L - ε) ≤ h' := by
    by_contra hlt'
    push Not at hlt'
    have := hbot x' hx'D.1 hlt'
    linarith [hx'D.2]
  set T := h' + b with hT
  have hT0 : 0 < T := by rw [hT, hb]; linarith
  have hmemT : ∀ σ ∈ Icc 0 T, x' + (-σ) • e ∈ C := fun σ hσ ↦ by
    rw [add_smul_mem_cylinder_iff he]
    refine ⟨hx'D.1.1, ?_⟩
    rw [abs_lt]; constructor <;> linarith [hσ.1, hσ.2]
  set g : ℝ → ℝ := fun σ ↦ u (x' + (-σ) • e) with hg
  have hgc : ContinuousOn g (Icc 0 T) :=
    hc.comp (by fun_prop) fun σ hσ ↦ hmemT σ hσ
  have hgT : g T = 0 := by
    refine hbot _ (hmemT T ⟨hT0.le, le_rfl⟩) ?_
    rw [inner_add_smul_of_norm_eq_one he, ← hh', hT]; linarith
  set A := Icc 0 T ∩ g ⁻¹' {u x'} with hA
  have hAc : IsClosed A := hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hAb : BddAbove A := ⟨T, fun σ hσ ↦ hσ.1.2⟩
  have hA0 : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hT0.le⟩, by simp [hg]⟩
  set σ₁ := sSup A with hσ₁
  have hσ₁A : σ₁ ∈ A := hAc.csSup_mem ⟨0, hA0⟩ hAb
  have hσ₁T : σ₁ < T := by
    refine lt_of_le_of_ne hσ₁A.1.2 fun h ↦ ?_
    have h1 : g σ₁ = u x' := hσ₁A.2
    rw [h, hgT, hux'] at h1
    linarith
  set z := x' + (-σ₁) • e with hz
  have hzpos : 0 < u z := by
    have : g σ₁ = u x' := hσ₁A.2
    simp only [hg] at this
    rw [hz, this, hux']; exact hux
  -- the segment `[z, x']` lies in the component
  have hsegΩ : (fun σ : ℝ ↦ x' + (-σ) • e) '' Icc 0 σ₁ ⊆ Ω₀ := by
    refine (isPreconnected_Icc.image _ (by fun_prop)).subset_connectedComponentIn
      ⟨0, ⟨le_rfl, hσ₁A.1.1⟩, by simp⟩ ?_
    rintro _ ⟨σ, hσ, rfl⟩
    have hσT : σ ∈ Icc 0 T := ⟨hσ.1, hσ.2.trans hσ₁A.1.2⟩
    refine ⟨hmemT σ hσT, lt_of_lt_of_le hzpos ?_⟩
    have hzσ : z + (σ₁ - σ) • e = x' + (-σ) • e := by
      rw [hz, add_assoc, ← add_smul]; congr 2; ring
    have := hmono z (hmemT σ₁ hσ₁A.1) (σ₁ - σ) (by linarith [hσ.2])
      (by rw [hzσ]; exact hmemT σ hσT)
    rwa [hzσ] at this
  have hzΩ : z ∈ Ω₀ := hsegΩ ⟨σ₁, ⟨hσ₁A.1.1, le_rfl⟩, rfl⟩
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ₀o z hzΩ
  set η := min (r / 2) ((T - σ₁) / 2) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by linarith)
  have hηr : η < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hηT : σ₁ + η ≤ T := by linarith [min_le_right (r / 2) ((T - σ₁) / 2)]
  have heq := eq_add_smul_of_fderiv_apply_eq_zero (C := ball z r) (x := z + (-η) • e)
    hη0.le (fun τ hτ ↦ by
      rw [mem_ball, dist_eq_norm, add_assoc, ← add_smul, add_sub_cancel_left, norm_smul, he,
        mul_one, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hτ.1, hτ.2])
    (fun y hy ↦ hdiff y (hΩ₀D (hrΩ hy))) (fun y hy ↦ hzero y (hrΩ hy))
  have hzη : z + (-η) • e + η • e = z := by
    rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
  have hzη' : z + (-η) • e = x' + (-(σ₁ + η)) • e := by
    rw [hz, add_assoc, ← add_smul]; congr 2; ring
  rw [hzη, hzη'] at heq
  have hmem : σ₁ + η ∈ A := ⟨⟨by linarith [hσ₁A.1.1], hηT⟩, by
    change u (x' + (-(σ₁ + η)) • e) = u x'
    rw [← heq]
    have : g σ₁ = u x' := hσ₁A.2
    exact this⟩
  have := le_csSup hAb hmem
  linarith

end Cylinder

end EllipticBernoulli
