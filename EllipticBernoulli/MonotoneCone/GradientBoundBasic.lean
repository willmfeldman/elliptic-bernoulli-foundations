/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.MonotoneCone
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import EllipticBernoulli.MonotoneCone.GraphCylinder

/-!
# Cylinder geometry and the normalized gradient bound

Let `e ∈ ℝᵈ` be a unit vector. For `x ∈ ℝᵈ` write `x' = x - ⟪x, e⟫ e` (the horizontal part) and
`⟪x, e⟫` (the height), so that `cylinder e r L = {‖x'‖ < r, |⟪x, e⟫| < L}`.

## Main definitions

* `DeSilvaJerisonLipschitzStatement`: the normalized gradient bound of De Silva–Jerison (2011),
  Theorem 1.3, for local minimizers whose positive phase is the strict supergraph of a continuous
  function `φ` that is constant along `e`.

## Main results

* Cylinder geometry: `inner_add_smul_self`, `sub_inner_smul_add_smul`, `norm_sub_inner_smul_le`,
  `norm_sub_inner_smul_sub_le` (the horizontal part is `1`-Lipschitz), `abs_inner_sub_le`,
  `closedBall_subset_cylinder`, `closure_cylinder_subset`, `isBounded_cylinder`
  (`isOpen_cylinder` is in `MonotoneCone/GraphCylinder.lean`).
* `freeBoundary_cylinder_eq_graph`: if `{u > 0}` is the strict supergraph of `φ` in the cylinder,
  the free boundary is the graph of `φ`.

## References

* D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
  (2011), no. 4, 538–555; arXiv:1009.4694.
-/

open Set Metric InnerProductSpace

@[expose] public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- **Gradient bound for free-boundary graphs, normalized form** (De Silva–Jerison (2011),
Theorem 1.3, for minimizers). Let `d ≥ 2` and `L ≥ 2`. There is `C > 0` such that: for every unit
`e`, every `u ≥ 0` continuous on `C_L = cylinder e 1 L`, a local minimizer of
`J(v; B) = ∫_B |∇v|² + 1_{v>0}` in `C_L` and non-decreasing along `e`, and every `φ` continuous on
`C_L`, constant along `e`, with `|φ| ≤ L - 1` on `C_L`, such that `{u > 0} ∩ C_L` is the strict
supergraph `{⟪x, e⟫ > φ x}` (so the free boundary is the graph of `φ`), the function `φ` is
`C`-Lipschitz on `cylinder e (1/2) L`.

The source assumes a viscosity solution with an NTA positive phase; here `u` is a local minimizer,
for which the NTA property is proved. -/
def DeSilvaJerisonLipschitzStatement : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {L : ℝ}, 2 ≤ L → ∃ C > 0,
    ∀ {u : E d → ℝ} {e : E d} {φ : E d → ℝ}, ‖e‖ = 1 →
      ContinuousOn u (cylinder e 1 L) → (∀ x ∈ cylinder e 1 L, 0 ≤ u x) →
      IsLocalEnergyMinimizer (cylinder e 1 L) (fun _ ↦ 1) u →
      (∀ x ∈ cylinder e 1 L, ∀ s : ℝ, 0 ≤ s → x + s • e ∈ cylinder e 1 L → u x ≤ u (x + s • e)) →
      ContinuousOn φ (cylinder e 1 L) → (∀ x (s : ℝ), φ (x + s • e) = φ x) →
      (∀ x ∈ cylinder e 1 L, |φ x| ≤ L - 1) →
      {x ∈ cylinder e 1 L | 0 < u x} = {x ∈ cylinder e 1 L | φ x < inner ℝ x e} →
      LipschitzOnWith (Real.toNNReal C) φ (cylinder e (1 / 2) L)

/-! ### Cylinder geometry -/

section Geometry

variable {e : E d}

theorem inner_add_smul_self (he : ‖e‖ = 1) (x : E d) (s : ℝ) :
    inner ℝ (x + s • e) e = inner ℝ x e + s := by
  rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, he]; simp

theorem sub_inner_smul_add_smul (he : ‖e‖ = 1) (x : E d) (s : ℝ) :
    x + s • e - inner ℝ (x + s • e) e • e = x - inner ℝ x e • e := by
  rw [inner_add_smul_self he, add_smul]; abel

theorem sub_inner_smul_sub (x y : E d) :
    x - inner ℝ x e • e - (y - inner ℝ y e • e) = (x - y) - inner ℝ (x - y) e • e := by
  rw [inner_sub_left, sub_smul]; abel

theorem norm_sub_inner_smul_sq (he : ‖e‖ = 1) (z : E d) :
    ‖z - inner ℝ z e • e‖ ^ 2 = ‖z‖ ^ 2 - inner ℝ z e ^ 2 := by
  rw [@norm_sub_sq_real, inner_smul_right, norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs]
  ring

theorem norm_sub_inner_smul_le (he : ‖e‖ = 1) (z : E d) : ‖z - inner ℝ z e • e‖ ≤ ‖z‖ := by
  have h := norm_sub_inner_smul_sq he z
  have : ‖z - inner ℝ z e • e‖ ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [sq_nonneg (inner ℝ z e)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- The horizontal part `x ↦ x - ⟪x, e⟫ e` is `1`-Lipschitz. -/
theorem norm_sub_inner_smul_sub_le (he : ‖e‖ = 1) (x y : E d) :
    ‖x - inner ℝ x e • e - (y - inner ℝ y e • e)‖ ≤ dist x y := by
  rw [sub_inner_smul_sub, dist_eq_norm]; exact norm_sub_inner_smul_le he _

theorem norm_sub_inner_smul_le_add (he : ‖e‖ = 1) (x y : E d) :
    ‖y - inner ℝ y e • e‖ ≤ ‖x - inner ℝ x e • e‖ + dist y x := by
  have := norm_sub_inner_smul_sub_le he y x
  have h2 := norm_sub_le_norm_sub_add_norm_sub (y - inner ℝ y e • e) (x - inner ℝ x e • e) 0
  simp only [sub_zero] at h2
  linarith [norm_sub_rev (y - inner ℝ y e • e) (x - inner ℝ x e • e)]

theorem abs_inner_sub_le (he : ‖e‖ = 1) (x y : E d) :
    |inner ℝ x e - inner ℝ y e| ≤ dist x y := by
  rw [← inner_sub_left, dist_eq_norm]
  calc |inner ℝ (x - y) e| ≤ ‖x - y‖ * ‖e‖ := abs_real_inner_le_norm _ _
    _ = ‖x - y‖ := by rw [he, mul_one]

theorem inner_smul_self_left (he : ‖e‖ = 1) (s : ℝ) : inner ℝ (s • e) e = s := by
  rw [inner_smul_left, real_inner_self_eq_norm_sq, he]; simp

theorem smul_sub_inner_smul_self (he : ‖e‖ = 1) (s : ℝ) : s • e - inner ℝ (s • e) e • e = 0 := by
  rw [inner_smul_self_left he, sub_self]

/-- A closed ball whose centre is at horizontal distance `< r - ρ` and height `< L - ρ` from the
axis lies in the cylinder. -/
theorem closedBall_subset_cylinder (he : ‖e‖ = 1) {x : E d} {ρ r L : ℝ}
    (hr : ‖x - inner ℝ x e • e‖ + ρ < r) (hL : |inner ℝ x e| + ρ < L) :
    closedBall x ρ ⊆ cylinder e r L := by
  intro y hy
  rw [mem_closedBall] at hy
  refine ⟨(norm_sub_inner_smul_le_add he x y).trans_lt (by linarith), ?_⟩
  have h1 := abs_inner_sub_le he y x
  have h2 : |inner ℝ y e| ≤ |inner ℝ x e| + |inner ℝ y e - inner ℝ x e| := by
    have := abs_add_le (inner ℝ x e) (inner ℝ y e - inner ℝ x e)
    rwa [add_sub_cancel] at this
  linarith

theorem cylinder_subset_ball (he : ‖e‖ = 1) (r L : ℝ) :
    cylinder e r L ⊆ ball 0 (r + L) := by
  intro x hx
  rw [mem_ball_zero_iff]
  have : x = (x - inner ℝ x e • e) + inner ℝ x e • e := by abel
  calc ‖x‖ = ‖(x - inner ℝ x e • e) + inner ℝ x e • e‖ := by rw [← this]
    _ ≤ ‖x - inner ℝ x e • e‖ + ‖inner ℝ x e • e‖ := norm_add_le _ _
    _ < r + L := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs]; linarith [hx.1, hx.2]

theorem isBounded_cylinder (he : ‖e‖ = 1) (r L : ℝ) : Bornology.IsBounded (cylinder e r L) :=
  isBounded_ball.subset (cylinder_subset_ball he r L)

theorem closure_cylinder_subset {r r' L L' : ℝ} (hr : r < r') (hL : L < L') :
    closure (cylinder e r L) ⊆ cylinder e r' L' := by
  have hcl : IsClosed {x : E d | ‖x - inner ℝ x e • e‖ ≤ r ∧ |inner ℝ x e| ≤ L} := by
    have h1 : Continuous fun x : E d ↦ ‖x - inner ℝ x e • e‖ := by fun_prop
    have h2 : Continuous fun x : E d ↦ |inner ℝ x e| := by fun_prop
    exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)
  have hsub : cylinder e r L ⊆ {x : E d | ‖x - inner ℝ x e • e‖ ≤ r ∧ |inner ℝ x e| ≤ L} :=
    fun x hx ↦ show _ ∧ _ from ⟨hx.1.le, hx.2.le⟩
  refine (closure_minimal hsub hcl).trans
    fun x hx ↦ ?_
  exact ⟨hx.1.trans_lt hr, hx.2.trans_lt hL⟩

theorem add_smul_mem_cylinder (he : ‖e‖ = 1) {x : E d} {r L s : ℝ} (hx : x ∈ cylinder e r L)
    (hs : |inner ℝ x e + s| < L) : x + s • e ∈ cylinder e r L :=
  ⟨by rw [sub_inner_smul_add_smul he]; exact hx.1, by rwa [inner_add_smul_self he]⟩

end Geometry

/-! ### The free boundary of a supergraph -/

/-- The set form of the supergraph hypothesis (as produced by the graph property) gives the
pointwise form. -/
theorem pos_iff_of_setOf_eq {e : E d} {r L : ℝ} {u φ : E d → ℝ}
    (h : {x ∈ cylinder e r L | 0 < u x} = {x ∈ cylinder e r L | φ x < inner ℝ x e}) :
    ∀ x ∈ cylinder e r L, 0 < u x ↔ φ x < inner ℝ x e := by
  intro x hx
  have := Set.ext_iff.1 h x
  exact ⟨fun hu ↦ (this.1 (Set.mem_sep hx hu)).2, fun hφ ↦ (this.2 (Set.mem_sep hx hφ)).2⟩

/-- If `{u > 0}` is the strict supergraph of a function `φ` that is continuous on the cylinder and
constant along `e`, the free boundary in the cylinder is the graph of `φ`. -/
theorem freeBoundary_cylinder_eq_graph {e : E d} (he : ‖e‖ = 1) {r L : ℝ} {u φ : E d → ℝ}
    (hφc : ContinuousOn φ (cylinder e r L)) (hφe : ∀ x (s : ℝ), φ (x + s • e) = φ x)
    (hpos : ∀ x ∈ cylinder e r L, 0 < u x ↔ φ x < inner ℝ x e) :
    freeBoundary u (cylinder e r L) = {x ∈ cylinder e r L | inner ℝ x e = φ x} := by
  set C := cylinder e r L
  have hC : IsOpen C := isOpen_cylinder e r L
  have hP : posSet u C = {x ∈ C | φ x < inner ℝ x e} := by
    ext x; exact ⟨fun h ↦ ⟨h.1, (hpos x h.1).1 h.2⟩, fun h ↦ ⟨h.1, (hpos x h.1).2 h.2⟩⟩
  have hcont : ContinuousOn (fun x ↦ inner ℝ x e - φ x) C :=
    (continuous_id.inner continuous_const).continuousOn.sub hφc
  ext x
  simp only [freeBoundary, mem_inter_iff, hP]
  constructor
  · rintro ⟨hfr, hxC⟩
    refine ⟨hxC, ?_⟩
    rcases lt_trichotomy (inner ℝ x e) (φ x) with h | h | h
    · -- `x` is not in the closure of the supergraph
      exfalso
      have hO : IsOpen (C ∩ (fun y ↦ inner ℝ y e - φ y) ⁻¹' Iio 0) :=
        hcont.isOpen_inter_preimage hC isOpen_Iio
      have hxO : x ∈ C ∩ (fun y ↦ inner ℝ y e - φ y) ⁻¹' Iio 0 := ⟨hxC, by simp; linarith⟩
      obtain ⟨y, hyO, hyS⟩ := mem_closure_iff.1 (frontier_subset_closure hfr) _ hO hxO
      have : inner ℝ y e - φ y < 0 := hyO.2
      linarith [hyS.2]
    · exact h
    · -- `x` is in the interior of the supergraph
      exfalso
      have hO : IsOpen (C ∩ (fun y ↦ inner ℝ y e - φ y) ⁻¹' Ioi 0) :=
        hcont.isOpen_inter_preimage hC isOpen_Ioi
      have hsub : C ∩ (fun y ↦ inner ℝ y e - φ y) ⁻¹' Ioi 0 ⊆ {x ∈ C | φ x < inner ℝ x e} :=
        fun y hy ↦ ⟨hy.1, by have : 0 < inner ℝ y e - φ y := hy.2; linarith⟩
      have hint : x ∈ interior {x ∈ C | φ x < inner ℝ x e} :=
        interior_maximal hsub hO ⟨hxC, by simp; linarith⟩
      exact hfr.2 hint
  · rintro ⟨hxC, hx⟩
    refine ⟨⟨?_, fun hint ↦ (lt_irrefl _ (hx ▸ (interior_subset hint).2))⟩, hxC⟩
    -- `x + t e` lies in the supergraph for small `t > 0`
    rw [mem_closure_iff_seq_limit]
    have hcont' : Continuous fun t : ℝ ↦ x + t • e := by fun_prop
    have hev : ∀ᶠ t in nhds (0 : ℝ), x + t • e ∈ C :=
      hcont'.continuousAt.eventually_mem (by simpa using hC.mem_nhds hxC)
    obtain ⟨δ, hδ, hδC⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨fun n : ℕ ↦ x + (δ / 2 * (1 / ((n : ℝ) + 1))) • e, fun n ↦ ⟨hδC ?_, ?_⟩, ?_⟩
    · have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    · rw [hφe, inner_add_smul_self he, ← hx]
      linarith [show 0 < δ / 2 * (1 / ((n : ℝ) + 1)) by positivity]
    · have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (δ / 2)).smul_const e
      have := h0.const_add x
      simpa using this

end EllipticBernoulli
