/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.MonotoneCone.GradientBoundBasic
import EllipticBernoulli.MonotoneCone.GradientBound
import EllipticBernoulli.QuantChart.Restrict
import EllipticBernoulli.QuantChart.Scaling

/-!
# Local Lipschitz bounds for monotone free-boundary graphs

Let `u` be a local minimizer in `C_L = cylinder e 1 L`, non-decreasing along `e`, whose positive
phase is the strict supergraph of a continuous function `φ` constant along `e`, with
`|φ| ≤ L - ε`.

* `exists_lipschitzOnWith_local`: for `0 < s ≤ ε` with `2 s ≤ L` there is `C = C(d, L, s)` such
  that `φ` is `C`-Lipschitz on `{z : |z' - c| < s/2, |⟪z, e⟫| < L}` whenever `c ⊥ e` and
  `|c| + s ≤ 1`. Proof: the gradient bound of De Silva–Jerison (2011), Theorem 1.3
  (`deSilvaJerisonLipschitz`), applied to the rescaling `u(c + s x)/s` on `cylinder e 1 (L/s)`.
* `pos_add_of_lipschitzOnWith`: if `φ` is `M`-Lipschitz near `z`, the positive phase is invariant
  near `z` under small translations by the cone `{b : M |b'| < ⟪b, e⟫}`.
* `convex_cylinder`: cylinders are convex.
* `isOpen_verticalCone`, `convex_verticalCone`, `smul_mem_verticalCone`: the cone
  `{a : M |a - (a · e) e| < a · e}` is an open convex cone.

## References

* D. De Silva, D. Jerison, *A gradient bound for free boundary graphs*, Comm. Pure Appl. Math. 64
  (2011), no. 4, 538–555.
-/

open Set Filter Topology Metric InnerProductSpace

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- The horizontal part of an affine image `c + s x` with `c ⊥ e`. -/
theorem sub_inner_smul_affine {e c : E d} (hc : inner ℝ c e = 0) (s : ℝ) (x : E d) :
    c + s • x - inner ℝ (c + s • x) e • e = c + s • (x - inner ℝ x e • e) := by
  rw [inner_add_left, hc, zero_add, real_inner_smul_left, smul_sub, smul_smul]
  abel

theorem inner_affine {e c : E d} (hc : inner ℝ c e = 0) (s : ℝ) (x : E d) :
    inner ℝ (c + s • x) e = s * inner ℝ x e := by
  rw [inner_add_left, hc, zero_add, real_inner_smul_left]

/-- Cylinders are convex. -/
theorem convex_cylinder (e : E d) (r L : ℝ) : Convex ℝ (cylinder e r L) := by
  intro x hx y hy α β hα hβ hαβ
  have hP : α • x + β • y - inner ℝ (α • x + β • y) e • e =
      α • (x - inner ℝ x e • e) + β • (y - inner ℝ y e • e) := by
    simp only [inner_add_left, real_inner_smul_left, smul_sub, smul_smul, add_smul]
    abel
  have hI : inner ℝ (α • x + β • y) e = α * inner ℝ x e + β * inner ℝ y e := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨?_, ?_⟩
  · rw [hP]
    calc ‖α • (x - inner ℝ x e • e) + β • (y - inner ℝ y e • e)‖
        ≤ α * ‖x - inner ℝ x e • e‖ + β * ‖y - inner ℝ y e • e‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
      _ < r := by
          rcases hα.lt_or_eq with h | h
          · nlinarith [norm_nonneg (y - inner ℝ y e • e)]
          · subst h; simp only [zero_add, zero_mul] at hαβ ⊢; rw [hαβ]; linarith
  · rw [hI]
    calc |α * inner ℝ x e + β * inner ℝ y e| ≤ α * |inner ℝ x e| + β * |inner ℝ y e| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
      _ < L := by
          rcases hα.lt_or_eq with h | h
          · nlinarith [abs_nonneg (inner ℝ y e)]
          · subst h; simp only [zero_add, zero_mul] at hαβ ⊢; rw [hαβ]; linarith

/-- **Local Lipschitz bound** (De Silva–Jerison (2011), Theorem 1.3, rescaled). -/
theorem exists_lipschitzOnWith_local (hd : 2 ≤ d) {L ε s : ℝ} (hs : 0 < s) (hsε : s ≤ ε)
    (hsL : 2 * s ≤ L) :
    ∃ C > 0, ∀ {u : E d → ℝ} {e : E d} {φ : E d → ℝ} {c : E d}, ‖e‖ = 1 →
      ContinuousOn u (cylinder e 1 L) → (∀ x ∈ cylinder e 1 L, 0 ≤ u x) →
      IsLocalEnergyMinimizer (cylinder e 1 L) (fun _ ↦ 1) u →
      (∀ x ∈ cylinder e 1 L, ∀ t : ℝ, 0 ≤ t → x + t • e ∈ cylinder e 1 L →
        u x ≤ u (x + t • e)) →
      ContinuousOn φ (cylinder e 1 L) → (∀ x (t : ℝ), φ (x + t • e) = φ x) →
      (∀ x ∈ cylinder e 1 L, |φ x| ≤ L - ε) →
      {x ∈ cylinder e 1 L | 0 < u x} = {x ∈ cylinder e 1 L | φ x < inner ℝ x e} →
      inner ℝ c e = 0 → ‖c‖ + s ≤ 1 →
      LipschitzOnWith (Real.toNNReal C) φ
        {z | ‖z - inner ℝ z e • e - c‖ < s / 2 ∧ |inner ℝ z e| < L} := by
  have hLs : 2 ≤ L / s := by rw [le_div_iff₀ hs]; linarith
  obtain ⟨C, hC, hDSJ⟩ := deSilvaJerisonLipschitz hd hLs
  refine ⟨C, hC, ?_⟩
  intro u e φ c he hu hnn hmin hmono hφc hφe hφL hposset hc hcs
  have hpos := pos_iff_of_setOf_eq hposset
  set T : E d → E d := fun x ↦ c + s • x with hTdef
  have hTc : Continuous T := by fun_prop
  have hT : ∀ x ∈ cylinder e 1 (L / s), T x ∈ cylinder e 1 L := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [hTdef, sub_inner_smul_affine hc]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      nlinarith [hx.1]
    · rw [hTdef, inner_affine hc, abs_mul, abs_of_pos hs]
      have := hx.2
      rw [lt_div_iff₀ hs] at this
      linarith
  have hTadd : ∀ x (t : ℝ), T (x + t • e) = T x + (s * t) • e := fun x t ↦ by
    simp only [hTdef, smul_add, smul_smul, add_assoc]
  set C' := cylinder e 1 (L / s) with hC'
  have hC'o : IsOpen C' := isOpen_cylinder e 1 (L / s)
  have hvmin : IsLocalEnergyMinimizer C' (fun _ ↦ 1) (fun x ↦ u (T x) / s) :=
    (hmin.rescale (isOpen_cylinder e 1 L) c hs).mono
      ((isOpen_cylinder e 1 L).preimage hTc) hC'o hT
  have hψ := hDSJ (u := fun x ↦ u (T x) / s) (φ := fun x ↦ φ (T x) / s) he
    ((hu.comp hTc.continuousOn hT).div_const s)
    (fun x hx ↦ div_nonneg (hnn _ (hT x hx)) hs.le) hvmin
    (fun x hx t ht hxt ↦ by
      have h := hmono (T x) (hT x hx) (s * t) (by positivity) (by rw [← hTadd]; exact hT _ hxt)
      rw [← hTadd] at h
      exact div_le_div_of_nonneg_right h hs.le)
    ((hφc.comp hTc.continuousOn hT).div_const s)
    (fun x t ↦ by simp only [hTadd, hφe])
    (fun x hx ↦ by
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, sub_mul, div_mul_cancel₀ _ hs.ne']
      have := hφL _ (hT x hx)
      nlinarith)
    (by
      ext x
      simp only [mem_sep_iff]
      refine and_congr_right fun hx ↦ ?_
      rw [div_pos_iff_of_pos_right hs, hpos _ (hT x hx), div_lt_iff₀ hs, hTdef,
        inner_affine hc, mul_comm])
  refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
  have hback : ∀ z ∈ {z : E d | ‖z - inner ℝ z e • e - c‖ < s / 2 ∧ |inner ℝ z e| < L},
      s⁻¹ • (z - c) ∈ cylinder e (1 / 2) (L / s) ∧ T (s⁻¹ • (z - c)) = z := by
    intro z hz
    have hTz : T (s⁻¹ • (z - c)) = z := by
      rw [hTdef]; simp only [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]
    have hcz : inner ℝ (z - c) e = inner ℝ z e := by rw [inner_sub_left, hc, sub_zero]
    refine ⟨⟨?_, ?_⟩, hTz⟩
    · rw [real_inner_smul_left, hcz, ← smul_smul, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
      have h1 : z - c - inner ℝ z e • e = z - inner ℝ z e • e - c := by abel
      rw [h1, inv_mul_lt_iff₀ hs]
      linarith [hz.1]
    · rw [real_inner_smul_left, hcz, abs_mul, abs_of_pos (inv_pos.2 hs), inv_mul_lt_iff₀ hs,
        mul_div_cancel₀ _ hs.ne']
      exact hz.2
  obtain ⟨hx₁, hT₁⟩ := hback z₁ hz₁
  obtain ⟨hx₂, hT₂⟩ := hback z₂ hz₂
  have h := hψ.dist_le_mul _ hx₁ _ hx₂
  rw [hT₁, hT₂, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hs,
    div_le_iff₀ hs, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le),
    sub_sub_sub_cancel_right] at h
  rw [Real.dist_eq, dist_eq_norm]
  calc |φ z₁ - φ z₂| ≤ ↑(Real.toNNReal C) * (s⁻¹ * ‖z₁ - z₂‖) * s := h
    _ = ↑(Real.toNNReal C) * ‖z₁ - z₂‖ := by field_simp

/-- The open cone `{a : M |a - (a · e) e| < a · e}` around a unit vector `e`. -/
theorem isOpen_verticalCone (e : E d) (M : ℝ) :
    IsOpen {a : E d | M * ‖a - inner ℝ a e • e‖ < inner ℝ a e} :=
  isOpen_lt (continuous_const.mul (by fun_prop)) (by fun_prop)

theorem convex_verticalCone (e : E d) {M : ℝ} (hM : 0 ≤ M) :
    Convex ℝ {a : E d | M * ‖a - inner ℝ a e • e‖ < inner ℝ a e} := by
  intro a ha b hb α β hα hβ hαβ
  simp only [mem_ofPred_eq] at ha hb ⊢
  have hP : α • a + β • b - inner ℝ (α • a + β • b) e • e =
      α • (a - inner ℝ a e • e) + β • (b - inner ℝ b e • e) := by
    simp only [inner_add_left, real_inner_smul_left, smul_sub, smul_smul, add_smul]
    abel
  have hI : inner ℝ (α • a + β • b) e = α * inner ℝ a e + β * inner ℝ b e := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hn : ‖α • (a - inner ℝ a e • e) + β • (b - inner ℝ b e • e)‖ ≤
      α * ‖a - inner ℝ a e • e‖ + β * ‖b - inner ℝ b e • e‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
  rw [hP, hI]
  have h1 : M * ‖α • (a - inner ℝ a e • e) + β • (b - inner ℝ b e • e)‖ ≤
      α * (M * ‖a - inner ℝ a e • e‖) + β * (M * ‖b - inner ℝ b e • e‖) := by
    nlinarith [mul_le_mul_of_nonneg_left hn hM]
  rcases hα.lt_or_eq with h | h
  · nlinarith [mul_lt_mul_of_pos_left ha h, mul_le_mul_of_nonneg_left hb.le hβ]
  · subst h
    simp only [zero_add] at hαβ
    subst hαβ
    simp only [zero_mul, zero_add, one_mul] at h1 ⊢
    linarith

/-- The cone `{a : M |a - (a · e) e| < a · e}` is invariant under positive dilations. -/
theorem smul_mem_verticalCone {e : E d} {M : ℝ} {t : ℝ} (ht : 0 < t) {a : E d}
    (ha : M * ‖a - inner ℝ a e • e‖ < inner ℝ a e) :
    M * ‖t • a - inner ℝ (t • a) e • e‖ < inner ℝ (t • a) e := by
  rw [real_inner_smul_left, ← smul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le]
  nlinarith [mul_lt_mul_of_pos_left ha ht]

/-- **Cone invariance from a Lipschitz graph.** If `{u > 0} ∩ C` is the strict supergraph of `φ`
(constant along `e`, `M`-Lipschitz on `N ⊆ C`), `u z > 0`, `M |b'| < ⟪b, e⟫`, and `z`, `z + b`,
`z + b - ⟪b, e⟫ e` lie in `N`, then `u (z + b) > 0`. -/
theorem pos_add_of_lipschitzOnWith {C N : Set (E d)} {u φ : E d → ℝ} {e : E d} {M : ℝ}
    (hM : 0 ≤ M) (hpos : ∀ x ∈ C, 0 < u x ↔ φ x < inner ℝ x e) (hNC : N ⊆ C)
    (hφe : ∀ x (t : ℝ), φ (x + t • e) = φ x) (hlip : LipschitzOnWith (Real.toNNReal M) φ N)
    {z b : E d} (hz : z ∈ N) (hzb : z + b ∈ N) (hzb' : z + b - inner ℝ b e • e ∈ N)
    (hu : 0 < u z) (hb : M * ‖b - inner ℝ b e • e‖ < inner ℝ b e) : 0 < u (z + b) := by
  have hφz := (hpos z (hNC hz)).1 hu
  have hφw : φ (z + b) = φ (z + b - inner ℝ b e • e) := by
    rw [sub_eq_add_neg, ← neg_smul, hφe]
  have hL := hlip.dist_le_mul _ hzb' _ hz
  rw [Real.coe_toNNReal _ hM, Real.dist_eq, dist_eq_norm] at hL
  have hd : z + b - inner ℝ b e • e - z = b - inner ℝ b e • e := by abel
  rw [hd] at hL
  refine (hpos _ (hNC hzb)).2 ?_
  rw [hφw, inner_add_left]
  have := (abs_le.1 hL).2
  linarith

end EllipticBernoulli
