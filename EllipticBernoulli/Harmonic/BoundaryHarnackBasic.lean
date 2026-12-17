/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Harmonic.SubMeanValue

/-!
# Local boundary Harnack: setting and basic lemmas

This file sets up the local boundary Harnack principle for harmonic functions in domains that are
non-tangentially accessible (NTA) near a boundary point, following the method of De Silva–Savin.

* `IsNTAPatch D x₀ R M N`: the NTA conditions of Jerison–Kenig (corkscrew, measure density of the
  complement, Harnack chains) at the boundary points of `D` in `ball x₀ R`, at scales `< R`.
  `IsNTAPatch.mono` restricts a patch to a smaller ball.
* `exists_mem_frontier_dist_eq_infDist`: nearest boundary points.
* Closure properties of viscosity superharmonicity: `IsViscSuperharmonicOn.const_mul`,
  `IsViscSuperharmonicOn.add_of_contDiffOn`, `IsViscSubharmonicOn.const_mul`.
* `IsViscSubharmonicOn.max_zero`: gluing across `∂D`. If `f` is viscosity subharmonic in `D ∩ U`
  and `f ≤ 0` on `U \ D`, then `max f 0` is viscosity subharmonic in `U`.
* `IsViscSubharmonicOn.le_of_le_of_nonpos_on`: the weak Harnack inequality for subharmonic
  functions (in the Laplacian case it is the sub-mean-value property): if `φ ≤ m` on `ball x s`
  and `φ ≤ 0` on a subset of proportion `θ`, then `φ x ≤ (1 - θ) m`.

## References

* D. De Silva, O. Savin, *A short proof of Boundary Harnack Inequality*, J. Differential Equations
  269 (2020), arXiv:1909.00062.
* D. Jerison, C. Kenig, *Boundary behavior of harmonic functions in non-tangentially accessible
  domains*, Adv. Math. 46 (1982).
-/

open InnerProductSpace MeasureTheory Metric Module Set Filter Topology
open scoped ContDiff Laplacian

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- **NTA conditions near a point** (Jerison–Kenig). For the open set `D`, at the
boundary points in `ball x₀ R` and at scales `r < R`:
* corkscrew: `ball Q r` contains a ball of radius `r / M` inside `D`;
* density: `|ball Q r \ D| ≥ M⁻¹ |ball Q r|`;
* Harnack chains: points of `D ∩ ball x₀ R` at distance `> ε` from `Dᶜ` and `< C ε` apart are
  joined by `N C + 1` points whose balls of radius `ε / M` lie in `D`, consecutive points being
  `< ε / (2 M)` apart. -/
structure IsNTAPatch (D : Set (E d)) (x₀ : E d) (R M : ℝ) (N : ℝ → ℕ) : Prop where
  isOpen : IsOpen D
  corkscrew : ∀ Q ∈ frontier D ∩ ball x₀ R, ∀ r, 0 < r → r < R → ∃ y ∈ ball Q r, ball y (r / M) ⊆ D
  density : ∀ Q ∈ frontier D ∩ ball x₀ R, ∀ r, 0 < r → r < R →
    ENNReal.ofReal M⁻¹ * volume (ball Q r) ≤ volume (ball Q r \ D)
  chain : ∀ ε > 0, ∀ C ≥ 1, ∀ x₁ ∈ D ∩ ball x₀ R, ∀ x₂ ∈ D ∩ ball x₀ R, ε < infDist x₁ Dᶜ →
    ε < infDist x₂ Dᶜ → dist x₁ x₂ < C * ε → ∃ y : Fin (N C + 1) → E d, y 0 = x₁ ∧
      y (Fin.last _) = x₂ ∧ (∀ i, ball (y i) (ε / M) ⊆ D) ∧
      ∀ i : Fin (N C), dist (y i.castSucc) (y i.succ) < ε / (2 * M)

namespace IsNTAPatch

variable {D : Set (E d)} {x₀ P : E d} {R R' M : ℝ} {N : ℝ → ℕ}

/-- A patch restricts to any ball inside it. -/
theorem mono (h : IsNTAPatch D x₀ R M N) (hP : dist P x₀ + R' ≤ R) : IsNTAPatch D P R' M N := by
  have hRR : R' ≤ R := by linarith [dist_nonneg (x := P) (y := x₀)]
  have hsub : ball P R' ⊆ ball x₀ R := ball_subset_ball' (by linarith)
  refine ⟨h.isOpen, fun Q hQ r hr hrR ↦ ?_, fun Q hQ r hr hrR ↦ ?_, ?_⟩
  · exact h.corkscrew Q ⟨hQ.1, hsub hQ.2⟩ r hr (hrR.trans_le hRR)
  · exact h.density Q ⟨hQ.1, hsub hQ.2⟩ r hr (hrR.trans_le hRR)
  · intro ε hε C hC x₁ hx₁ x₂ hx₂
    exact h.chain ε hε C hC x₁ ⟨hx₁.1, hsub hx₁.2⟩ x₂ ⟨hx₂.1, hsub hx₂.2⟩

/-- The density condition in real form. -/
theorem density_real (h : IsNTAPatch D x₀ R M N) (hM : 0 < M) {Q : E d}
    (hQ : Q ∈ frontier D ∩ ball x₀ R) {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    M⁻¹ * volume.real (ball Q r) ≤ volume.real (ball Q r \ D) := by
  have h₁ := h.density Q hQ r hr hrR
  have hfin : volume (ball Q r \ D) ≠ ⊤ :=
    (measure_mono sdiff_subset).trans_lt measure_ball_lt_top |>.ne
  have := ENNReal.toReal_mono hfin h₁
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hM.le)] at this

end IsNTAPatch

/-! ### Distance to the complement -/

section Distance

variable {D : Set (E d)} {x : E d}

/-- The ball of radius `infDist x Dᶜ` about `x` lies in `D`. -/
theorem ball_infDist_compl_subset (D : Set (E d)) (x : E d) : ball x (infDist x Dᶜ) ⊆ D := by
  simpa using ball_infDist_subset_compl (x := x) (s := Dᶜ)

/-- The distance to the complement is at most the distance to a point outside `D`. -/
theorem infDist_compl_le_dist {P : E d} (hP : P ∉ D) : infDist x Dᶜ ≤ dist x P :=
  infDist_le_dist_of_mem hP

/-- Points of an open set are at positive distance from its (nonempty) complement. -/
theorem infDist_compl_pos (hD : IsOpen D) (hne : Dᶜ.Nonempty) (hx : x ∈ D) :
    0 < infDist x Dᶜ :=
  (hD.isClosed_compl.notMem_iff_infDist_pos hne).1 (by simpa using hx)

/-- **Nearest boundary points.** A point `x` of an open set `D ≠ univ` has a nearest point `z`
of `Dᶜ`, and `z` lies on the frontier of `D`. -/
theorem exists_mem_frontier_dist_eq_infDist (hD : IsOpen D) (hne : Dᶜ.Nonempty) (hx : x ∈ D) :
    ∃ z ∈ frontier D, dist x z = infDist x Dᶜ := by
  obtain ⟨z, hz, hzd⟩ := hD.isClosed_compl.exists_infDist_eq_dist hne x
  refine ⟨z, ?_, hzd.symm⟩
  rw [hD.frontier_eq]
  refine ⟨?_, hz⟩
  have hpos := infDist_compl_pos hD hne hx
  have hzc : z ∈ closedBall x (infDist x Dᶜ) := by
    rw [mem_closedBall, dist_comm, ← hzd]
  rw [← closure_ball x hpos.ne'] at hzc
  exact closure_mono (ball_infDist_compl_subset D x) hzc

end Distance

/-! ### Closure properties of viscosity sub/superharmonicity -/

section Viscosity

variable {Ω : Set (E d)} {w : E d → ℝ}

/-- Positive multiples of viscosity subharmonic functions are viscosity subharmonic. -/
theorem IsViscSubharmonicOn.const_mul (hw : IsViscSubharmonicOn w Ω) {c : ℝ} (hc : 0 < c) :
    IsViscSubharmonicOn (fun x ↦ c * w x) Ω := by
  intro φ hφ x hx ⟨hxΩ, heq, hle⟩
  have h := hw (fun y ↦ c⁻¹ * φ y) (contDiff_const.mul hφ) x hx ⟨hxΩ, by
    simp only [heq]; field_simp, by
    filter_upwards [hle] with y hy
    rw [le_inv_mul_iff₀ hc]; exact hy⟩
  have hφ2 : ContDiffAt ℝ 2 φ x := hφ.contDiffAt.of_le (by norm_cast)
  have hs := laplacian_smul (c⁻¹) hφ2
  simp only [smul_eq_mul] at hs
  change 0 ≤ Δ (c⁻¹ • φ) x at h
  rw [hs] at h
  exact (mul_nonneg_iff_of_pos_left (inv_pos.2 hc)).1 h

/-- Positive multiples of viscosity superharmonic functions are viscosity superharmonic. -/
theorem IsViscSuperharmonicOn.const_mul (hw : IsViscSuperharmonicOn w Ω) {c : ℝ} (hc : 0 < c) :
    IsViscSuperharmonicOn (fun x ↦ c * w x) Ω := by
  have := (hw.neg.const_mul hc).neg
  convert this using 1
  ext x; simp

/-- Adding a smooth function with `Δ h ≤ 0` preserves viscosity superharmonicity. -/
theorem IsViscSuperharmonicOn.add_of_contDiffOn (hΩ : IsOpen Ω) (hw : IsViscSuperharmonicOn w Ω)
    {h : E d → ℝ} (hh : ContDiffOn ℝ ∞ h Ω) (hΔ : ∀ x ∈ Ω, Δ h x ≤ 0) :
    IsViscSuperharmonicOn (fun x ↦ w x + h x) Ω := by
  intro φ hφ x hx ⟨_, heq, hle⟩
  have hsub := hw.neg
  -- `h - φ` touches `-w` from above at `x`
  have hP : ContDiffOn ℝ ∞ (fun y ↦ h y - φ y) Ω := hh.sub hφ.contDiffOn
  rw [hΩ.nhdsWithin_eq hx] at hle
  have h0 := IsViscSubharmonicOn.laplacian_nonneg_of_eventually_le hΩ hsub hΩ hP hx hx
    (by simp only [Pi.neg_apply]; linarith [heq]) (by
      filter_upwards [hle] with y hy
      simp only [Pi.neg_apply]; linarith)
  have hh2 : ContDiffAt ℝ 2 h x := (hh.contDiffAt (hΩ.mem_nhds hx)).of_le (by norm_cast)
  have hφ2 : ContDiffAt ℝ 2 φ x := hφ.contDiffAt.of_le (by norm_cast)
  have := hh2.laplacian_sub hφ2
  change 0 ≤ Δ (h - φ) x at h0
  rw [this] at h0
  linarith [hΔ x hx]

/-- Adding a constant preserves viscosity superharmonicity. -/
theorem IsViscSuperharmonicOn.add_const (hΩ : IsOpen Ω) (hw : IsViscSuperharmonicOn w Ω)
    (c : ℝ) : IsViscSuperharmonicOn (fun x ↦ w x + c) Ω :=
  hw.add_of_contDiffOn hΩ contDiffOn_const fun x _ ↦ by simp [laplacian_const]

end Viscosity

/-! ### Gluing across the boundary -/

/-- **Gluing.** If `f` is viscosity subharmonic in `D ∩ U` (`U` open) and `f ≤ 0` on `U \ D`, then
`max f 0` is viscosity subharmonic in `U`. In particular a nonnegative harmonic function in `D ∩ U`,
continuous in `U` and vanishing on `U \ D`, is viscosity subharmonic in `U`. -/
theorem IsViscSubharmonicOn.max_zero {D U : Set (E d)} (hU : IsOpen U) {f : E d → ℝ}
    (hf : IsViscSubharmonicOn f (D ∩ U)) (hf0 : ∀ x ∈ U \ D, f x ≤ 0) :
    IsViscSubharmonicOn (fun x ↦ max (f x) 0) U := by
  intro ψ hψ x hx ⟨_, heq, hle⟩
  rw [hU.nhdsWithin_eq hx] at hle
  simp only at heq hle
  rcases le_or_gt (f x) 0 with hfx | hfx
  · -- `ψ` has a local minimum at `x`
    have hψx : ψ x = 0 := by rw [heq, max_eq_right hfx]
    have hmin : IsLocalMin ψ x := by
      filter_upwards [hle] with y hy
      rw [hψx]; exact (le_max_right _ _).trans hy
    exact laplacian_nonneg_of_isLocalMin_of_contDiffAt hmin (hψ.contDiffAt.of_le (by norm_cast))
  · have hxD : x ∈ D := by
      by_contra hxD
      exact absurd (hf0 x ⟨hx, hxD⟩) (not_le.2 hfx)
    refine hf ψ hψ x ⟨hxD, hx⟩ ⟨⟨hxD, hx⟩, by rw [heq, max_eq_left hfx.le], ?_⟩
    exact mem_nhdsWithin_of_mem_nhds (by
      filter_upwards [hle] with y hy
      exact (le_max_left _ _).trans hy)

/-! ### Volumes of balls -/

theorem volume_real_ball (hd : 1 ≤ d) (x : E d) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = r ^ d * volume.real (ball (0 : E d) 1) := by
  have := nontrivial_E_of_one_le hd
  rw [measureReal_def, measureReal_def, Measure.addHaar_ball _ _ hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _)]

theorem volume_real_ball_pos (hd : 1 ≤ d) (x : E d) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball x r) := by
  have := nontrivial_E_of_one_le hd
  exact ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne

/-! ### Weak Harnack inequality for subharmonic functions -/

/-- **Weak Harnack inequality for subharmonic functions** (the Laplacian case of De Silva–Savin,
Theorem 1.2). If `φ` is continuous and viscosity subharmonic on `U ⊇ closedBall x s`, `φ ≤ m`
(`m ≥ 0`) on `ball x s`, and `φ ≤ 0` on a measurable `A ⊆ ball x s` with
`|A| ≥ θ |ball x s|`, then `φ x ≤ (1 - θ) m`. -/
theorem IsViscSubharmonicOn.le_of_le_of_nonpos_on (hd : 1 ≤ d) {U : Set (E d)} {φ : E d → ℝ}
    (hφ : IsViscSubharmonicOn φ U) (hφc : ContinuousOn φ U) {x : E d} {s : ℝ} (hs : 0 < s)
    (hB : closedBall x s ⊆ U) {m : ℝ} (hm : 0 ≤ m) (hle : ∀ y ∈ ball x s, φ y ≤ m)
    {A : Set (E d)} (hA : MeasurableSet A) (hAB : A ⊆ ball x s) (hA0 : ∀ y ∈ A, φ y ≤ 0)
    {θ : ℝ} (hθ : θ * volume.real (ball x s) ≤ volume.real A) :
    φ x ≤ (1 - θ) * m := by
  have h1 := hφ.le_setIntegral_ball (μ := volume) hd hφc hs hB
  set V := volume.real (ball x s)
  have hV : 0 < V := volume_real_ball_pos hd x hs
  set g : E d → ℝ := fun y ↦ m - A.indicator (fun _ ↦ m) y
  have hint : IntegrableOn φ (ball x s) volume :=
    ((hφc.mono hB).integrableOn_compact (isCompact_closedBall x s)).mono_set ball_subset_closedBall
  have hgint : IntegrableOn g (ball x s) volume :=
    (integrableOn_const measure_ball_lt_top.ne).sub
      ((integrableOn_const measure_ball_lt_top.ne).indicator hA)
  have h2 : ∫ y in ball x s, φ y ≤ ∫ y in ball x s, g y := by
    refine setIntegral_mono_on hint hgint measurableSet_ball fun y hy ↦ ?_
    by_cases hyA : y ∈ A
    · simp [g, indicator_of_mem hyA, hA0 y hyA]
    · simp [g, indicator_of_notMem hyA, hle y hy]
  have h3 : ∫ y in ball x s, g y = V * m - volume.real A * m := by
    simp only [g]
    rw [integral_sub (integrableOn_const measure_ball_lt_top.ne)
      ((integrableOn_const measure_ball_lt_top.ne).indicator hA), setIntegral_const,
      setIntegral_indicator hA, setIntegral_const, inter_eq_right.2 hAB, smul_eq_mul,
      smul_eq_mul]
  have h4 : V * φ x ≤ V * ((1 - θ) * m) := by nlinarith
  exact le_of_mul_le_mul_left h4 hV

end EllipticBernoulli
