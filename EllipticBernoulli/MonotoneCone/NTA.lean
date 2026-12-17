/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Harmonic.BoundaryHarnackBasic
public import EllipticBernoulli.MonotoneCone.NTAChain
public import EllipticBernoulli.Defs.Variational
import EllipticBernoulli.MonotoneCone.NTACompact
import EllipticBernoulli.MonotoneCone.Toolkit
import EllipticBernoulli.Singular.Density
import EllipticBernoulli.Viscosity.Basic

/-!
# The positive phase of a minimizer is an NTA patch

Let `d ≥ 2`. `exists_isNTAPatch`: there are `M ≥ 2`, `N : ℝ → ℕ` and `K ≥ 1` depending only on
`d` such that, if `u ≥ 0` is a continuous local minimizer of
`J(v, B) = ∫_B |∇v|² + |{v > 0} ∩ B|` in the open set `U` and `B̄_{K R}(x₀) ⊆ U`, then
`{u > 0}` satisfies the NTA conditions of Jerison–Kenig at its boundary points in `B_R(x₀)`, at
scales `< R`: `IsNTAPatch (posSet u U) x₀ R M N`. No monotonicity is needed.

* Corkscrew: interior non-degeneracy and the Lipschitz bound (`exists_corkscrew`).
* Density of the complement: `exists_volume_zero_inter_ball_ge`.
* Harnack chains: at a bounded ratio by compactness (`exists_tubePolygon`); for arbitrary
  ratios along a dyadic ladder of corkscrew points (`exists_ladder`), as in Jerison–Kenig,
  *Boundary behavior of harmonic functions in non-tangentially accessible domains*, Adv. Math.
  46 (1982), §3.

The NTA property of the positive phase is De Silva, *Existence and regularity of monotone solutions
to a free boundary problem*, Amer. J. Math. 131 (2009), §5 (for viscosity solutions,
via the Alt–Caffarelli–Friedman formula); here the Harnack chains come from compactness and the
connectedness of the positive phase of global minimizers, with non-explicit constants.
-/

open Set Metric MeasureTheory

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- **Corkscrew ladder.** Let `z` be a nearest point of `Dᶜ` to `x`, `t = |x - z|`, and assume
the corkscrew condition at `z` (constant `c ≤ 1`) and Harnack polygons at ratio `6 / c` (with
constants `M₀, N₀, Λ`). Then for every `J` there is a corkscrew point `A` of `z` at scale
`r = 2^J · 2t` joined to `x` by a polygon with `(J + 1) N₀` sides of length `≤ N₀ c r` and tube
`c t / M₀` in `D`. -/
theorem exists_ladder {D U : Set (E d)} {c M₀ Λ : ℝ} {N₀ : ℕ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hΛ : 1 ≤ Λ) {x z : E d} {t : ℝ} (ht : 0 < t) (hxt : ball x t ⊆ D) (hxz : dist x z = t)
    (hcork : ∀ r, 0 < r → closedBall z (2 * r) ⊆ U → ∃ y, ball y (c * r) ⊆ D ∩ ball z r)
    (hcomp : ∀ x₁ x₂ : E d, ∀ s, 0 < s → ball x₁ s ⊆ D → ball x₂ s ⊆ D →
      dist x₁ x₂ ≤ 6 / c * s → closedBall x₁ (Λ * s) ⊆ U →
      ∃ p : ℕ → E d, p 0 = x₁ ∧ p N₀ = x₂ ∧ IsTubePolygon D (s / M₀) (N₀ * s) N₀ p)
    (hM₀ : 1 ≤ M₀) (J : ℕ) (hU : closedBall z ((2 + Λ) * (2 ^ J * (2 * t))) ⊆ U) :
    ∃ A, ball A (c * (2 ^ J * (2 * t))) ⊆ D ∧ dist A z < 2 ^ J * (2 * t) ∧
      ∃ p : ℕ → E d, p 0 = x ∧ p ((J + 1) * N₀) = A ∧
        IsTubePolygon D (c * t / M₀) (N₀ * (c * (2 ^ J * (2 * t)))) ((J + 1) * N₀) p := by
  have hM₀0 : 0 < M₀ := by linarith
  have h6 : ∀ s : ℝ, 6 * s = 6 / c * (c * s) := fun s ↦ by field_simp
  induction J with
  | zero =>
    simp only [pow_zero, one_mul, zero_add] at hU ⊢
    obtain ⟨A, hA⟩ := hcork (2 * t) (by positivity)
      ((closedBall_subset_closedBall (by nlinarith)).trans hU)
    have hAz : dist A z < 2 * t := mem_ball.1 (hA (mem_ball_self (by positivity))).2
    refine ⟨A, fun y hy ↦ (hA hy).1, hAz, ?_⟩
    obtain ⟨p, hp0, hpN, hp⟩ := hcomp x A (c * t) (by positivity)
      ((ball_subset_ball (by nlinarith)).trans hxt)
      ((ball_subset_ball (by nlinarith)).trans fun y hy ↦ (hA hy).1)
      (by rw [← h6]; linarith [dist_triangle x z A, dist_comm A z])
      (fun y hy ↦ hU (by
        have : Λ * (c * t) ≤ Λ * t := by gcongr; nlinarith
        rw [mem_closedBall] at hy ⊢
        nlinarith [dist_triangle y x z]))
    exact ⟨p, hp0, by simpa using hpN, hp.mono le_rfl le_rfl
      (mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _))⟩
  | succ J ih =>
    set r := 2 ^ J * (2 * t) with hr
    have hr0 : 0 < r := by positivity
    have hrt : t ≤ r := by
      have : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ (by norm_num)
      nlinarith
    have hr' : 2 ^ (J + 1) * (2 * t) = 2 * r := by rw [pow_succ]; ring
    rw [hr'] at hU ⊢
    obtain ⟨A, hAD, hAz, p, hp0, hpN, hp⟩ :=
      ih ((closedBall_subset_closedBall (by nlinarith)).trans hU)
    obtain ⟨A', hA'⟩ := hcork (2 * r) (by positivity)
      ((closedBall_subset_closedBall (by nlinarith)).trans hU)
    have hA'z : dist A' z < 2 * r := mem_ball.1 (hA' (mem_ball_self (by positivity))).2
    refine ⟨A', fun y hy ↦ (hA' hy).1, hA'z, ?_⟩
    obtain ⟨p', hp'0, hp'N, hp'⟩ := hcomp A A' (c * r) (by positivity) hAD
      ((ball_subset_ball (by nlinarith)).trans fun y hy ↦ (hA' hy).1)
      (by rw [← h6]; linarith [dist_triangle A z A', dist_comm A' z])
      (fun y hy ↦ hU (by
        have : Λ * (c * r) ≤ Λ * r := by gcongr; nlinarith
        rw [mem_closedBall] at hy ⊢
        nlinarith [dist_triangle y A z]))
    have hN0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
    have hcr := mul_pos hc hr0
    have hcat := (hp.mono (r' := c * t / M₀) (ℓ' := N₀ * (c * (2 * r))) le_rfl le_rfl
      (mul_le_mul_of_nonneg_left (by linarith) hN0)).cat
      (hp'.mono (r' := c * t / M₀) (ℓ' := N₀ * (c * (2 * r))) le_rfl (by gcongr)
        (mul_le_mul_of_nonneg_left (by linarith) hN0))
      (by rw [hp'0, hpN])
    refine ⟨catSeq p ((J + 1) * N₀) p', by rw [catSeq_of_le (Nat.zero_le _), hp0], ?_, ?_⟩
    · rw [show (J + 1 + 1) * N₀ = (J + 1) * N₀ + N₀ by ring, catSeq_add (by rw [hp'0, hpN]),
        hp'N]
    · rwa [show (J + 1 + 1) * N₀ = (J + 1) * N₀ + N₀ by ring]


/-- A tube polygon gives a chain of exactly `N` steps, as in `IsNTAPatch.chain`. -/
private theorem chain_of_polygon {D : Set (E d)} {ε M ℓ : ℝ} {n k N : ℕ} {p : ℕ → E d}
    {x₁ x₂ : E d} (hε : 0 < ε) (hM : 0 < M) (h : IsTubePolygon D (ε / M) ℓ n p) (hn : 0 < n)
    (hk : 0 < k) (hℓk : ℓ / k < ε / (2 * M)) (hnk : n * k ≤ N) (h0 : p 0 = x₁)
    (hN : p n = x₂) :
    ∃ y : Fin (N + 1) → E d, y 0 = x₁ ∧ y (Fin.last _) = x₂ ∧ (∀ i, ball (y i) (ε / M) ⊆ D) ∧
      ∀ i : Fin N, dist (y i.castSucc) (y i.succ) < ε / (2 * M) := by
  obtain ⟨y, hy0, hyn, hy⟩ := h.exists_isBallChain hn hk hℓk
  obtain ⟨z, hz0, hzN, hz⟩ := hy.exists_fin (by positivity) hnk
  exact ⟨z, by rw [hz0, hy0, h0], by rw [hzN, hyn, hN], hz⟩

/-- One corkscrew ladder, from `x` up to a scale `r ∈ (4L, 8L]`. -/
private theorem exists_ladder_scale {D U : Set (E d)} {c M₀ Λ R ε L C : ℝ} {N₀ : ℕ}
    {x₀ x : E d} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ) (hM₀ : 1 ≤ M₀) (hR : 0 < R)
    (hDo : IsOpen D) (hne : Dᶜ.Nonempty) (hx : x ∈ D ∩ ball x₀ R) (hε : 0 < ε) {t : ℝ}
    (htdef : t = infDist x Dᶜ) (hεt : ε < t) (htL : t < 2 * L) (hLR : L < 2 * R)
    (hCε : L < C * ε) (hBK : ∀ ρ, ρ ≤ 40 * (Λ + 3) * R → closedBall x₀ ρ ⊆ U)
    (hcork' : ∀ z ∈ closure D, ∀ r, 0 < r → closedBall z (2 * r) ⊆ U →
        ∃ y, ball y (c * r) ⊆ D ∩ ball z r)
    (hcomp' : ∀ x₁ x₂ : E d, ∀ s, 0 < s → ball x₁ s ⊆ D → ball x₂ s ⊆ D →
      dist x₁ x₂ ≤ 6 / c * s → closedBall x₁ (Λ * s) ⊆ U →
      ∃ p : ℕ → E d, p 0 = x₁ ∧ p N₀ = x₂ ∧ IsTubePolygon D (s / M₀) (N₀ * s) N₀ p) :
    ∃ J : ℕ, J ≤ ⌈2 * C⌉₊ + 1 ∧ ∃ r, 4 * L < r ∧ r ≤ 8 * L ∧ ∃ A, ball A (c * r) ⊆ D ∧
      dist A x < r + 2 * L ∧ ∃ p : ℕ → E d, p 0 = x ∧ p ((J + 1) * N₀) = A ∧
        IsTubePolygon D (c * t / M₀) (N₀ * (c * r)) ((J + 1) * N₀) p := by
  have ht0 : 0 < t := hε.trans hεt
  obtain ⟨z, hzF, hxz⟩ := exists_mem_frontier_dist_eq_infDist hDo hne hx.1
  rw [← htdef] at hxz
  have hxt : ball x t ⊆ D := htdef ▸ ball_infDist_compl_subset D x
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := 4 * L / (2 * t)) (y := (2 : ℝ))
    (by rw [le_div_iff₀ (by positivity)]; linarith) one_lt_two
  rw [le_div_iff₀ (by positivity)] at hn1
  rw [div_lt_iff₀ (by positivity)] at hn2
  have hnC : (n : ℝ) < 2 * C := by
    have h1 : (n : ℝ) < 2 ^ n := by exact_mod_cast n.lt_two_pow_self
    have h2 : (2 : ℝ) ^ n * (2 * t) < 2 * C * (2 * t) := by nlinarith
    have h3 : (2 : ℝ) ^ n < 2 * C := lt_of_mul_lt_mul_right h2 (by positivity)
    linarith
  have hnle : n ≤ ⌈2 * C⌉₊ := by
    have := Nat.le_ceil (2 * C)
    exact_mod_cast (show (n : ℝ) ≤ ⌈2 * C⌉₊ by linarith)
  have hr8 : 2 ^ (n + 1) * (2 * t) ≤ 8 * L := by rw [pow_succ]; nlinarith
  have hr4 : 4 * L < 2 ^ (n + 1) * (2 * t) := hn2
  generalize hr : 2 ^ (n + 1) * (2 * t) = r at hr8 hr4
  have hxR : dist z x₀ < 5 * R := by
    linarith [dist_triangle z x x₀, dist_comm x z, mem_ball.1 hx.2]
  have hR1 : (2 + Λ) * r ≤ (2 + Λ) * (16 * R) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hR2 : (2 + Λ) * (16 * R) + 5 * R ≤ 40 * (Λ + 3) * R := by nlinarith
  have hUz : closedBall z ((2 + Λ) * r) ⊆ U := fun y hy ↦ hBK _ le_rfl (by
    rw [mem_closedBall] at hy ⊢
    linarith [dist_triangle y z x₀])
  rw [← hr] at hUz
  obtain ⟨A, hAD, hAz, p, hp0, hpN, hp⟩ := exists_ladder hc hc1 hΛ ht0 hxt hxz
    (hcork' z (frontier_subset_closure hzF)) hcomp' hM₀ (n + 1) hUz
  rw [hr] at hAD hAz hp
  refine ⟨n + 1, by omega, r, hr4, hr8, A, hAD, ?_, p, hp0, hpN, hp⟩
  linarith [dist_triangle A z x, dist_comm x z]

/-- **The positive phase of a minimizer is an NTA patch.** For `2 ≤ d` there are `M ≥ 2`,
`N : ℝ → ℕ` and `K ≥ 1` depending only on `d` such that: if `u ≥ 0` is a continuous local
minimizer (`Q ≡ 1`) in the open set `U`, `R > 0` and `B̄_{K R}(x₀) ⊆ U`, then
`IsNTAPatch (posSet u U) x₀ R M N`. -/
theorem exists_isNTAPatch (hd : 2 ≤ d) :
    ∃ M : ℝ, 2 ≤ M ∧ ∃ N : ℝ → ℕ, ∃ K : ℝ, 1 ≤ K ∧
      ∀ (U : Set (E d)) (u : E d → ℝ) (x₀ : E d) (R : ℝ), IsOpen U → ContinuousOn u U →
        (∀ y ∈ U, 0 ≤ u y) → IsLocalEnergyMinimizer U (fun _ ↦ 1) u → 0 < R →
        closedBall x₀ (K * R) ⊆ U → IsNTAPatch (posSet u U) x₀ R M N := by
  obtain ⟨c₀, hc₀, hcork⟩ := exists_corkscrew hd
  set c := min c₀ 1 with hcdef
  have hc : 0 < c := lt_min hc₀ one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hcc₀ : c ≤ c₀ := min_le_left _ _
  obtain ⟨M₀, hM₀, N₀, hN₀, Λ, hΛ, hcomp⟩ :=
    exists_tubePolygon hd (C₀ := 6 / c) (by rw [le_div_iff₀ hc]; linarith)
  obtain ⟨cD, hcD, hdens⟩ := exists_volume_zero_inter_ball_ge hd
  set ω : ℝ := volume.real (ball (0 : E d) 1) with hω
  set M : ℝ := max (max 2 (M₀ / c)) (max (1 / c) (ω / cD)) with hMdef
  have hM2 : 2 ≤ M := le_max_of_le_left (le_max_left _ _)
  have hM0 : 0 < M := by linarith
  have hMM₀ : M₀ / c ≤ M := le_max_of_le_left (le_max_right _ _)
  have hMc : 1 / c ≤ M := le_max_of_le_right (le_max_left _ _)
  have hMω : ω / cD ≤ M := le_max_of_le_right (le_max_right _ _)
  have hN₀1 : (1 : ℝ) ≤ N₀ := by exact_mod_cast hN₀
  refine ⟨M, hM2, fun C ↦ ((2 * (⌈2 * C⌉₊ + 2) + 1) * N₀) * (⌈16 * N₀ * C * M⌉₊ + 1),
    40 * (Λ + 3), by nlinarith, ?_⟩
  intro U u x₀ R hU hcu hnn hmin hR hB
  set D := posSet u U with hD
  have hDo : IsOpen D := isOpen_posSet hU hcu
  have hBK : ∀ ρ, ρ ≤ 40 * (Λ + 3) * R → closedBall x₀ ρ ⊆ U := fun ρ hρ ↦
    (closedBall_subset_closedBall hρ).trans hB
  have hsub2 : ∀ Q ∈ ball x₀ R, ∀ r, r < R → closedBall Q (2 * r) ⊆ U := fun Q hQ r hr y hy ↦
    hBK (3 * R) (by nlinarith) (by
      rw [mem_closedBall] at hy ⊢; linarith [dist_triangle y Q x₀, mem_ball.1 hQ])
  refine ⟨hDo, ?_, ?_, ?_⟩
  · -- corkscrew
    intro Q hQ r hr hrR
    obtain ⟨y, hy, -⟩ := hcork U u Q r hU hcu hnn hmin (frontier_subset_closure hQ.1) hr
      (hsub2 Q hQ.2 r hrR)
    refine ⟨y, (hy (mem_ball_self (by positivity))).2,
      (ball_subset_ball ?_).trans fun w hw ↦ (hy hw).1⟩
    calc r / M ≤ r / (1 / c) := div_le_div_of_nonneg_left hr.le (by positivity) hMc
      _ = c * r := by field_simp
      _ ≤ c₀ * r := by gcongr
  · -- density
    intro Q hQ r hr hrR
    have hQU : Q ∈ U := hBK R (by nlinarith) (ball_subset_closedBall hQ.2)
    have h1 := hdens U u Q r hU hcu hnn hmin ⟨hQ.1, hQU⟩ hr (hsub2 Q hQ.2 r hrR)
    have h2 : {y | u y = 0} ∩ ball Q r ⊆ ball Q r \ D := fun y ⟨hy0, hyb⟩ ↦ ⟨hyb, fun hyD ↦ by
      rw [mem_ofPred_eq] at hy0
      have := hyD.2; rw [hy0] at this; exact lt_irrefl _ this⟩
    refine le_trans ?_ (h1.trans (measure_mono h2))
    rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (x := Q) (r := r)).ne, ← measureReal_def,
      volume_real_ball_eq (by omega) Q hr.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hω0 : 0 ≤ ω := measureReal_nonneg
    have : M⁻¹ * ω ≤ cD := by
      rw [inv_mul_le_iff₀ hM0]; rw [div_le_iff₀ hcD] at hMω; linarith
    have hrd : 0 ≤ r ^ d := by positivity
    calc M⁻¹ * (r ^ d * ω) = (M⁻¹ * ω) * r ^ d := by ring
      _ ≤ cD * r ^ d := mul_le_mul_of_nonneg_right this hrd
  · -- Harnack chains
    intro ε hε C hC x₁ hx₁ x₂ hx₂ hε₁ hε₂ hd₁₂
    set t₁ := infDist x₁ Dᶜ with ht₁
    set t₂ := infDist x₂ Dᶜ with ht₂
    have hne : Dᶜ.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [ht₁, h, infDist_empty] at hε₁; linarith
    have hb₁ : ball x₁ t₁ ⊆ D := ball_infDist_compl_subset D x₁
    have hb₂ : ball x₂ t₂ ⊆ D := ball_infDist_compl_subset D x₂
    set k : ℕ := ⌈16 * N₀ * C * M⌉₊ + 1 with hk
    have hk0 : 0 < k := Nat.succ_pos _
    have hkC : 16 * N₀ * C * M < k := by
      rw [hk]; push_cast; linarith [Nat.le_ceil (16 * N₀ * C * M)]
    set ℓ : ℝ := 8 * N₀ * C * ε with hℓ
    have hℓk : ℓ / k < ε / (2 * M) := by
      rw [div_lt_div_iff₀ (by exact_mod_cast hk0) (by positivity)]
      have : ℓ * (2 * M) = (16 * N₀ * C * M) * ε := by ring
      rw [this]; exact mul_lt_mul_of_pos_right hkC hε |>.trans_eq (mul_comm _ _)
    have hεM : ε / M ≤ ε / 2 := div_le_div_of_nonneg_left hε.le (by norm_num) hM2
    set L := dist x₁ x₂ with hL
    have hLC : L ≤ ℓ := by
      have : C * ε ≤ 8 * N₀ * C * ε := by nlinarith [mul_pos (by linarith : (0:ℝ) < C) hε]
      linarith
    have hnC1 : 1 ≤ (2 * (⌈2 * C⌉₊ + 2) + 1) * N₀ := by
      have := hN₀; nlinarith
    -- the segment, when one ball is large
    have hseg : ∀ a ρ, ball a ρ ⊆ D → ε < ρ → segment ℝ x₁ x₂ ⊆ closedBall a (ρ / 2) →
        ∃ y : Fin (((2 * (⌈2 * C⌉₊ + 2) + 1) * N₀) * k + 1) → E d, y 0 = x₁ ∧
          y (Fin.last _) = x₂ ∧ (∀ i, ball (y i) (ε / M) ⊆ D) ∧
          ∀ i : Fin (((2 * (⌈2 * C⌉₊ + 2) + 1) * N₀) * k),
            dist (y i.castSucc) (y i.succ) < ε / (2 * M) := by
      intro a ρ haD hερ hsegb
      have hpoly := IsTubePolygon.single (D := D) (r := ε / M) (ℓ := ℓ) hLC fun q hq w hw ↦
        haD (by
          have h1 := mem_closedBall.1 (hsegb hq)
          have h2 := mem_ball.1 hw
          rw [mem_ball]; linarith [dist_triangle w q a])
      exact chain_of_polygon hε hM0 hpoly one_pos hk0 hℓk
        (by rw [one_mul]; exact Nat.le_mul_of_pos_left _ hnC1) (by simp) (by simp)
    by_cases hcase1 : L ≤ t₁ / 2
    · exact hseg x₁ t₁ hb₁ hε₁ ((convex_closedBall _ _).segment_subset
        (mem_closedBall_self (by linarith)) (by rw [mem_closedBall, dist_comm]; exact hcase1))
    by_cases hcase2 : L ≤ t₂ / 2
    · exact hseg x₂ t₂ hb₂ hε₂ ((convex_closedBall _ _).segment_subset
        (by rw [mem_closedBall]; exact hcase2) (mem_closedBall_self (by linarith)))
    push Not at hcase1 hcase2
    -- the ladder case: both points are close to `∂D` relative to `L`
    have hx₁R := mem_ball.1 hx₁.2
    have hx₂R := mem_ball.1 hx₂.2
    have hLR : L < 2 * R := by linarith [dist_triangle x₁ x₀ x₂, dist_comm x₀ x₂]
    have hCε : L < C * ε := hd₁₂
    have ht₁0 : 0 < t₁ := hε.trans hε₁
    have ht₂0 : 0 < t₂ := hε.trans hε₂
    have hL0 : 0 < L := by linarith
    have hcork' : ∀ z ∈ closure D, ∀ r, 0 < r → closedBall z (2 * r) ⊆ U →
        ∃ y, ball y (c * r) ⊆ D ∩ ball z r := fun z hz r hr hzr ↦ by
      obtain ⟨y, hy, -⟩ := hcork U u z r hU hcu hnn hmin hz hr hzr
      exact ⟨y, (ball_subset_ball (by gcongr)).trans hy⟩
    have hcomp' : ∀ x₁ x₂ : E d, ∀ s, 0 < s → ball x₁ s ⊆ D → ball x₂ s ⊆ D →
        dist x₁ x₂ ≤ 6 / c * s → closedBall x₁ (Λ * s) ⊆ U →
        ∃ p : ℕ → E d, p 0 = x₁ ∧ p N₀ = x₂ ∧ IsTubePolygon D (s / M₀) (N₀ * s) N₀ p :=
      fun x₁ x₂ s hs h₁ h₂ h₁₂ hB' ↦ hcomp U u x₁ x₂ s hU hcu hnn hmin hs h₁ h₂ h₁₂ hB'
    obtain ⟨J₁, hJ₁, r₁, hr₁4, hr₁8, A₁, hA₁D, hA₁x, p₁, hp₁0, hp₁N, hp₁⟩ :=
      exists_ladder_scale hc hc1 hΛ hM₀ hR hDo hne hx₁ hε rfl hε₁ (by linarith) hLR hCε hBK
        hcork' hcomp'
    obtain ⟨J₂, hJ₂, r₂, hr₂4, hr₂8, A₂, hA₂D, hA₂x, p₂, hp₂0, hp₂N, hp₂⟩ :=
      exists_ladder_scale hc hc1 hΛ hM₀ hR hDo hne hx₂ hε rfl hε₂ (by linarith) hLR hCε hBK
        hcork' hcomp'
    -- the top link
    have hc4L : 0 < c * (4 * L) := by positivity
    obtain ⟨p₃, hp₃0, hp₃N, hp₃⟩ := hcomp' A₁ A₂ (c * (4 * L)) hc4L
      ((ball_subset_ball (by gcongr)).trans hA₁D) ((ball_subset_ball (by gcongr)).trans hA₂D)
      (by
        rw [show 6 / c * (c * (4 * L)) = 24 * L by field_simp; ring]
        linarith [dist_triangle A₁ x₁ A₂, dist_triangle x₁ x₂ A₂, dist_comm A₂ x₂])
      (fun y hy ↦ hBK _ le_rfl (by
        rw [mem_closedBall] at hy ⊢
        have h1 : c * (4 * L) ≤ 8 * R := by
          have := mul_le_of_le_one_left (by linarith : (0 : ℝ) ≤ 4 * L) hc1; linarith
        have h2 : Λ * (c * (4 * L)) ≤ Λ * (8 * R) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
        have h3 : Λ * (8 * R) + 21 * R ≤ 40 * (Λ + 3) * R := by nlinarith
        linarith [dist_triangle y A₁ x₁, dist_triangle y x₁ x₀]))
    -- concatenation
    have hN0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
    have hr : c * ε / M₀ ≤ c * (4 * L) / M₀ := by gcongr; linarith
    have hCε0 : 0 < C * ε := mul_pos (by linarith) hε
    have hℓ₁ : ∀ r', r' ≤ 8 * L → N₀ * (c * r') ≤ ℓ := fun r' hr' ↦ by
      have h1 : c * r' ≤ 8 * (C * ε) := by
        rcases le_total 0 r' with h | h
        · have := mul_le_of_le_one_left h hc1; linarith
        · have := mul_nonpos_of_nonneg_of_nonpos hc.le h; linarith
      calc (N₀ : ℝ) * (c * r') ≤ N₀ * (8 * (C * ε)) := mul_le_mul_of_nonneg_left h1 hN0
        _ = ℓ := by rw [hℓ]; ring
    have q₁ := hp₁.mono (r' := c * ε / M₀) (ℓ' := ℓ) le_rfl (by gcongr) (hℓ₁ r₁ hr₁8)
    have q₂ := (hp₂.mono (r' := c * ε / M₀) (ℓ' := ℓ) le_rfl (by gcongr) (hℓ₁ r₂ hr₂8)).rev
    have q₃ := hp₃.mono (r' := c * ε / M₀) (ℓ' := ℓ) le_rfl hr (hℓ₁ (4 * L) (by linarith))
    set n₁ := (J₁ + 1) * N₀
    set n₂ := (J₂ + 1) * N₀
    have h13 : p₃ 0 = p₁ n₁ := by rw [hp₃0, hp₁N]
    have h132 : p₂ (n₂ - 0) = catSeq p₁ n₁ p₃ (n₁ + N₀) := by
      rw [catSeq_add h13, hp₃N, Nat.sub_zero, hp₂N]
    have hall := (q₁.cat q₃ h13).cat q₂ h132
    have hεcM : ε / M ≤ c * ε / M₀ := by
      calc ε / M ≤ ε / (M₀ / c) := div_le_div_of_nonneg_left hε.le (by positivity) hMM₀
        _ = c * ε / M₀ := by field_simp
    refine chain_of_polygon hε hM0 (hall.mono le_rfl hεcM le_rfl) (by positivity) hk0 hℓk ?_
      (by rw [catSeq_of_le (Nat.zero_le _), catSeq_of_le (Nat.zero_le _), hp₁0]) ?_
    · refine Nat.mul_le_mul_right _ ?_
      have : n₁ + N₀ + n₂ = (J₁ + J₂ + 3) * N₀ := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (by omega)
    · rw [catSeq_add h132, Nat.sub_self, hp₂0]

end EllipticBernoulli
