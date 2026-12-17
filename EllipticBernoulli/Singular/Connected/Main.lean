/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Statements.Singular
import EllipticBernoulli.Singular.Connected.Homogeneous
import EllipticBernoulli.Singular.Connected.ZeroLimit
import EllipticBernoulli.Singular.Component
import EllipticBernoulli.Singular.Density
import EllipticBernoulli.Singular.Lipschitz
import EllipticBernoulli.TwoPhase.Rescaling
import EllipticBernoulli.TwoPhase.Rescaling.Homogeneity
import EllipticBernoulli.TwoPhase.Regularity
import EllipticBernoulli.TwoPhase.Weiss
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Connectedness of the positive phase of a global minimizer

`posSetPreconnected : PosSetPreconnectedStatement`: for `d ≥ 2`, the positive phase `{u > 0}` of a
continuous, non-negative global minimizer of `J(v; B) = ∫_B |∇v|² + 1_{v>0}` in `ℝᵈ` is
preconnected (Edelen–Spolaor–Velichkov, Theorem 2.3).

## Proof

Suppose `p, q ∈ {u > 0}` lie in different components `Ω₁ ∋ p`, `Ω₂ ∋ q`.
1. A point `x₀ ∈ ∂Ω₁` is a free-boundary point; so `u` is globally Lipschitz (universal Lipschitz
   bound) and `|{u = 0} ∩ B_r(x₀)| ≥ c rᵈ` for every `r > 0` (density of the zero phase).
2. Blow-down `f_k = u_{x₀,R_k}`, `R_k → ∞`: along a subsequence, `f_k → f₀` locally uniformly,
   where `f₀ ≥ 0` is Lipschitz, `1`-homogeneous (Weiss monotonicity) and harmonic on `{f₀ > 0}`.
   The zero-phase density passes to the limit, `|{f₀ = 0} ∩ B̄₁| ≥ c`, so by the homogeneous case
   `{f₀ > 0}` is connected. Minimality of `f₀` is never used.
3. Positive-phase balls in `Ω₁` (at `x₀`) and in `Ω₂` (at `q`) of radius comparable to `R_k`
   rescale to balls `B_c(a_k)`, `B_c(b_k) ⊆ B₃` on which `f_k ≥ c`; along a further subsequence
   `a_k → a`, `b_k → b`, and `f₀ ≥ c` near `a` and `b`.
4. A compact connected `K ⊆ {f₀ > 0}` contains a path from `a` to `b` and the balls
   `B̄_{c/2}(a)`, `B̄_{c/2}(b)`. By uniform convergence, for large `k`, `f_k > 0` on `K` and
   `a_k, b_k ∈ K`; so `x₀ + R_k K` is a connected subset of `{u > 0}` meeting `Ω₁` and `Ω₂`.

## References

* N. Edelen, L. Spolaor, B. Velichkov, *A strong maximum principle for minimizers of the one-phase
  Bernoulli problem*, Indiana Univ. Math. J. 73 (2024); arXiv:2205.00401.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped ENNReal NNReal

namespace EllipticBernoulli

variable {d : ℕ}

/-- In an open preconnected set `P` of `ℝᵈ`, two closed balls in `P` lie in a compact
preconnected subset of `P`. -/
private theorem exists_isCompact_isPreconnected {P : Set (E d)} (hPo : IsOpen P)
    (hP : IsPreconnected P) {a b : E d} {r : ℝ} (har : closedBall a r ⊆ P)
    (hbr : closedBall b r ⊆ P) (hr : 0 ≤ r) :
    ∃ K, IsCompact K ∧ IsPreconnected K ∧ K ⊆ P ∧ closedBall a r ⊆ K ∧ closedBall b r ⊆ K := by
  have ha : a ∈ P := har (mem_closedBall_self hr)
  have hb : b ∈ P := hbr (mem_closedBall_self hr)
  have hpc : IsPathConnected P := (hPo.isConnected_iff_isPathConnected).1 ⟨⟨a, ha⟩, hP⟩
  have hj := hpc.joinedIn a ha b hb
  set γ := hj.somePath
  refine ⟨range γ ∪ closedBall a r ∪ closedBall b r,
    ((isCompact_range γ.continuous).union (isCompact_closedBall a r)).union
      (isCompact_closedBall b r), ?_, ?_, fun z hz ↦ Or.inl (Or.inr hz), fun z hz ↦ Or.inr hz⟩
  · have h1 : IsPreconnected (range γ ∪ closedBall a r) :=
      (isConnected_range γ.continuous).isPreconnected.union a ⟨0, γ.source⟩
        (mem_closedBall_self hr) (convex_closedBall a r).isPreconnected
    exact h1.union b (Or.inl ⟨1, γ.target⟩) (mem_closedBall_self hr)
      (convex_closedBall b r).isPreconnected
  · rintro z ((⟨t, rfl⟩ | hz) | hz)
    · exact hj.somePath_mem t
    · exact har hz
    · exact hbr hz

/-- A ball of `{u ≥ c R}` rescales to a ball of `{u_{x₀,R} ≥ c}`. -/
private theorem le_blowup_of_ball {u : E d → ℝ} {x₀ y : E d} {R c : ℝ} (hR : 0 < R)
    (hy : ∀ z ∈ ball y (c * R), c * R ≤ u z) {z : E d} (hz : dist z (R⁻¹ • (y - x₀)) < c) :
    c ≤ blowup u x₀ R z := by
  rw [blowup, le_div_iff₀ hR]
  refine hy _ ?_
  rw [mem_ball, dist_eq_norm, show x₀ + R • z - y = R • (z - R⁻¹ • (y - x₀)) by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]; abel, norm_smul,
    Real.norm_eq_abs, abs_of_pos hR, ← dist_eq_norm, mul_comm c]
  exact mul_lt_mul_of_pos_left hz hR

private theorem add_smul_inv_smul {x₀ y : E d} {R : ℝ} (hR : 0 < R) :
    x₀ + R • (R⁻¹ • (y - x₀)) = y := by
  rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]

/-- **Connectedness of the positive phase** (Edelen–Spolaor–Velichkov (2024), Theorem 2.3). For
`d ≥ 2`, the positive phase of a continuous, non-negative global minimizer of
`J(v; B) = ∫_B |∇v|² + 1_{v>0}` in `ℝᵈ` is preconnected. -/
public theorem posSetPreconnected : PosSetPreconnectedStatement := by
  intro d hd u hu hnn hmin
  have hd1 : 1 ≤ d := by omega
  set F : Set (E d) := {x | 0 < u x} with hFdef
  have hFo : IsOpen F := isOpen_lt continuous_const hu
  have hFeq : posSet u univ = F := by ext; simp [posSet, hFdef]
  refine isPreconnected_of_forall_mem_connectedComponentIn fun p hp q hq ↦ ?_
  by_contra hqp
  set Ω₁ := connectedComponentIn F p with hΩ₁
  have hΩ₁o : IsOpen Ω₁ := hFo.connectedComponentIn
  -- Step 1: a free-boundary point on `∂Ω₁`
  obtain ⟨x₀, hx₀⟩ : (frontier Ω₁).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rcases isClopen_iff.1 (isClopen_iff_frontier_eq_empty.2 h) with h1 | h1
    · have := mem_connectedComponentIn hp
      rw [← hΩ₁, h1] at this
      exact this
    · exact hqp (h1 ▸ mem_univ q)
  have hx₀cl : x₀ ∈ closure Ω₁ := frontier_subset_closure hx₀
  have hux₀ : u x₀ = 0 := by
    refine le_antisymm (not_lt.1 fun h ↦ ?_) (hnn x₀)
    have := mem_connectedComponentIn_of_mem_closure hFo hx₀cl h
    rw [hΩ₁o.frontier_eq] at hx₀
    exact hx₀.2 this
  have hfb : x₀ ∈ freeBoundary u univ := by
    refine ⟨?_, mem_univ _⟩
    rw [hFeq, hFo.frontier_eq]
    exact ⟨closure_mono (connectedComponentIn_subset _ _) hx₀cl, fun h ↦ by
      have : 0 < u x₀ := h
      linarith⟩
  obtain ⟨C, hC⟩ := IsLocalEnergyMinimizer.lipschitzWith_of_exists_zero (d := d) hd1
  have hL : LipschitzWith C u := hC u hu hnn hmin ⟨x₀, hux₀⟩
  obtain ⟨cD, hcD, hDens⟩ := exists_volume_zero_inter_ball_ge hd
  obtain ⟨cB, hcB, hBall⟩ := exists_ball_subset_component hd
  -- radii
  set R : ℕ → ℝ := fun k ↦ (k : ℝ) + 1 + dist q x₀ with hRdef
  have hR : ∀ k, 0 < R k := fun k ↦ by positivity
  have hqR : ∀ k, dist q x₀ < R k := fun k ↦ by simp only [hRdef]; linarith [k.cast_nonneg (α := ℝ)]
  have hRtop : Tendsto R atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
  -- rescaled zero-phase density
  have hDens' : ∀ k, ENNReal.ofReal cD ≤
      volume ({y | blowup u x₀ (R k) y = 0} ∩ ball (0 : E d) 1) := by
    intro k
    have h1 := hDens univ u x₀ (R k) isOpen_univ hu.continuousOn (fun y _ ↦ hnn y) hmin hfb
      (hR k) (subset_univ _)
    rw [← volume_blowup_zero_inter_ball u x₀ (hR k), ENNReal.ofReal_mul hcD.le, mul_comm] at h1
    exact (ENNReal.mul_le_mul_iff_right (by simpa using pow_pos (hR k) d)
      ENNReal.ofReal_ne_top).1 h1
  -- Step 3: positive-phase balls
  have hball₁ : ∀ k, ∃ y, ball y (cB * R k) ⊆ Ω₁ ∩ ball x₀ (R k) ∧
      ∀ z ∈ ball y (cB * R k), cB * R k ≤ u z := by
    intro k
    have h := hBall univ u p x₀ (R k) isOpen_univ hu.continuousOn (fun y _ ↦ hnn y) hmin
      (by rw [hFeq]; exact hx₀cl) (hR k) (subset_univ _)
    rwa [hFeq] at h
  have hball₂ : ∀ k, ∃ y, ball y (cB * R k) ⊆ connectedComponentIn F q ∩ ball q (R k) ∧
      ∀ z ∈ ball y (cB * R k), cB * R k ≤ u z := by
    intro k
    have h := hBall univ u q q (R k) isOpen_univ hu.continuousOn (fun y _ ↦ hnn y) hmin
      (by rw [hFeq]; exact subset_closure (mem_connectedComponentIn hq)) (hR k) (subset_univ _)
    rwa [hFeq] at h
  choose y₁ hy₁ hy₁' using hball₁
  choose y₂ hy₂ hy₂' using hball₂
  have hy₁c : ∀ k, y₁ k ∈ ball (y₁ k) (cB * R k) := fun k ↦ mem_ball_self (by
    have := hR k; positivity)
  have hy₂c : ∀ k, y₂ k ∈ ball (y₂ k) (cB * R k) := fun k ↦ mem_ball_self (by
    have := hR k; positivity)
  set a : ℕ → E d := fun k ↦ (R k)⁻¹ • (y₁ k - x₀) with hadef
  set b : ℕ → E d := fun k ↦ (R k)⁻¹ • (y₂ k - x₀) with hbdef
  have hnorm : ∀ k (y : E d), dist y x₀ < 2 * R k → (R k)⁻¹ • (y - x₀) ∈ closedBall (0 : E d) 2 :=
    fun k y hy ↦ by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hR k),
        ← dist_eq_norm, inv_mul_le_iff₀ (hR k)]
      linarith
  have ha2 : ∀ k, a k ∈ closedBall (0 : E d) 2 := fun k ↦ hnorm k _ (by
    have := ((hy₁ k) (hy₁c k)).2
    rw [mem_ball] at this
    linarith [hR k])
  have hb2 : ∀ k, b k ∈ closedBall (0 : E d) 2 := fun k ↦ hnorm k _ (by
    have := ((hy₂ k) (hy₂c k)).2
    rw [mem_ball] at this
    linarith [dist_triangle (y₂ k) q x₀, hqR k])
  -- Step 2: blow-down
  set f : ℕ → E d → ℝ := fun k ↦ blowup u x₀ (R k) with hfdef
  have hf : ∀ k, LipschitzWith C (f k) := fun k ↦ lipschitzWith_blowup hL x₀ (hR k)
  have hf0 : ∀ k, f k 0 = 0 := fun k ↦ by simp [hfdef, blowup, hux₀]
  have hfnn : ∀ k x, 0 ≤ f k x := fun k x ↦ div_nonneg (hnn _) (hR k).le
  have hpos : ∀ k, HarmonicOnNhd (f k) {x | 0 < f k x} := fun k ↦
    harmonicOnNhd_blowup_posSet (hmin.harmonicOnNhd_posSet hL) x₀ (hR k)
  have hneg : ∀ k, HarmonicOnNhd (f k) {x | f k x < 0} := fun k ↦
    harmonicOnNhd_blowup_negSet (hmin.harmonicOnNhd_negSet hL) x₀ (hR k)
  obtain ⟨φ, hφ, f₀, hf₀L, hconv, hhom, hf₀pos, -, -, -⟩ :=
    exists_subseq_tendsto_homogeneous hd1 hf hf0 hpos hneg
      (fun ρ ρ' hρ hρρ' ↦ tendsto_weissDefect_blowup_atTop hd1 hL hmin hux₀ hR hRtop hρ hρρ')
  have hpt : ∀ x, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (f₀ x)) := fun x ↦
    (tendstoLocallyUniformlyOn_univ.2 hconv).tendsto_at (mem_univ x)
  have hf₀nn : ∀ x, 0 ≤ f₀ x := fun x ↦
    ge_of_tendsto (hpt x) (Eventually.of_forall fun k ↦ hfnn _ x)
  have hunif : ∀ K, IsCompact K → TendstoUniformlyOn (fun k ↦ f (φ k)) f₀ atTop K :=
    tendstoLocallyUniformly_iff_forall_isCompact.1 hconv
  have hzero : volume {x | f₀ x = 0} ≠ 0 := by
    have h := le_volume_zero_inter_closedBall_of_tendstoUniformlyOn hf₀L.continuous hf₀nn
      (hunif _ (isCompact_closedBall 0 1)) (fun k ↦ hDens' (φ k))
    refine fun h0 ↦ ?_
    have h' := h.trans (measure_mono_null inter_subset_left h0).le
    exact (ENNReal.ofReal_pos.2 hcD).ne' (le_antisymm h' bot_le)
  have hP0 : IsPreconnected {x | 0 < f₀ x} :=
    isPreconnected_posSet_of_homogeneous hf₀L hf₀nn hhom hf₀pos hzero
  -- a further subsequence for the ball centres
  obtain ⟨⟨a₀, b₀⟩, -, ψ, hψ, hab⟩ :=
    ((isCompact_closedBall (0 : E d) 2).prod (isCompact_closedBall (0 : E d) 2)).tendsto_subseq
      (x := fun k ↦ (a (φ k), b (φ k))) fun k ↦ ⟨ha2 _, hb2 _⟩
  have ha₀ : Tendsto (fun k ↦ a (φ (ψ k))) atTop (𝓝 a₀) := (continuous_fst.tendsto _).comp hab
  have hb₀ : Tendsto (fun k ↦ b (φ (ψ k))) atTop (𝓝 b₀) := (continuous_snd.tendsto _).comp hab
  have hc2 : 0 < cB / 2 := by positivity
  -- `f₀ ≥ cB` near `a₀` and `b₀`
  have hnear : ∀ (c : ℕ → E d) (c₀ : E d), Tendsto (fun k ↦ c (φ (ψ k))) atTop (𝓝 c₀) →
      (∀ k z, dist z (c k) < cB → cB ≤ f k z) → closedBall c₀ (cB / 2) ⊆ {x | 0 < f₀ x} := by
    intro c c₀ hc hcf z hz
    have hev := (Metric.tendsto_nhds.1 hc) _ hc2
    have hlim := (hpt z).comp hψ.tendsto_atTop
    have : cB ≤ f₀ z := ge_of_tendsto hlim (hev.mono fun k hk ↦ hcf _ z (by
      rw [mem_closedBall] at hz
      linarith [dist_triangle z c₀ (c (φ (ψ k))), dist_comm c₀ (c (φ (ψ k)))]))
    exact hcB.trans_le this
  have hnear₁ := hnear a a₀ ha₀ fun k z hz ↦ le_blowup_of_ball (hR k) (hy₁' k) hz
  have hnear₂ := hnear b b₀ hb₀ fun k z hz ↦ le_blowup_of_ball (hR k) (hy₂' k) hz
  -- Step 4: the path argument
  obtain ⟨K, hKc, hKp, hKP, haK, hbK⟩ := exists_isCompact_isPreconnected
    (isOpen_lt continuous_const hf₀L.continuous) hP0 hnear₁ hnear₂ hc2.le
  obtain ⟨z₀, hz₀K, hz₀min⟩ := hKc.exists_isMinOn ⟨a₀, haK (mem_closedBall_self hc2.le)⟩
    hf₀L.continuous.continuousOn
  have hm : 0 < f₀ z₀ := hKP hz₀K
  have hev1 : ∀ᶠ k in atTop, ∀ x ∈ K, dist (f₀ x) (f (φ (ψ k)) x) < f₀ z₀ :=
    hψ.tendsto_atTop.eventually ((Metric.tendstoUniformlyOn_iff.1 (hunif K hKc)) _ hm)
  obtain ⟨k, hk1, hk2, hk3⟩ :=
    (hev1.and (((Metric.tendsto_nhds.1 ha₀) _ hc2).and ((Metric.tendsto_nhds.1 hb₀) _ hc2))).exists
  set n := φ (ψ k)
  set S := (fun z ↦ x₀ + R n • z) '' K with hSdef
  have hSp : IsPreconnected S :=
    hKp.image _ (by fun_prop : Continuous fun z : E d ↦ x₀ + R n • z).continuousOn
  have hSF : S ⊆ F := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 := hk1 z hz
    have h2 : f₀ z₀ ≤ f₀ z := hz₀min hz
    rw [Real.dist_eq] at h1
    have h3 : 0 < f n z := by linarith [le_abs_self (f₀ z - f n z)]
    exact (div_pos_iff_of_pos_right (hR n)).1 h3
  have hy₁S : y₁ n ∈ S :=
    ⟨a n, haK (mem_closedBall.2 hk2.le), add_smul_inv_smul (hR n)⟩
  have hy₂S : y₂ n ∈ S :=
    ⟨b n, hbK (mem_closedBall.2 hk3.le), add_smul_inv_smul (hR n)⟩
  have hSΩ := subset_connectedComponentIn_of_meets hSp hSF hy₁S ((hy₁ n) (hy₁c n)).1
  have h₁ : y₂ n ∈ Ω₁ := hSΩ hy₂S
  have h₂ : y₂ n ∈ connectedComponentIn F q := ((hy₂ n) (hy₂c n)).1
  apply hqp
  rw [hΩ₁, connectedComponentIn_eq h₁, ← connectedComponentIn_eq h₂]
  exact mem_connectedComponentIn hq

end EllipticBernoulli
