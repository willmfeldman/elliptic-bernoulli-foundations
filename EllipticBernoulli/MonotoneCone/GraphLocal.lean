/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Defs.Variational
public import EllipticBernoulli.Basic.Setting
import EllipticBernoulli.MonotoneCone.GraphBlowup
import EllipticBernoulli.MonotoneCone.NTA
import EllipticBernoulli.Harmonic.BoundaryHarnack
import EllipticBernoulli.QuantChart.Scaling
import EllipticBernoulli.QuantChart.Restrict
import EllipticBernoulli.Singular.Compactness.Homogeneity
import EllipticBernoulli.Variational.OneSided
import EllipticBernoulli.Viscosity.Harmonic
import EllipticBernoulli.Viscosity.Local
import Mathlib.Topology.MetricSpace.Thickening

/-!
# No vertical segments in the free boundary of a monotone minimizer

Let `d ≥ 2`, `U ⊆ ℝᵈ` open and `u ≥ 0` a continuous local minimizer of
`J(v, B) = ∫_B |∇v|² + |{v > 0} ∩ B|` in `U`, **strictly increasing along `e` in `{u > 0}`**:
`u x < u (x + s e)` whenever `u x > 0`, `s > 0` and `[x, x + s e] ⊆ U`. (For a monotone `u` this
says that `u` is not `e`-invariant on any piece of its positive phase; see
`HarmonicOnNhd.fderiv_apply_pos_or_eq_zero`.)

* `not_mem_freeBoundary_add_smul`: if `p ∈ F(u)`, `t > 0` and `[p, p + t e] ⊆ U`, then
  `p + t e ∉ F(u)`.
* `not_forall_mem_freeBoundary_segment`: `F(u)` contains no segment `[p, p + t e]`, `t > 0`.

This is the first part of De Silva, *Existence and regularity of monotone solutions
to a free boundary problem*, Amer. J. Math. 131 (2009), Theorem 6.3.

## Proof

Let `q = p + t e` and `v = u(· - t e)`, a local minimizer near `q` with `v ≤ u` and
`q ∈ F(u) ∩ F(v)`.
`Z = u - v` is nonnegative and harmonic in `{v > 0}`, and positive there by strict monotonicity.
The boundary Harnack principle for nonnegative harmonic functions in the NTA patch `{v > 0}`
(`IsNTAPatch.le_mul_of_harmonic_nonneg`; `exists_isNTAPatch`) gives `u ≥ (1 + c) v` near `q`.
This inequality passes to homogeneous blow-ups `U₀ ≥ (1 + c) V₀` at `q`
(`exists_blowup_limit_homogeneous`), which `false_of_le_mul_of_homogeneous` rules out. Unlike
De Silva's text, the boundary Harnack principle is applied in a form that allows `Z ≠ 0` on
`F(v)`.
-/

open Set Filter Topology Metric InnerProductSpace

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- A continuous local minimizer is harmonic in its positive phase. -/
private theorem harmonicOnNhd_posSet_of_min {U : Set (E d)} (hU : IsOpen U) {u : E d → ℝ}
    (hc : ContinuousOn u U) (hnn : ∀ x ∈ U, 0 ≤ u x)
    (hmin : IsLocalEnergyMinimizer U (fun _ ↦ 1) u) : HarmonicOnNhd u (posSet u U) :=
  IsViscSolution.harmonicOnNhd_posSet hU
    (IsLocalEnergyMinimizer.isViscSolution hU continuousOn_const (fun _ _ ↦ zero_le_one) hc hnn
      hmin)

/-- **Step 1 of De Silva (2009), Theorem 6.3**: with `v = u(· - t e)`, `u ≥ (1 + c) v` near
`q = p + t e`. -/
private theorem exists_le_mul_near (hd : 2 ≤ d) {U : Set (E d)} (hU : IsOpen U) {u : E d → ℝ}
    (hc : ContinuousOn u U) (hnn : ∀ x ∈ U, 0 ≤ u x)
    (hmin : IsLocalEnergyMinimizer U (fun _ ↦ 1) u) {e : E d}
    (hstrict : ∀ x ∈ U, 0 < u x → ∀ s : ℝ, 0 < s → (∀ τ ∈ Icc 0 s, x + τ • e ∈ U) →
      u x < u (x + s • e))
    {p : E d} {t : ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hB : ∀ x ∈ ball (p + t • e) δ, ∀ τ ∈ Icc 0 t, x - t • e + τ • e ∈ U)
    (hvmin : IsLocalEnergyMinimizer (ball (p + t • e) δ) (fun _ ↦ 1) (fun x ↦ u (x - t • e)))
    (hqv : p + t • e ∈ freeBoundary (fun x ↦ u (x - t • e)) (ball (p + t • e) δ))
    (ht : 0 < t) :
    ∃ c > 0, ∃ ρ > 0, ∀ x ∈ ball (p + t • e) ρ, (1 + c) * u (x - t • e) ≤ u x := by
  have hd1 : 1 ≤ d := by omega
  set q := p + t • e with hqdef
  set B := ball q δ with hBdef
  set v : E d → ℝ := fun x ↦ u (x - t • e) with hvdef
  have hBU : ∀ x ∈ B, x ∈ U := fun x hx ↦ by
    simpa using hB x hx t ⟨ht.le, le_rfl⟩
  have hBU' : ∀ x ∈ B, x - t • e ∈ U := fun x hx ↦ by
    simpa using hB x hx 0 ⟨le_rfl, ht.le⟩
  have hvc : ContinuousOn v B :=
    hc.comp (continuous_id.sub continuous_const).continuousOn fun x hx ↦ hBU' x hx
  have hvnn : ∀ x ∈ B, 0 ≤ v x := fun x hx ↦ hnn _ (hBU' x hx)
  -- `v < u` on `{v > 0}`, `v ≤ u` on `B`
  have hlt : ∀ x ∈ B, 0 < v x → v x < u x := fun x hx hvx ↦ by
    have := hstrict _ (hBU' x hx) hvx t ht (hB x hx)
    simpa using this
  have hle : ∀ x ∈ B, v x ≤ u x := fun x hx ↦ by
    rcases (hvnn x hx).lt_or_eq with h | h
    · exact (hlt x hx h).le
    · rw [← h]; exact hnn x (hBU x hx)
  -- harmonicity
  have hHu := harmonicOnNhd_posSet_of_min hU hc hnn hmin
  have hHv := harmonicOnNhd_posSet_of_min isOpen_ball hvc hvnn hvmin
  have hDsub : posSet v B ⊆ posSet u U := fun x hx ↦
    ⟨hBU x hx.1, lt_of_lt_of_le hx.2 (hle x hx.1)⟩
  set Z : E d → ℝ := fun x ↦ u x - v x with hZdef
  -- the NTA patch
  obtain ⟨M, hM2, N, K, hK1, hNTA⟩ := exists_isNTAPatch hd
  have hM1 : 1 ≤ M := by linarith
  set R := δ / (2 * K) with hRdef
  have hR : 0 < R := by positivity
  have hKR : K * R = δ / 2 := by rw [hRdef]; field_simp
  have hRδ : R < δ := by
    rw [hRdef, div_lt_iff₀ (by positivity)]; nlinarith
  have hP : IsNTAPatch (posSet v B) q R M N :=
    hNTA B v q R isOpen_ball hvc hvnn hvmin hR
      (by rw [hKR]; exact closedBall_subset_ball (by linarith))
  have hRB : ball q R ⊆ B := ball_subset_ball hRδ.le
  have hv0 : v q = 0 := eq_zero_of_mem_freeBoundary isOpen_ball hvc hvnn hqv
  have hqD : q ∉ posSet v B := fun h ↦ h.2.ne' hv0
  obtain ⟨k, J₀, L, g, hk1, hk2, hka, hJ₀, hL, hg⟩ := exists_boundaryHarnack_constants d hM1 N
  have hn : (0 : ℝ) ≤ N (48 * M) := Nat.cast_nonneg _
  set s : ℝ := R / (2 * (N (48 * M) + 6)) with hsdef
  have hs : 0 < s := by positivity
  have hsR : 2 * ((N (48 * M) + 6) * s) ≤ R := by
    rw [hsdef]; field_simp; rfl
  have hs1 : s < R := by
    rw [hsdef, div_lt_iff₀ (by positivity)]; nlinarith
  have hqF : q ∈ frontier (posSet v B) ∩ ball q R := ⟨hqv.1, mem_ball_self hR⟩
  obtain ⟨y, hy, hyD⟩ := hP.corkscrew q hqF s hs hs1
  have hyD' : y ∈ posSet v B := hyD (mem_ball_self (by positivity))
  have hyd : s / (4 * M) < infDist y (posSet v B)ᶜ := by
    have h1 : s / M ≤ infDist y (posSet v B)ᶜ := (le_infDist ⟨q, hqD⟩).2 fun z hz ↦ by
      by_contra h
      push Not at h
      exact hz (hyD (by rw [mem_ball, dist_comm]; exact h))
    have h2 : s / (4 * M) < s / M := div_lt_div_of_pos_left hs (by positivity) (by linarith)
    linarith
  have hZc : ContinuousOn Z (ball q R) := ((hc.mono fun x hx ↦ hBU x hx).sub hvc).mono hRB
  have hBH := hP.le_mul_of_harmonic_nonneg hd1 hM1 hqD hk1 hk2 hka hJ₀ hL hg hsR
    (Z := Z) (v := v) hZc (((hHu.mono hDsub).sub hHv).mono inter_subset_left)
    (fun x hx ↦ sub_nonneg.2 (hle x (hRB hx))) (hvc.mono hRB) (hHv.mono inter_subset_left)
    (fun x hx ↦ hvnn x (hRB hx))
    (fun x hx ↦ le_antisymm (not_lt.1 fun h ↦ hx.2 ⟨hRB hx.1, h⟩) (hvnn x (hRB hx.1)))
    ⟨hyD', hy⟩ hyd
  obtain ⟨C, hC, hBH'⟩ : ∃ C : ℝ, 0 < C ∧
      ∀ x ∈ posSet v B ∩ ball q (s / 3), Z y * v x ≤ C * Z x :=
    ⟨_, mul_pos (by positivity) (mul_pos (by positivity) hyD'.2), hBH⟩
  have hZy : 0 < Z y := sub_pos.2 (hlt y hyD'.1 hyD'.2)
  refine ⟨Z y / C, div_pos hZy hC, s / 3, by positivity, fun x hx ↦ ?_⟩
  have hxB : x ∈ B := hRB (ball_subset_ball (by linarith) hx)
  by_cases hxD : x ∈ posSet v B
  · have h1 := hBH' x ⟨hxD, hx⟩
    have h2 : Z y / C * v x ≤ Z x := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_comm (Z x)]; exact h1
    simp only [hZdef] at h2
    change (1 + Z y / C) * v x ≤ u x
    linarith
  · have : v x = 0 := le_antisymm (not_lt.1 fun h ↦ hxD ⟨hxB, h⟩) (hvnn x hxB)
    change (1 + Z y / C) * v x ≤ u x
    rw [this, mul_zero]; exact hnn x (hBU x hxB)

/-- **No vertical free-boundary pairs** (De Silva, Amer. J. Math. 131 (2009), Theorem 6.3, first
part). Let `d ≥ 2`, `U` open, `u ≥ 0` a continuous local minimizer (`Q ≡ 1`) in `U`, strictly
increasing along `e` in `{u > 0}`. If `p ∈ F(u)`, `t > 0` and `[p, p + t e] ⊆ U`, then
`p + t e ∉ F(u)`. -/
theorem not_mem_freeBoundary_add_smul (hd : 2 ≤ d) {U : Set (E d)} (hU : IsOpen U)
    {u : E d → ℝ} (hc : ContinuousOn u U) (hnn : ∀ x ∈ U, 0 ≤ u x)
    (hmin : IsLocalEnergyMinimizer U (fun _ ↦ 1) u) {e : E d}
    (hstrict : ∀ x ∈ U, 0 < u x → ∀ s : ℝ, 0 < s → (∀ τ ∈ Icc 0 s, x + τ • e ∈ U) →
      u x < u (x + s • e))
    {p : E d} {t : ℝ} (ht : 0 < t) (hseg : ∀ τ ∈ Icc 0 t, p + τ • e ∈ U)
    (hp : p ∈ freeBoundary u U) : p + t • e ∉ freeBoundary u U := by
  intro hq
  set q := p + t • e with hqdef
  -- a tube around the segment
  set Kseg := (fun τ : ℝ ↦ p + τ • e) '' Icc 0 t with hK
  have hKc : IsCompact Kseg := isCompact_Icc.image (by fun_prop)
  have hKU : Kseg ⊆ U := by rintro _ ⟨τ, hτ, rfl⟩; exact hseg τ hτ
  obtain ⟨δ, hδ, hδU⟩ := hKc.exists_cthickening_subset_open hU hKU
  have hB : ∀ x ∈ ball q δ, ∀ τ ∈ Icc 0 t, x - t • e + τ • e ∈ U := by
    intro x hx τ hτ
    refine hδU (Metric.mem_cthickening_of_dist_le _ (p + τ • e) _ _ ⟨τ, hτ, rfl⟩ ?_)
    have : x - t • e + τ • e - (p + τ • e) = x - q := by rw [hqdef]; abel
    rw [dist_eq_norm, this, ← dist_eq_norm]
    exact (mem_ball.1 hx).le
  set B := ball q δ with hBdef
  set v : E d → ℝ := fun x ↦ u (x - t • e) with hvdef
  have hBU : ∀ x ∈ B, x ∈ U := fun x hx ↦ by simpa using hB x hx t ⟨ht.le, le_rfl⟩
  have hBU' : ∀ x ∈ B, x - t • e ∈ U := fun x hx ↦ by simpa using hB x hx 0 ⟨le_rfl, ht.le⟩
  have hvc : ContinuousOn v B :=
    hc.comp (continuous_id.sub continuous_const).continuousOn fun x hx ↦ hBU' x hx
  have hvnn : ∀ x ∈ B, 0 ≤ v x := fun x hx ↦ hnn _ (hBU' x hx)
  have hvmin : IsLocalEnergyMinimizer B (fun _ ↦ 1) v := by
    have h1 := hmin.rescale hU (-(t • e)) one_pos
    have h2 : (fun x ↦ u (-(t • e) + (1 : ℝ) • x) / 1) = v := by
      funext x; simp [hvdef, sub_eq_neg_add]
    rw [h2] at h1
    refine h1.mono (hU.preimage (by fun_prop)) isOpen_ball fun x hx ↦ ?_
    simpa [sub_eq_neg_add] using hBU' x hx
  have hup : u p = 0 := eq_zero_of_mem_freeBoundary hU hc hnn hp
  have hqB : q ∈ B := mem_ball_self hδ
  have hqv : q ∈ freeBoundary v B := by
    refine ⟨⟨?_, fun hint ↦ ?_⟩, hqB⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨y, hy, hpy⟩ := Metric.mem_closure_iff.1 (frontier_subset_closure hp.1) (min ε δ)
        (lt_min hε hδ)
      have hdist : dist q (y + t • e) = dist p y := by
        rw [hqdef, dist_add_right]
      refine ⟨y + t • e, ⟨?_, ?_⟩, ?_⟩
      · rw [hBdef, mem_ball, dist_comm, hdist]; exact lt_of_lt_of_le hpy (min_le_right _ _)
      · simpa [hvdef] using hy.2
      · rw [hdist]; exact lt_of_lt_of_le hpy (min_le_left _ _)
    · have := (interior_subset hint).2
      simp only [hvdef, hqdef, add_sub_cancel_right, hup] at this
      exact lt_irrefl _ this
  obtain ⟨c, hc0, ρ, hρ, hle⟩ := exists_le_mul_near hd hU hc hnn hmin hstrict hδ hB hvmin hqv ht
  -- blow-ups at `q`
  set r : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) with hrdef
  have hr : ∀ k, 0 < r k := fun k ↦ by positivity
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ₁, hφ₁, U₀, L₁, hL₁, hconv₁, hmin₁, hnn₁, -, -, hhom₁⟩ :=
    exists_blowup_limit_homogeneous hd hU hc hnn hmin hq hr hr0
  obtain ⟨φ₂, hφ₂, V₀, L₂, hL₂, hconv₂, hmin₂, hnn₂, -, hfb₂, hhom₂⟩ :=
    exists_blowup_limit_homogeneous hd isOpen_ball hvc hvnn hvmin hqv (r := fun k ↦ r (φ₁ k))
      (fun k ↦ hr _) (hr0.comp hφ₁.tendsto_atTop)
  have hUV : ∀ x, (1 + c) * V₀ x ≤ U₀ x := by
    intro x
    have hU' : Tendsto (fun k ↦ blowup u q (r (φ₁ (φ₂ k))) x) atTop (𝓝 (U₀ x)) :=
      ((tendstoLocallyUniformlyOn_univ.2 hconv₁).tendsto_at (mem_univ x)).comp
        hφ₂.tendsto_atTop
    have hV' : Tendsto (fun k ↦ blowup v q (r (φ₁ (φ₂ k))) x) atTop (𝓝 (V₀ x)) :=
      (tendstoLocallyUniformlyOn_univ.2 hconv₂).tendsto_at (mem_univ x)
    have hrk : Tendsto (fun k ↦ r (φ₁ (φ₂ k))) atTop (𝓝 0) :=
      hr0.comp (hφ₁.comp hφ₂).tendsto_atTop
    have hev : ∀ᶠ k in atTop, r (φ₁ (φ₂ k)) < ρ / (‖x‖ + 1) :=
      hrk.eventually (gt_mem_nhds (by positivity))
    refine le_of_tendsto_of_tendsto (hV'.const_mul (1 + c)) hU' ?_
    filter_upwards [hev] with k hk
    set rk := r (φ₁ (φ₂ k))
    have hrk0 : 0 < rk := hr _
    have hmem : q + rk • x ∈ ball q ρ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hrk0.le]
      rw [lt_div_iff₀ (by positivity)] at hk
      nlinarith [norm_nonneg x]
    have := hle _ hmem
    simp only [blowup, hvdef]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right this hrk0.le
  exact false_of_le_mul_of_homogeneous hd hL₁.continuous hL₂.continuous hnn₁ hnn₂ hmin₁ hmin₂
    hhom₁ hhom₂ hfb₂ hc0 hUV

/-- **The free boundary has no vertical segments** (De Silva (2009), Theorem 6.3, first part). -/
theorem not_forall_mem_freeBoundary_segment (hd : 2 ≤ d) {U : Set (E d)} (hU : IsOpen U)
    {u : E d → ℝ} (hc : ContinuousOn u U) (hnn : ∀ x ∈ U, 0 ≤ u x)
    (hmin : IsLocalEnergyMinimizer U (fun _ ↦ 1) u) {e : E d}
    (hstrict : ∀ x ∈ U, 0 < u x → ∀ s : ℝ, 0 < s → (∀ τ ∈ Icc 0 s, x + τ • e ∈ U) →
      u x < u (x + s • e))
    {p : E d} {t : ℝ} (ht : 0 < t) :
    ¬ ∀ τ ∈ Icc 0 t, p + τ • e ∈ freeBoundary u U := fun h ↦
  not_mem_freeBoundary_add_smul hd hU hc hnn hmin hstrict ht (fun τ hτ ↦ (h τ hτ).2)
    (by simpa using h 0 ⟨le_rfl, ht.le⟩) (h t ⟨ht.le, le_rfl⟩)

end EllipticBernoulli
