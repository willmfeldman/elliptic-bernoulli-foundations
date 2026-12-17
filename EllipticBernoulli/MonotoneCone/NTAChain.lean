/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Basic.Setting
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Clopen

/-!
# Polygons with a tube and discrete chains of balls

Combinatorial geometry behind the Harnack chain condition of non-tangentially accessible
domains (Jerison–Kenig, *Boundary behavior of harmonic functions in non-tangentially accessible
domains*, Adv. Math. 46 (1982), §3).

* `IsTubePolygon D r ℓ n p`: the polygon `p 0, …, p n` has sides of length `≤ ℓ` and its
  `r`-tube lies in `D`. Concatenation: `IsTubePolygon.cat`.
* `IsBallChain D r s n y`: the balls `B_r(y i)`, `i ≤ n`, lie in `D` and consecutive points are
  `< s` apart. `IsTubePolygon.exists_isBallChain` discretizes a polygon; `IsBallChain.exists_fin`
  pads a chain to a prescribed length (the form of `IsNTAPatch.chain`).
* `exists_polygon_of_isPreconnected`: two points of an open preconnected set are joined by a
  polygon in it; `exists_tube_of_polygon`: such a polygon has a compact tube in the set.
-/

open Set Metric

public section

namespace EllipticBernoulli

variable {d : ℕ}

/-- Concatenation of two point sequences after `n` steps of the first one. -/
@[expose] def catSeq (p : ℕ → E d) (n : ℕ) (q : ℕ → E d) : ℕ → E d :=
  fun i ↦ if i ≤ n then p i else q (i - n)

theorem catSeq_of_le {p q : ℕ → E d} {n i : ℕ} (h : i ≤ n) : catSeq p n q i = p i := by
  simp [catSeq, h]

theorem catSeq_add {p q : ℕ → E d} {n : ℕ} (h : q 0 = p n) (j : ℕ) :
    catSeq p n q (n + j) = q j := by
  unfold catSeq
  split_ifs with hj
  · obtain rfl : j = 0 := by omega
    simpa using h.symm
  · congr 1; omega

/-- The polygon `p 0, …, p n` has sides of length `≤ ℓ`, and the open `r`-neighbourhood of each
side lies in `D`. -/
@[expose] def IsTubePolygon (D : Set (E d)) (r ℓ : ℝ) (n : ℕ) (p : ℕ → E d) : Prop :=
  ∀ i < n, dist (p i) (p (i + 1)) ≤ ℓ ∧ ∀ q ∈ segment ℝ (p i) (p (i + 1)), ball q r ⊆ D

/-- The balls `B_r(y i)`, `i ≤ n`, lie in `D`, and consecutive points are `< s` apart. -/
@[expose] def IsBallChain (D : Set (E d)) (r s : ℝ) (n : ℕ) (y : ℕ → E d) : Prop :=
  (∀ i ≤ n, ball (y i) r ⊆ D) ∧ ∀ i < n, dist (y i) (y (i + 1)) < s

namespace IsTubePolygon

variable {D : Set (E d)} {r ℓ : ℝ} {n : ℕ} {p : ℕ → E d}

theorem mono {D' : Set (E d)} {r' ℓ' : ℝ} (h : IsTubePolygon D r ℓ n p) (hD : D ⊆ D')
    (hr : r' ≤ r) (hℓ : ℓ ≤ ℓ') : IsTubePolygon D' r' ℓ' n p := fun i hi ↦
  ⟨(h i hi).1.trans hℓ, fun q hq ↦ (ball_subset_ball hr).trans (((h i hi).2 q hq).trans hD)⟩

/-- A single segment. -/
theorem single {a b : E d} (hab : dist a b ≤ ℓ) (h : ∀ q ∈ segment ℝ a b, ball q r ⊆ D) :
    IsTubePolygon D r ℓ 1 (fun i ↦ if i = 0 then a else b) := fun i hi ↦ by
  obtain rfl : i = 0 := by omega
  simpa using ⟨hab, h⟩

/-- The vertices of a polygon with at least one side have their `r`-balls in `D`. -/
theorem ball_subset (h : IsTubePolygon D r ℓ n p) (hn : 0 < n) {i : ℕ} (hi : i ≤ n) :
    ball (p i) r ⊆ D := by
  rcases Nat.lt_or_ge i n with hlt | hge
  · exact (h i hlt).2 _ (left_mem_segment ℝ _ _)
  · obtain rfl : i = n := le_antisymm hi hge
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    exact (h m (by omega)).2 _ (right_mem_segment ℝ _ _)

/-- Concatenation of polygons. -/
theorem cat {m : ℕ} {q : ℕ → E d} (hp : IsTubePolygon D r ℓ n p) (hq : IsTubePolygon D r ℓ m q)
    (h : q 0 = p n) : IsTubePolygon D r ℓ (n + m) (catSeq p n q) := by
  intro i hi
  rcases Nat.lt_or_ge i n with hlt | hge
  · rw [catSeq_of_le hlt.le, catSeq_of_le (by omega)]
    exact hp i hlt
  · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
    rw [show n + j + 1 = n + (j + 1) by ring, catSeq_add h, catSeq_add h]
    exact hq j (by omega)

/-- **Reversal** of a polygon. -/
theorem rev (h : IsTubePolygon D r ℓ n p) : IsTubePolygon D r ℓ n (fun i ↦ p (n - i)) := by
  intro i hi
  obtain ⟨j, hj⟩ : ∃ j, n - i = j + 1 := ⟨n - i - 1, by omega⟩
  have hj' : n - (i + 1) = j := by omega
  simp only [hj, hj']
  refine ⟨by rw [dist_comm]; exact (h j (by omega)).1, fun q hq ↦ (h j (by omega)).2 q ?_⟩
  rwa [segment_symm]

/-- **Padding** a polygon by sides of length zero. -/
theorem pad (h : IsTubePolygon D r ℓ n p) (hℓ : 0 ≤ ℓ) (hn : 0 < n) (N : ℕ) :
    IsTubePolygon D r ℓ N (fun i ↦ p (min i n)) := by
  intro i hi
  rcases Nat.lt_or_ge i n with hlt | hge
  · simp only [min_eq_left hlt.le, min_eq_left (Nat.succ_le_of_lt hlt)]
    exact h i hlt
  · simp only [min_eq_right hge, min_eq_right (show n ≤ i + 1 by omega), dist_self,
      segment_same, mem_singleton_iff, forall_eq]
    exact ⟨hℓ, h.ball_subset hn le_rfl⟩

/-- **Rescaling.** A polygon for the preimage of `D` under `y ↦ x + s y` maps to a polygon for
`D`, with tube and side lengths multiplied by `s`. -/
theorem rescale {x : E d} {s : ℝ} (hs : 0 < s)
    (h : IsTubePolygon ((fun y ↦ x + s • y) ⁻¹' D) r ℓ n p) :
    IsTubePolygon D (s * r) (s * ℓ) n (fun i ↦ x + s • p i) := by
  intro i hi
  refine ⟨?_, fun q hq z hz ↦ ?_⟩
  · rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left (h i hi).1 hs.le
  · rw [segment_eq_image'] at hq
    obtain ⟨θ, hθ, rfl⟩ := hq
    have hw : p i + θ • (p (i + 1) - p i) ∈ _root_.segment ℝ (p i) (p (i + 1)) := by
      rw [segment_eq_image']; exact ⟨θ, hθ, rfl⟩
    have hmem := (h i hi).2 _ hw (show s⁻¹ • (z - x) ∈ _ from ?_)
    · simpa [smul_inv_smul₀ hs.ne'] using hmem
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have hxw : x + s • p i + θ • (x + s • p (i + 1) - (x + s • p i)) =
        x + s • (p i + θ • (p (i + 1) - p i)) := by module
    have : s⁻¹ • (z - x) - (p i + θ • (p (i + 1) - p i)) =
        s⁻¹ • (z - (x + s • p i + θ • (x + s • p (i + 1) - (x + s • p i)))) := by
      rw [hxw, ← sub_sub z x, smul_sub s⁻¹ (z - x), smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rw [this, norm_smul, Real.norm_of_nonneg (inv_pos.2 hs).le, inv_mul_lt_iff₀ hs]
    exact hz

/-- **Discretization.** Subdividing each side into `k` equal parts gives a chain of `n k` steps
of length `≤ ℓ / k`. -/
theorem exists_isBallChain (h : IsTubePolygon D r ℓ n p) (hn : 0 < n) {k : ℕ} (hk : 0 < k)
    {s : ℝ} (hs : ℓ / k < s) :
    ∃ y : ℕ → E d, y 0 = p 0 ∧ y (n * k) = p n ∧ IsBallChain D r s (n * k) y := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    -- the last side, subdivided
    set w : ℕ → E d := fun j ↦ p n + ((j : ℝ) / k) • (p (n + 1) - p n) with hw
    have hwseg : ∀ j ≤ k, w j ∈ segment ℝ (p n) (p (n + 1)) := fun j hj ↦ by
      rw [segment_eq_image']
      refine ⟨(j : ℝ) / k, ⟨by positivity, ?_⟩, rfl⟩
      rw [div_le_one hk']; exact_mod_cast hj
    have hw0 : w 0 = p n := by simp [hw]
    have hwk : w k = p (n + 1) := by simp [hw, div_self hk'.ne']
    have hwch : IsBallChain D r s k w := by
      refine ⟨fun j hj ↦ (h n (by omega)).2 _ (hwseg j hj), fun j _ ↦ ?_⟩
      have : w (j + 1) - w j = (1 / (k : ℝ)) • (p (n + 1) - p n) := by
        simp only [hw]; push_cast
        rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
      rw [dist_eq_norm, ← neg_sub, norm_neg, this, norm_smul, Real.norm_of_nonneg (by positivity),
        ← dist_eq_norm']
      calc 1 / (k : ℝ) * dist (p n) (p (n + 1)) ≤ 1 / k * ℓ :=
            mul_le_mul_of_nonneg_left (h n (by omega)).1 (by positivity)
        _ = ℓ / k := by ring
        _ < s := hs
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact ⟨w, hw0, by simpa using hwk, by simpa using hwch⟩
    obtain ⟨y, hy0, hyn, hych⟩ := ih (fun i hi ↦ h i (by omega)) hn0
    refine ⟨catSeq y (n * k) w, by rw [catSeq_of_le (Nat.zero_le _), hy0], ?_, ?_⟩
    · rw [show (n + 1) * k = n * k + k by ring, catSeq_add (by rw [hw0, hyn]), hwk]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rcases le_or_gt i (n * k) with hle | hlt
      · rw [catSeq_of_le hle]; exact hych.1 i hle
      · obtain ⟨j, rfl⟩ : ∃ j, i = n * k + j := ⟨i - n * k, by omega⟩
        rw [catSeq_add (by rw [hw0, hyn])]
        exact hwch.1 j (by rw [add_mul, one_mul] at hi; omega)
    · rcases Nat.lt_or_ge i (n * k) with hlt | hge
      · rw [catSeq_of_le hlt.le, catSeq_of_le (by omega)]; exact hych.2 i hlt
      · obtain ⟨j, rfl⟩ : ∃ j, i = n * k + j := ⟨i - n * k, by omega⟩
        rw [show n * k + j + 1 = n * k + (j + 1) by ring, catSeq_add (by rw [hw0, hyn]),
          catSeq_add (by rw [hw0, hyn])]
        exact hwch.2 j (by rw [add_mul, one_mul] at hi; omega)

end IsTubePolygon

/-- **Padding.** A chain of `n ≤ N` steps gives a chain of exactly `N` steps (in the form of
`IsNTAPatch.chain`), by repeating the last point. -/
theorem IsBallChain.exists_fin {D : Set (E d)} {r s : ℝ} {n N : ℕ} {y : ℕ → E d}
    (h : IsBallChain D r s n y) (hs : 0 < s) (hnN : n ≤ N) :
    ∃ z : Fin (N + 1) → E d, z 0 = y 0 ∧ z (Fin.last _) = y n ∧ (∀ i, ball (z i) r ⊆ D) ∧
      ∀ i : Fin N, dist (z i.castSucc) (z i.succ) < s := by
  refine ⟨fun i ↦ y (min i n), by simp, by simp [hnN], fun i ↦ h.1 _ (min_le_right _ _),
    fun i ↦ ?_⟩
  simp only [Fin.val_castSucc, Fin.val_succ]
  rcases Nat.lt_or_ge (i : ℕ) n with hlt | hge
  · rw [min_eq_left hlt.le, min_eq_left (by omega)]; exact h.2 _ hlt
  · rw [min_eq_right hge, min_eq_right (by omega), dist_self]; exact hs

/-- **Polygonal connectedness.** Two points of an open preconnected set `Ω ⊆ ℝᵈ` are joined by
a polygon whose sides lie in `Ω`. -/
theorem exists_polygon_of_isPreconnected {Ω : Set (E d)} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    {x y : E d} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ∃ n : ℕ, ∃ p : ℕ → E d, p 0 = x ∧ p n = y ∧ ∀ i < n, segment ℝ (p i) (p (i + 1)) ⊆ Ω := by
  set A : Set (E d) := {z | ∃ n : ℕ, ∃ p : ℕ → E d, p 0 = x ∧ p n = z ∧
    ∀ i < n, segment ℝ (p i) (p (i + 1)) ⊆ Ω} with hA
  -- extending a polygon by one segment
  have hext : ∀ z w, z ∈ A → segment ℝ z w ⊆ Ω → w ∈ A := by
    rintro z w ⟨n, p, hp0, hpn, hp⟩ hzw
    refine ⟨n + 1, fun i ↦ if i ≤ n then p i else w, by simpa using hp0, by simp, fun i hi ↦ ?_⟩
    rcases Nat.lt_or_ge i n with hlt | hge
    · simpa [hlt.le, Nat.succ_le_of_lt hlt] using hp i hlt
    · obtain rfl : i = n := by omega
      simpa [hpn] using hzw
  have hball : ∀ z ∈ Ω, ∃ ρ > 0, ball z ρ ⊆ Ω := fun z hz ↦ Metric.isOpen_iff.1 hΩ z hz
  have hsegball : ∀ {z w : E d} {ρ : ℝ}, w ∈ ball z ρ → segment ℝ z w ⊆ ball z ρ := fun hw ↦
    (convex_ball _ _).segment_subset (mem_ball_self (pos_of_mem_ball hw)) hw
  have hsub := hc.subset_left_of_subset_union (u := Ω ∩ A) (v := Ω \ A) ?_ ?_
    (disjoint_sdiff_right.mono_left inter_subset_right)
    (fun z hz ↦ by by_cases h : z ∈ A <;> simp [hz])
    ⟨x, hx, hx, ⟨0, fun _ ↦ x, rfl, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩⟩
  · exact (hsub hy).2
  · refine Metric.isOpen_iff.2 fun z ⟨hzΩ, hzA⟩ ↦ ?_
    obtain ⟨ρ, hρ, hρΩ⟩ := hball z hzΩ
    exact ⟨ρ, hρ, fun w hw ↦ ⟨hρΩ hw, hext z w hzA ((hsegball hw).trans hρΩ)⟩⟩
  · refine Metric.isOpen_iff.2 fun z ⟨hzΩ, hzA⟩ ↦ ?_
    obtain ⟨ρ, hρ, hρΩ⟩ := hball z hzΩ
    refine ⟨ρ, hρ, fun w hw ↦ ⟨hρΩ hw, fun hwA ↦ hzA (hext w z hwA ?_)⟩⟩
    rw [segment_symm]
    exact (hsegball hw).trans hρΩ

/-- **Compact tube.** A polygon with sides in the open set `Ω` has a uniform closed tube in a
compact subset of `Ω`. -/
theorem exists_tube_of_polygon {Ω : Set (E d)} (hΩ : IsOpen Ω) {n : ℕ} {p : ℕ → E d}
    (h : ∀ i < n, segment ℝ (p i) (p (i + 1)) ⊆ Ω) :
    ∃ r > 0, ∃ K : Set (E d), IsCompact K ∧ K ⊆ Ω ∧
      ∀ i < n, ∀ q ∈ segment ℝ (p i) (p (i + 1)), closedBall q r ⊆ K := by
  set S : Set (E d) := ⋃ i ∈ Finset.range n, segment ℝ (p i) (p (i + 1)) with hS
  have hSc : IsCompact S := (Finset.range n).isCompact_biUnion fun i _ ↦ by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  have hSΩ : S ⊆ Ω := iUnion₂_subset fun i hi ↦ h i (Finset.mem_range.1 hi)
  obtain ⟨r, hr, hrΩ⟩ := hSc.exists_cthickening_subset_open hΩ hSΩ
  refine ⟨r, hr, _, hSc.cthickening, hrΩ, fun i hi q hq ↦ closedBall_subset_cthickening ?_ r⟩
  exact mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, hq⟩

end EllipticBernoulli
