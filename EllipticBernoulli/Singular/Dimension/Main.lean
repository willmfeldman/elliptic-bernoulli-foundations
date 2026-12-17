/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Statements.Singular
import EllipticBernoulli.Singular.Content.Basic
import EllipticBernoulli.Singular.Content.Density
import EllipticBernoulli.Singular.Dimension.Blowup
import EllipticBernoulli.Singular.Dimension.Cone
import EllipticBernoulli.Singular.Regular.Flat

/-!
# Dimension of the singular set

* `hausdorffMeasure_singularSet_eq_zero`: if `k < d` and nonzero one-homogeneous global minimizers
  in `ℝʲ` are flat for `1 ≤ j ≤ k`, then `H^s(Sing u) = 0` for every `s > d - k - 1`. Otherwise a
  density point of `Sing u` (Federer's upper density lemma) blows up to a cone whose singular set
  has positive `H^s_∞`-content in `B̄₁`, which `hausdorffContent_singularSet_cone_eq_zero` rules
  out.
* `singularSetDimension : SingularSetDimensionStatement`, with the `d ≤ k` half from
  `singularSet_eq_empty_of_flatIn`.

## References

* G. S. Weiss, *Partial regularity for a minimum problem with free boundary*, J. Geom. Anal. 9
  (1999), no. 2, 317–326.
* B. Velichkov, *Regularity of the One-phase Free Boundaries*, Lecture Notes of the Unione
  Matematica Italiana 28, Springer, 2023, Chapter 10.
-/

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal

public section

namespace EllipticBernoulli

/-- **The singular set is `H^s`-null for `s > d - k - 1`** (Weiss (1999); Velichkov (2023),
Chapter 10). Let `d ≥ 2`, `k < d`, and suppose every nonzero, nonnegative, one-homogeneous global
minimizer in `ℝʲ` is flat for `1 ≤ j ≤ k`. If `U ⊆ ℝᵈ` is open and `u ≥ 0` is continuous on `U` and
a local minimizer of `J` in `U`, then `μH[s] (singularSet U u) = 0` for every `s > d - k - 1`. -/
theorem hausdorffMeasure_singularSet_eq_zero {d k : ℕ} (hd : 2 ≤ d) (hk : k < d)
    (hflat : ∀ j, 1 ≤ j → j ≤ k → HomogeneousMinimizersFlatIn j) {U : Set (E d)}
    {u : E d → ℝ} (hU : IsOpen U) (hc : ContinuousOn u U) (hnn : ∀ x ∈ U, 0 ≤ u x)
    (hmin : IsLocalEnergyMinimizer U (fun _ ↦ 1) u) {s : ℝ} (hs : ((d - k - 1 : ℕ) : ℝ) < s) :
    μH[s] (singularSet U u) = 0 := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg _) hs
  by_contra hS
  obtain ⟨x₀, hx₀, hdens⟩ := exists_one_le_limsup_hausdorffContent hs0 hS
  obtain ⟨W, -, hcW, hminW, hnnW, hfbW, hhomW, hposW⟩ :=
    exists_blowup_hausdorffContent_pos hd hs0.le hU hc hnn hmin hx₀ (zero_lt_one.trans_le hdens)
  rw [hausdorffContent_singularSet_cone_eq_zero hd hk hflat hs (V := ⊥) hcW hnnW hminW hfbW
    hhomW (fun x v hv ↦ by rw [(Submodule.mem_bot ℝ).1 hv, add_zero])] at hposW
  exact lt_irrefl _ hposW

/-- **Dimension of the singular set** (Weiss (1999); Velichkov (2023), Chapter 10). -/
theorem singularSetDimension : SingularSetDimensionStatement := by
  intro d k hd hflat U u hU hc hnn hmin
  exact ⟨singularSet_eq_empty_of_flatIn hd hflat hU hc hnn hmin, fun hk ↦
    dimH_le_natCast_of_hausdorffMeasure_eq_zero fun s hs ↦
      hausdorffMeasure_singularSet_eq_zero hd hk hflat hU hc hnn hmin hs⟩

end EllipticBernoulli
