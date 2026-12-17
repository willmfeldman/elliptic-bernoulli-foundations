/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import EllipticBernoulli.Harmonic.Harnack
public import EllipticBernoulli.Harmonic.GradientEstimate
public import EllipticBernoulli.Harmonic.DirichletBall
public import EllipticBernoulli.Harmonic.ViscosityHarmonic
public import EllipticBernoulli.Harmonic.Comparison
public import EllipticBernoulli.Harmonic.WeylWeakGradient
public import EllipticBernoulli.Harmonic.Limit
public import EllipticBernoulli.Viscosity.Harmonic
public import EllipticBernoulli.Viscosity.Stability
public import EllipticBernoulli.Viscosity.Lattice
public import EllipticBernoulli.Variational.Existence
public import EllipticBernoulli.Variational.Continuity
public import EllipticBernoulli.Variational.Perturbation
public import EllipticBernoulli.Variational.OneSided
public import EllipticBernoulli.Variational.EnergyMinimizer
public import EllipticBernoulli.Lipschitz.Estimate
public import EllipticBernoulli.Nondegeneracy.SmallestSuper
public import EllipticBernoulli.Nondegeneracy.ExteriorBall
public import EllipticBernoulli.Nondegeneracy.Equivalences
public import EllipticBernoulli.Nondegeneracy.Minimizer
public import EllipticBernoulli.Nondegeneracy.LargestSub2D
public import EllipticBernoulli.Flatness.Harnack
public import EllipticBernoulli.Flatness.Improvement
public import EllipticBernoulli.Flatness.Classical
public import EllipticBernoulli.Hodograph.Chart
public import EllipticBernoulli.QuantChart.Two
public import EllipticBernoulli.QuantChart.Three
public import EllipticBernoulli.Classical.Viscosity
public import EllipticBernoulli.Classical.GradientBound
public import EllipticBernoulli.Classical.InnerVariation
public import EllipticBernoulli.Blowup.PlanarClassification
public import EllipticBernoulli.Sphere.CapInequality
public import EllipticBernoulli.TwoPhase.Weiss
public import EllipticBernoulli.TwoPhase.WeissLocal
public import EllipticBernoulli.TwoPhase.Homogeneous
public import EllipticBernoulli.TwoPhase.ClassificationLowDim
public import EllipticBernoulli.TwoPhase.ClassificationMain
public import EllipticBernoulli.Singular.Connected.Main
public import EllipticBernoulli.Singular.Dimension.Main
public import EllipticBernoulli.MonotoneCone.Main
public import EllipticBernoulli.MonotoneCone.MainCone

/-!
# Comparator challenges

An API-regression smoke test for the headline theorems, following
`ViscositySolns/Comparator.lean` (viscosity-solution-theory v0.2.0). Each `challenge_*` theorem
restates a headline statement of `EllipticBernoulli/Statements/*` and is discharged by the library
theorem that proves it.

The standalone comparator workspaces in `challenges/` restate a selection of the same statements
over `Mathlib` only; this file guards the library side of that surface on every build.

## References

* F. Abedin, W. M. Feldman, K. Stinson, *Variational properties of Perron's extremal solutions in
  the Bernoulli one-phase problem*, arXiv:2609.14981.
* B. Orcan-Ekmekci, *On the geometry and regularity of largest subsolutions for a free boundary
  problem in ℝ²: elliptic case*, Calc. Var. Partial Differential Equations 49 (2014), no. 3–4,
  937–962.
* D. De Silva, *Free boundary regularity for a problem with right hand side*, Interfaces Free
  Bound. 13 (2011), no. 2, 223–238; arXiv:0912.2057.
* H. W. Alt, L. A. Caffarelli, *Existence and regularity for a minimum problem with free
  boundary*, J. Reine Angew. Math. 325 (1981), 105–144.
* D. Kinderlehrer, L. Nirenberg, *Regularity in free boundary problems*, Ann. Sc. Norm. Sup. Pisa
  Cl. Sci. (4) 4 (1977), no. 2, 373–391.
* H. W. Alt, L. A. Caffarelli, A. Friedman, *Variational problems with two phases and their free
  boundaries*, Trans. Amer. Math. Soc. 282 (1984), 431–461.
* S. Friedland, W. K. Hayman, *Eigenvalue inequalities for the Dirichlet problem on spheres and the
  growth of subharmonic functions*, Comment. Math. Helv. 51 (1976), 133–161.
* G. S. Weiss, *Partial regularity for a minimum problem with free boundary*, J. Geom. Anal. 9
  (1999), 317–326.
* G. De Philippis, L. Spolaor, B. Velichkov, *Regularity of the free boundary for the two-phase
  Bernoulli problem*, Invent. Math. 225 (2021), 347–394; arXiv:1911.02165.
-/

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ContDiff Gradient Laplacian RealInnerProductSpace

public section

namespace EllipticBernoulli.Comparator

open EllipticBernoulli

universe u

/-! ### Harmonic toolkit -/

/-- Challenge: Harnack's inequality on balls. -/
theorem challenge_harnack : HarnackStatement := harnack_ball

/-- Challenge: the interior gradient estimate for harmonic functions. -/
theorem challenge_gradient_estimate : GradientEstimateStatement := norm_gradient_le_of_harmonic

/-- Challenge: the Dirichlet problem on a ball with continuous boundary data. -/
theorem challenge_dirichlet_ball : DirichletBallStatement := exists_harmonic_ball_boundary

/-- Challenge: viscosity-harmonic functions are harmonic. -/
theorem challenge_visc_harmonic : ViscHarmonicStatement := harmonicOnNhd_of_isViscHarmonic

/-- Challenge: the comparison principles for viscosity sub/superharmonic functions. -/
theorem challenge_visc_comparison :
    ViscSubComparisonStatement ∧ ViscSuperComparisonStatement ∧ ViscComparisonStatement :=
  ⟨IsViscSubharmonicOn.le_of_frontier_le, IsViscSuperharmonicOn.le_of_le_frontier,
    viscComparison⟩

/-- Challenge: Weyl's lemma for `H¹_loc` weak solutions. -/
theorem challenge_weak_harmonic : WeakHarmonicStatement := harmonic_of_hasWeakGradient

/-- Challenge: locally uniform limits of harmonic functions are harmonic. -/
theorem challenge_harmonic_limit : HarmonicLimitStatement.{u} :=
  harmonicOnNhd_of_tendstoLocallyUniformlyOn

/-! ### Viscosity toolkit -/

/-- Challenge: viscosity super/subsolutions are super/subharmonic in `{u > 0}`, and viscosity
solutions are harmonic there. -/
theorem challenge_visc_posSet :
    ViscSuperharmonicPosSetStatement ∧ ViscSubharmonicPosSetStatement ∧
      ViscSolutionHarmonicStatement :=
  ⟨IsViscSuper.isViscSuperharmonicOn_posSet, IsViscSub.isViscSubharmonicOn_posSet,
    IsViscSolution.harmonicOnNhd_posSet⟩

/-- Challenge: stability of supersolutions and relaxed subsolutions under locally uniform
limits. -/
theorem challenge_visc_stability : ViscStabilityStatement.{u} :=
  ⟨isViscSuper_of_tendstoLocallyUniformlyOn, isRelaxedSub_of_tendstoLocallyUniformlyOn⟩

/-- Challenge: the lattice properties (`min` of supersolutions, `max` of subsolutions). -/
theorem challenge_visc_min_max : ViscMinMaxStatement := ⟨IsViscSuper.min, IsViscSub.max⟩

/-! ### Variational theory -/

/-- Challenge: existence for the obstacle problem (direct method). -/
theorem challenge_obstacle_existence : ObstacleExistenceStatement := exists_isObstacleMinimizer

/-- Challenge: continuity of obstacle minimizers on all of `U`. -/
theorem challenge_obstacle_continuity : ObstacleContinuityStatement :=
  IsObstacleMinimizer.exists_continuousOn

/-- Challenge: the energy-decreasing perturbations. -/
theorem challenge_energy_decrease : EnergyDecreaseSuperStatement ∧ EnergyDecreaseSubStatement :=
  ⟨energy_decrease_of_not_super, energy_decrease_of_not_sub⟩

/-- Challenge: one-sided minimizers are one-sided viscosity solutions. -/
theorem challenge_one_sided : OneSidedViscStatement :=
  ⟨IsUpwardMinimizer.isViscSuper, IsDownwardMinimizer.isViscSub,
    IsLocalEnergyMinimizer.isViscSolution⟩

/-- Challenge: obstacle minimizers are super/subsolutions off the obstacle. -/
theorem challenge_obstacle_visc : ObstacleViscStatement :=
  ⟨IsObstacleMinimizer.isViscSuper_of_upper, IsObstacleMinimizer.isViscSub_of_lower⟩

/-- Challenge: local energy minimizers have a locally Lipschitz representative, `C^∞` and
harmonic in its positivity set. -/
theorem challenge_energy_minimizer_regularity : EnergyMinimizerRegularityStatement :=
  IsLocalEnergyMinimizer.exists_regular_representative

/-! ### Lipschitz estimate and non-degeneracy -/

/-- Challenge: the Lipschitz estimate for viscosity supersolutions harmonic in `{u > 0}`. -/
theorem challenge_lipschitz_estimate : LipschitzEstimateStatement ∧ LocalLipschitzStatement :=
  ⟨lipschitzOnWith_of_isViscSuper, locallyLipschitzOn_of_isViscSuper⟩

/-- Challenge: the non-degeneracy suite. -/
theorem challenge_nondegeneracy :
    SmallestSuperNondegStatement ∧ ExteriorBallNondegStatement ∧ NondegEquivStatement ∧
      DownwardNondegStatement :=
  ⟨IsLocalSmallestSuper.isUniformlyNondegenerateNear, exists_le_of_exteriorBall,
    nondegenerate_sup_iff_average, IsDownwardMinimizer.isUniformlyNondegenerateNear⟩

/-- Challenge: non-degeneracy of local largest subsolutions in `d = 2` (Abedin–Feldman–Stinson,
Theorem B.1, after Orcan-Ekmekci). -/
theorem challenge_nondegeneracy_largest_sub_2d : LargestSubNondeg2DStatement :=
  isNondegenerateAt_of_isLocalLargestSub

/-- Challenge: quantitative non-degeneracy, with constants depending only on the data: local
smallest supersolutions (`q₀ / (8d)`), downward minimizers (`q₀ / (8 d e^{d/2})`), and local
largest subsolutions in `d = 2` (`c(q₀, K)`). -/
theorem challenge_nondegeneracy_quant :
    SmallestSuperNondegQuantStatement ∧ DownwardNondegQuantStatement ∧
      LargestSubNondeg2DQuantStatement :=
  ⟨IsLocalSmallestSuper.exists_le_of_closedBall_subset,
    IsDownwardMinimizer.exists_le_of_closedBall_subset, exists_pos_le_of_isLocalLargestSub⟩

/-- Challenge: the exterior-ball lemma with domain and exterior ball of the same radius
(Abedin–Feldman–Stinson, Lemma B.2). -/
theorem challenge_exterior_ball_same_radius : ExteriorBallSameRadiusStatement :=
  exists_le_of_exteriorBall_sameRadius'

/-! ### De Silva's flatness theory -/

/-- Challenge: De Silva's Harnack inequality for flat solutions. -/
theorem challenge_flat_harnack : FlatHarnackStatement := flat_harnack

/-- Challenge: De Silva's improvement of flatness. -/
theorem challenge_improvement : ImprovementStatement := improvement_of_flatness

/-- Challenge: flat free boundaries are `C^{1,γ}` graphs, and flat solutions are classical. -/
theorem challenge_flat_regularity : FlatGraphStatement ∧ FlatClassicalStatement :=
  ⟨isC1GammaHypersurfaceNear_of_flat, isClassicalNear_of_flat⟩

/-! ### Smooth charts at flat free-boundary points -/

/-- Challenge: a smooth one-sided chart at a flat free-boundary point of a local minimizer
(Kinderlehrer–Nirenberg). -/
theorem challenge_flat_chart : FlatChartStatement := flat_chart

/-- Challenge: the quantitative `C^{2,α}` chart at a flat free boundary. -/
theorem challenge_quant_flat_chart : QuantFlatChartStatement := quantFlatChart

/-- Challenge: the quantitative third-derivative bound at a flat free boundary. -/
theorem challenge_quant_flat_chart_three : QuantFlatChartThreeStatement := quantFlatChartThree

/-! ### Classical solutions and blow-up classification -/

/-- Challenge: classical solutions are viscosity solutions. -/
theorem challenge_classical_visc : ClassicalViscStatement := IsClassicalSolution.isViscSolution

/-- Challenge: classical solutions satisfy the inner-variation identity. -/
theorem challenge_classical_inner_variation : ClassicalInnerVarStatement :=
  IsClassicalSolution.integral_innerVarIntegrand_eq_zero

/-- Challenge: the Alt–Caffarelli gradient bound, with a modulus depending on the Lipschitz
bound. -/
theorem challenge_classical_lipschitz_bound : ClassicalLipschitzBoundStatement :=
  classical_lipschitz_bound

/-- Challenge: planar classification of 1-homogeneous inner variational solutions. -/
theorem challenge_planar_classification : PlanarHomogeneousClassificationStatement :=
  classification_homogeneous_planar

/-! ### The two-phase problem -/

/-- Challenge: the Friedland–Hayman inequality in every dimension `d ≥ 2`. -/
theorem challenge_friedland_hayman : FriedlandHaymanStatement := friedlandHayman

/-- Challenge: the Alt–Caffarelli–Friedman monotonicity formula in every dimension `d ≥ 2`, with
no Friedland–Hayman hypothesis. -/
theorem challenge_acf_monotone : ∀ d : ℕ, 2 ≤ d → ACFMonotoneIn d := fun _ hd ↦ acfMonotoneIn hd

/-- Challenge: Weiss monotonicity for sign-changing local minimizers. -/
theorem challenge_weiss_monotone : WeissMonotoneStatement := weissMonotone

/-- Challenge: Weiss monotonicity in a ball, with rigidity. -/
theorem challenge_weiss_monotone_local : WeissMonotoneLocalStatement := weissMonotoneLocal

/-- Challenge: `1`-homogeneous two-phase functions are two-plane functions (after De
Philippis–Spolaor–Velichkov, Lemma 2.2). -/
theorem challenge_homogeneous_two_phase : ∀ d : ℕ, HomogeneousTwoPhaseIn d :=
  homogeneousTwoPhaseIn

/-- Challenge: classification of global two-phase minimizers (after Alt–Caffarelli–Friedman). -/
theorem challenge_two_phase_classification : TwoPhaseClassificationStatement :=
  twoPhaseClassification

/-- Challenge: classification of global two-phase minimizers in dimensions `d ≤ 4`, proved with
the explicit low-dimensional Friedland–Hayman inequality. -/
theorem challenge_two_phase_classification_le_four :
    ∀ d : ℕ, d ≤ 4 → TwoPhaseClassificationIn d :=
  fun _ hd ↦ twoPhaseClassificationIn_of_le_four hd

/-- Challenge: connectedness of the positive phase of a global minimizer
(Edelen–Spolaor–Velichkov (2024), Theorem 2.3). -/
theorem challenge_pos_set_preconnected : PosSetPreconnectedStatement := posSetPreconnected

/-- Challenge: dimension of the singular set (Weiss (1999)). -/
theorem challenge_singular_set_dimension : SingularSetDimensionStatement := singularSetDimension

/-- Challenge: gradient bound for monotone free boundaries (De Silva–Jerison (2011),
Theorem 1.1). -/
theorem challenge_de_silva_jerison_cylinder : DeSilvaJerisonCylinderStatement :=
  deSilvaJerisonCylinder

/-- Challenge: monotone one-homogeneous global minimizers are half-plane solutions. -/
theorem challenge_monotone_cone_flat : MonotoneConeFlatStatement := monotoneConeFlat

end EllipticBernoulli.Comparator
