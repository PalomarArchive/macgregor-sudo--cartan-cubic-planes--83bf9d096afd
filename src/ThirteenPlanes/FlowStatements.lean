module

public import ThirteenPlanes.EikonalRigidityStatements
public import ThirteenPlanes.PencilFlow.TensorStatements

@[expose] public section

/-! Proposition types for the five numbered results on the one-loop flow in Section 8 and
Appendix A.3 of the companion. -/

namespace ThirteenPlanes.PencilFlow

open Statements

/-- The gradient lemma for all cubics, and the flow results for a complete system of planes. -/
structure FlowResults (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : Prop where
  gradientScaling : GradientScaling V
  gradientPotential : GradientPotential V
  gradientOfOneLoopPotential : Gradient V
  gradientDissipation : GradientDissipation V
  pencilContractions : PencilContractions V
  pencilInvariant : PencilInvariant V
  coefficientEquations : FlowCoordinates V
  fixedRatios : FixedRatios V
  positiveMixing_tendsToRound : PositiveMixingLimit V
  equalSplitEnergy : EqualSplitEnergy V
  infraredExponent : InfraredExponent V
  pencilFloorConditions : PencilFloorConditions V
  relativeVarianceDescent : VarianceC V

/-- The minimum of the A-function, and its Hessian on the orbit of an eikonal cubic, on a nonzero
Euclidean space. -/
structure PotentialResults (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] : Prop where
  potentialFloor : VarianceA V
  harmonicIsotropicFloor : VarianceB V
  roundPointHessianSpectrum : HessianA V
  roundPointHessianMultiplicities : HessianB V
  roundOrbitLocalConvergence : HessianC V

end ThirteenPlanes.PencilFlow
