module

public import ThirteenPlanes.Cartan.GradedLieNormalizerLine
public import ThirteenPlanes.Cartan.GradedLineCartans

@[expose] public section

/-! The sum of the Cartan subalgebras of a projective line is normalized by the exponentials of its
elements. -/

namespace ThirteenPlanes.Cartan

open AlbertGrading.Grading

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The exponential of a derivation whose grades lie on a projective line normalizes the sum of the
four real Cartan subalgebras of that line. -/
theorem nativeAlbertExp_normalizes_gradedCartanLine {ρ : TernaryAction} (hρ : IsTernaryGrading ρ)
    (l : SignedPlaneIndex) (D : NativeAlbertDerivations)
    (hD : D.val ∈ (albertGradingBasis hρ).realLineDerivations (signedProjectiveLine l)) :
    let T := ⨆ p : {p : SignedPlaneIndex // signedPointOnLine p l},
      (albertGradingRealCartan hρ p.val).toSubmodule
    let k := albertExpCompactAutomorphism (nativeAlbertDerivationSkewEquiv D)
    T.map (nativeAlbertLieAction k).toLinearEquiv.toLinearMap = T := by
  dsimp only
  rw [iSup_realCartan_eq_comap_realLineDerivations hρ l]
  exact nativeAlbertExp_normalizes_realLineDerivations hρ l D hD

/-- The same exponential normalizes the traceless action of the derivations whose grades lie on the
line. -/
theorem albertExp_normalizes_traceGradingLine {ρ : TernaryAction} (hρ : IsTernaryGrading ρ)
    (l : SignedPlaneIndex) (D : NativeAlbertDerivations)
    (hD : D.val ∈ (albertGradingBasis hρ).realLineDerivations (signedProjectiveLine l)) :
    let S := (albertGradingBasis hρ).realLineDerivations (signedProjectiveLine l)
    let T := (albertSkewDerivationsIn S).map albertJordan.restrictDerivation
    let k := albertExpCompactAutomorphism (nativeAlbertDerivationSkewEquiv D)
    T.map (conjugateSkew ((albertJordanAction k).traceAction albertJordan)).toLinearMap = T :=
  albertExpCompactAutomorphism_normalizes_trace (nativeAlbertDerivationSkewEquiv D)
    ((albertGradingBasis hρ).realLineDerivations (signedProjectiveLine l))
    (fun _ hX => (albertGradingBasis hρ).realLineDerivations_bracket (signedProjectiveLine l) hD hX)

end

end ThirteenPlanes.Cartan
