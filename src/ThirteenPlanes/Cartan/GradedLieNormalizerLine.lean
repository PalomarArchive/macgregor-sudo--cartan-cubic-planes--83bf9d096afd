module

public import ThirteenPlanes.Cartan.GradedLieNormalizerNative
public import ThirteenPlanes.Cartan.GradedLineRestrictionNativeCore

@[expose] public section

/-! Exponential normalization of the derivations whose grades lie on a projective line. -/

namespace ThirteenPlanes.Cartan

open AlbertGrading.Grading

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Exponential normalization of the real operators whose grades lie on a projective line. -/
theorem albertExp_normalizes_rawGradingLine {ρ : TernaryAction} (hρ : IsTernaryGrading ρ)
    (l : SignedPlaneIndex) (D : NativeAlbertDerivations)
    (hD : D.val ∈ (albertGradingBasis hρ).realLineDerivations (signedProjectiveLine l)) :
    let S := (albertGradingBasis hρ).realLineDerivations (signedProjectiveLine l)
    let k := albertExpCompactAutomorphism (nativeAlbertDerivationSkewEquiv D)
    S.map k.equiv.conj.toLinearMap = S :=
  albertExpCompactAutomorphism_normalizes (nativeAlbertDerivationSkewEquiv D)
    ((albertGradingBasis hρ).realLineDerivations (signedProjectiveLine l))
    (fun _ hX => (albertGradingBasis hρ).realLineDerivations_bracket (signedProjectiveLine l) hD hX)

/-- The same normalization for these operators as a subspace of the Albert derivations. -/
theorem nativeAlbertExp_normalizes_realLineDerivations {ρ : TernaryAction} (hρ : IsTernaryGrading ρ)
    (l : SignedPlaneIndex) (D : NativeAlbertDerivations)
    (hD : D.val ∈ (albertGradingBasis hρ).realLineDerivations (signedProjectiveLine l)) :
    let T := ((albertGradingBasis hρ).realLineDerivations (signedProjectiveLine l)).comap
      nativeAlbertDerivations.toSubmodule.subtype
    let k := albertExpCompactAutomorphism (nativeAlbertDerivationSkewEquiv D)
    T.map (nativeAlbertLieAction k).toLinearEquiv.toLinearMap = T :=
  nativeAlbertExp_normalizes_comap D ((albertGradingBasis hρ).realLineDerivations (signedProjectiveLine l))
    (fun _ hX => (albertGradingBasis hρ).realLineDerivations_bracket (signedProjectiveLine l) hD hX)

end

end ThirteenPlanes.Cartan
