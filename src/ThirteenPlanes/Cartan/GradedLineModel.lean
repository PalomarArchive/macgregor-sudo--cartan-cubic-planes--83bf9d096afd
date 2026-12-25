module

public import ThirteenPlanes.Cartan.AlbertQutritGeneration
public import ThirteenPlanes.AlbertGrading.Grading.GradedSystem

@[expose] public section

/-! The Hermitian matrix model of the subalgebra J_ℓ of each projective line ℓ. -/

namespace ThirteenPlanes.Cartan

open AlbertGrading.Grading Graded

/-- For each projective line ℓ of a ternary grading, the subalgebra J_ℓ has a unital complex
Hermitian Jordan model. -/
theorem nativeGradedLine_has_hermitianModel {ρ : TernaryAction}
    (hρ : IsTernaryGrading ρ) (l : SignedPlaneIndex) :
    ∃ I : FullHermitian3 ≃ₗ[ℝ] lineAlgebraOf ρ l,
      (I hermitianOne).val = 1 ∧
      ∀ X Y, (I (fullHermitianProduct X Y)).val =
        Glennie.jordan (I X).val (I Y).val :=
  (AlbertGrading.graded_part_five nativeQutritGeneration hρ l).2.1

end ThirteenPlanes.Cartan
