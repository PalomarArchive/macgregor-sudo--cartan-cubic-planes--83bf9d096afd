module

public import ThirteenPlanes.Cartan.AlbertQutritGeneration
public import ThirteenPlanes.AlbertGrading.Grading.GradedSystem

@[expose] public section

/-! Geometric inputs for graded Albert systems. -/

namespace ThirteenPlanes.AlbertGrading

/-- Two frames with orthogonal planes generate a copy of `H₃(ℂ)` (from
`Cartan.nativeQutritGeneration`). -/
theorem nativeQutritGeneration : FrameProperties.QutritGeneration := Cartan.nativeQutritGeneration

/-- The graded system for every ternary grading. -/
theorem nativeGradedSystem : Statements.GradedSystem := gradedSystem nativeQutritGeneration

end ThirteenPlanes.AlbertGrading
