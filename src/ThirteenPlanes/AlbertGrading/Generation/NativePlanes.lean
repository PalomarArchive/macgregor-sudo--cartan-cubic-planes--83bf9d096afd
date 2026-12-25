module

public import ThirteenPlanes.Cartan.FramePlanes
public import ThirteenPlanes.AlbertGrading.Generation.Generation

@[expose] public section

/-! Every plane of the Albert algebra is the plane of a Jordan frame. -/

namespace ThirteenPlanes.AlbertGrading

/-- Each plane of the Albert algebra has a Jordan frame. -/
theorem nativeClosedPlaneHasFrame : FrameProperties.ClosedPlaneHasFrame := Cartan.nativeClosedPlane_has_frame

/-- Theorem 5.9(i) of the companion, on two planes. -/
theorem nativeGenerationTwoPlanes : Statements.GenerationTwoPlanes := generationTwoPlanes nativeClosedPlaneHasFrame

/-- Theorem 5.9(ii) of the companion, on three planes. -/
theorem nativeGenerationThreePlanes : Statements.GenerationThreePlanes := generationThreePlanes nativeClosedPlaneHasFrame

end ThirteenPlanes.AlbertGrading
