module

public import ThirteenPlanes.AlbertGrading.Generation.Generation
public import ThirteenPlanes.Graded.Frames

@[expose] public section

/-! Nonvacuity of the hypotheses of Lemma 5.8 and Theorem 5.9 of the companion. -/

noncomputable section

namespace ThirteenPlanes.AlbertGrading

open AlbertSequential

/-- A unit imaginary octonion exists, and the whole Albert algebra contains `H₃(ℂ_u)`. -/
example : ∃ u : Octonion, octonionReal u = 0 ∧ octNormSq u = 1 ∧
    ∀ x : Albert, (∀ k : Fin 3, x.2 k ∈ complexLine u) → x ∈ (⊤ : NativeJordanSubalgebra).carrier :=
  ⟨octI, rfl, by
    norm_num [octNormSq, octDot, octonionMul, octonionConj, octonionReal, octI],
    fun _ _ => trivial⟩

/-- A thirteen-plane system exists (the graded system), and any two of its
frames have orthogonal frame planes. -/
example : ∃ c : TightNativeCode,
    (nativeFramePlane (c.point 0)).IsOrtho (nativeFramePlane (c.point 1)) ∧
    (nativeFramePlane (c.point 0)).IsOrtho (nativeFramePlane (c.point 2)) ∧
    (nativeFramePlane (c.point 1)).IsOrtho (nativeFramePlane (c.point 2)) :=
  ⟨Graded.nativeCode, Graded.nativeCode.planes_orthogonal (by decide),
    Graded.nativeCode.planes_orthogonal (by decide), Graded.nativeCode.planes_orthogonal (by decide)⟩

end ThirteenPlanes.AlbertGrading
