module

public import ThirteenPlanes.AlbertGrading.Recognition.Normalization

@[expose] public section

/-! Recognition of the graded system, and the thirteen-plane systems with exactly 52 positive
shares.

`recognition` identifies a system from the reference quartet and a frame orthogonal to its octet.
`sparsest` uses the normalization of an ordered unbiased pair in `J_T`, the compact real form of
Tits's first construction, which follows from Lemma 4.4(i) of the paper for the octonions. -/

namespace ThirteenPlanes.AlbertGrading

/-- Theorem 5.4 of the companion, from Lemma 4.4(i) of the paper for the octonions. -/
theorem sparsest (h3 : FrameProperties.NormalFormOctonion) : Statements.Sparsest :=
  sparsest_of_pairNormalization (pairNormalization_of_normalForm h3)

end ThirteenPlanes.AlbertGrading
