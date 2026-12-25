module

public import ThirteenPlanes.FiniteGroup.CodeLifts
public import ThirteenPlanes.FiniteGroup.Invariants
public import ThirteenPlanes.FiniteGroup.LowDegree

@[expose] public section

/-! The finite code group of the graded model: the determinant-one relabellings of the grades,
lifted to isometries that preserve the cubic. A grade is an element of `(ℤ/3)³`, that is, a
character of the grading group. The lifts (`FiniteGroup.codeLift_exists`,
`FiniteGroup.codeLift_unique`) are followed by the invariant linear, bilinear and trilinear forms
(`FiniteGroup.codeInvariant_linear`, `FiniteGroup.codeInvariant_bilinear`,
`FiniteGroup.codeInvariant_trilinear`, `FiniteGroup.codeInvariant_cubic_iff`). -/
