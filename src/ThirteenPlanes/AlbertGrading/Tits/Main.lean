module

public import ThirteenPlanes.AlbertGrading.Tits.GradingGroup
public import ThirteenPlanes.AlbertGrading.Tits.NonVacuity

@[expose] public section

/-! The ternary grading and the frame orthogonal to the octet, in the coordinates of Tits's
first construction.

The compact involution preserves the product. The explicit product agrees with
the polarized square, and the frame orthogonal to the octet has the prescribed clock element.
In Lean names `exterior` means that the plane of the frame is orthogonal to the octet `Q₀⁰`, the
traceless part of `Q₀ = {(A,0,0)}`. -/

namespace ThirteenPlanes.AlbertGrading

/-- Lemma 3.4 of the companion. -/
/- For the ternary Albert grading in the coordinates of Tits's first construction, see C. Draper
Fontanals and C. Martín González (arXiv:math/0703840, §3.4) and Elduque and Kochetov
(§4.5, Theorem 4.8). This construction checks the action and graded products explicitly. -/
theorem titsLemma : Statements.TitsLemma :=
  ⟨fun _ hU => adPart hU, phiPart, fun _ hR => psiPart hR, titsBasis_zero, titsBasis_involution,
    titsBasis_traceForm, titsBasis_product_dependent, titsBasis_product_independent, partThree⟩

/-- The clock element of `exteriorPoint` is `ι₂(1) = u_{(0,0,2)}`, in the basis of
Lemma 3.4(ii) of the companion. -/
theorem exteriorPoint_contrast_eq_titsBasis :
    titsContrast exteriorPoint = titsBasis (chargeFrom 0 2) := by
  have hw : weylMatrix 0 = (1 : Matrix (ZMod 3) (ZMod 3) ℂ) := by
    ext i j; simp [weylMatrix, Matrix.one_apply]
  rw [exteriorPoint_contrast, titsBasis, weylD_eq_weylMatrix]
  have h : ((chargeFrom 0 2 0, chargeFrom 0 2 1) : WeylLabel) = 0 := rfl
  rw [h, hw]
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  simp [iota, chargeFrom, h20, h21]
  rfl

end ThirteenPlanes.AlbertGrading
