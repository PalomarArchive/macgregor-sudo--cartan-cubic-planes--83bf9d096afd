module

public import ThirteenPlanes.RoundContractions
public import ThirteenPlanes.PlaneContractions

@[expose] public section

/-! Compatibility names for the plane geometry of eikonal cubics used by the pencil flow. -/

open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace ThirteenPlanes.PencilFlow.Pencil

noncomputable section

open SymmetricCubic PlaneContractions

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {h : SymmetricCubic V} {c : ℝ}

/-- An eikonal cubic is `√(6c)` times a cubic with eikonal constant 1/6. -/
theorem normalize (round : IsRound h c) :
    ∃ (s : ℝ) (g : SymmetricCubic V), s ^ 2 = 6 * c ∧ 0 < s ∧ h = s • g ∧ HasSquareLaw g := by
  let s := Real.sqrt (6 * c)
  have hc := round.positive
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = 6 * c := Real.sq_sqrt (by positivity)
  refine ⟨s, s⁻¹ • h, hs2, hs, ?_, ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  · intro x
    have hscale : s⁻¹ ^ 2 * c = 1 / 6 := by
      rw [inv_pow, hs2]
      field_simp
    rw [SymmetricCubic.squareMap_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hs.le), mul_pow, round.square_norm, ← mul_assoc, hscale]
    ring

theorem polarized (round : IsRound h c) (x y z w : V) :
    ⟪h.L x y, h.L z w⟫ + ⟪h.L x z, h.L y w⟫ + ⟪h.L x w, h.L y z⟫ =
      c * (⟪x, y⟫ * ⟪z, w⟫ + ⟪x, z⟫ * ⟪y, w⟫ + ⟪x, w⟫ * ⟪y, z⟫) :=
  RoundCubics.polarized round x y z w

/-- The basis-index form of the polarized eikonal identity. -/
theorem polarized_coefficients (round : IsRound h c) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℝ V) (i j k l : ι) :
    Quartic.sq4 (h.coefficient e) i j k l = c * Quartic.piT i j k l :=
  RoundCubics.polarized_coefficients round e i j k l

variable [FiniteDimensional ℝ V]

/-- An eikonal cubic in dimension two is harmonic. -/
theorem traceFree_of_round_finrank_two (round : IsRound h c) (hdim : Module.finrank ℝ V = 2) :
    h.TraceFree :=
  RoundCubics.traceFree_of_round_finrank_two round hdim

variable {ι : Type*} {planes : PlaneDecomposition V ι}

/-- The restrictions to the planes are eikonal with the same constant. -/
theorem restriction_isRound (round : IsRound h c) (closed : IsClosedPlaneSystem h planes)
    (i : ι) : IsRound (planes.restriction i h) c :=
  RoundCubics.restriction_isRound round closed i

variable [Fintype ι]

/-- The pencil of an eikonal cubic along a complete system of planes has the plane data: the
diagonal part is the sum of the restrictions to the planes, each restriction is harmonic, and the
cubic vanishes on two arguments in a plane and one orthogonal to it. -/
theorem planePencil_hasPlaneData (round : IsRound h c) (closed : IsClosedPlaneSystem h planes) :
    HasPlaneData (planePencil h planes) planes :=
  RoundCubics.planePencil_hasPlaneData round closed

end

end ThirteenPlanes.PencilFlow.Pencil
