module

public import ThirteenPlanes.Contracts

@[expose] public section

/-! Geometric inputs for the results on planes. The eikonal constant is arbitrary and positive.

In the comments of this library, as in Definition 2.9 of the paper, a plane is a two-dimensional
subspace closed under the cubic product, unless the comment speaks of another kind of plane, such
as a projective plane or the plane of two couplings. A `PlaneDecomposition` alone assumes only
orthogonal two-dimensional subspaces; that they are closed is a separate hypothesis. -/

open scoped BigOperators

namespace ThirteenPlanes

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The cubic is eikonal with eikonal constant `c > 0`: the squared norm of the cubic product of a
vector with itself is `c` times the fourth power of its norm. -/
structure IsRound (h : SymmetricCubic V) (c : ℝ) : Prop where
  positive : 0 < c
  square_norm : ∀ x : V, ‖h.squareMap x‖ ^ 2 = c * ‖x‖ ^ 4

/-- A real subspace closed under the cubic product. -/
def IsClosedPiece (h : SymmetricCubic V) (U : Submodule ℝ V) : Prop :=
  ∀ ⦃x y : V⦄, x ∈ U → y ∈ U → h.L x y ∈ U

/-- Each member of an orthogonal decomposition of the space into two-dimensional subspaces is
closed. -/
def IsClosedPlaneSystem {ι : Type*} (h : SymmetricCubic V)
    (planes : PlaneDecomposition V ι) : Prop :=
  ∀ i, IsClosedPiece h (planes.plane i)

variable [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]

/-- The pencil of the diagonal part and the rest of the cubic. The diagonal part is the sum of the
projected plane restrictions. -/
noncomputable def planePencil (h : SymmetricCubic V) (planes : PlaneDecomposition V ι) :
    CubicPair V :=
  let diagonal := ∑ i, h.pullback (planes.proj i)
  ⟨diagonal, h - diagonal⟩

@[simp] theorem planePencil_at_one (h : SymmetricCubic V) (planes : PlaneDecomposition V ι) :
    interactionCubic (planePencil h planes) 1 = h := by
  rw [interactionCubic_one]
  dsimp [planePencil]
  abel

end ThirteenPlanes
