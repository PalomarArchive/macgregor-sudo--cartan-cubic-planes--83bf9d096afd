/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ThirteenPlanes.Graded.Characters

@[expose] public section

/-! The automorphisms of the compact Albert algebra that define the ternary grading. -/

namespace ThirteenPlanes.Cartan

noncomputable section

/-- Every element of the grading group acts as an automorphism of the compact Albert algebra. -/
def nativeChargeAutomorphism (s : Charge) : Glennie.CompactAutomorphism where
  equiv := Graded.nativeCharacterAction s
  map_jordan := Graded.nativeCharacterAction_product s
  map_trace := Graded.nativeCharacterAction_trace s

end

end ThirteenPlanes.Cartan
