import Catalogue.AlternatingGroupAlgebras
import Catalogue.ProjectiveSpecialLinearGroupAlgebras
import Catalogue.SporadicSimpleGroupAlgebras

/-! Tests of the group algebras of the finite simple groups, records O000545 to O000561, and their
maps, against values computed independently in Python: the group commutator map on basis elements
of the group algebra of the symmetric group `S_3`, where the permutation `σ τ` applies `τ` first, and
the number `n!/2` of basis elements of the alternating group algebras. -/

namespace Catalogue.Tests.SimpleGroupAlgebras

open Catalogue

/-- The three-cycle with one-line notation `(2, 0, 1)`, which sends `0 ↦ 2`, `1 ↦ 0`, and `2 ↦ 1`. -/
private def cycle : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

/-- The commutator `g⁻¹h⁻¹gh` of the transpositions `g = (0 1)` and `h = (1 2)` of `S_3` is the
three-cycle with one-line notation `(2, 0, 1)`. -/
example : SimpleGroupAlgebras.groupCommutatorMap (Equiv.Perm (Fin 3)) ℤ
    (MonoidAlgebra.single (Equiv.swap 0 1) 1) (MonoidAlgebra.single (Equiv.swap 1 2) 1) =
      MonoidAlgebra.single cycle 1 := by
  rw [SimpleGroupAlgebras.groupCommutatorMap_single]
  congr 1
  decide

/-- The commutator of two commuting elements is the identity. -/
example : SimpleGroupAlgebras.groupCommutatorMap (Equiv.Perm (Fin 4)) ℤ
    (MonoidAlgebra.single (Equiv.swap 0 1) 1) (MonoidAlgebra.single (Equiv.swap 2 3) 1) =
      MonoidAlgebra.single 1 1 := by
  rw [SimpleGroupAlgebras.groupCommutatorMap_single]
  congr 1
  decide

/-- The alternating group algebras `R[A_3]` and `R[A_5]` have dimensions `3` and `60`. -/
example : (AlternatingGroupAlgebras.oneLineNotations 3).card = 3 :=
  AlternatingGroupAlgebras.card_oneLineNotations 3 (by norm_num)

example : (AlternatingGroupAlgebras.oneLineNotations 5).card = 60 :=
  AlternatingGroupAlgebras.card_oneLineNotations 5 (by norm_num)

example : Fintype.card (AlternatingGroups 5) = 60 := by
  rw [card_alternatingGroup, Fintype.card_fin]
  decide

/-- The group commutator map of the group algebra of the Mathieu group `M_{11}`, one of the algebras
`R[G]` of the sporadic groups, sends a pair of equal basis elements to the identity element. -/
example (g : SporadicSimpleGroupAlgebras.group .M11) :
    sporadicSimpleGroupAlgebraGroupCommutator .M11 ℤ (MonoidAlgebra.single g 1)
      (MonoidAlgebra.single g 1) = MonoidAlgebra.single 1 1 := by
  rw [sporadicSimpleGroupAlgebraGroupCommutator, SimpleGroupAlgebras.groupCommutatorMap_single]
  congr 1
  group

end Catalogue.Tests.SimpleGroupAlgebras
