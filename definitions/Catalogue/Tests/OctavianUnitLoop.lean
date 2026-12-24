import Catalogue.OctavianUnitLoopAlgebra
import OpenTanuki.Standard.CayleyDickson

/-! Checks of the definition of the loop of unit octavians and its algebra against the records
O000612, O000613, and the maps M002231 to M002236. The table of the loop is checked against the
octonion product computed independently from the Cayley-Dickson signs `cdSign 3` of the library: for
sampled pairs of units, twice the doubled coordinates of their product equal the octonion product of
their doubled coordinates. The other checks are the order, the identity, the central element
`-e_0`, and the failure of associativity at `e_1`, `e_2`, `e_4`. -/

namespace Catalogue.Tests.OctavianUnitLoop

open Catalogue OpenTanuki Structures OctavianUnitLoop

/-- The unit numbered `i`. -/
def u (i : Fin 240) : OctavianUnitLoop := OctavianUnitLoop.equiv.symm i

/-- The octonion product, in the Cayley-Dickson basis, of the units numbered `i` and `j`, from their
doubled coordinates: four times the coordinate `c` of their product. -/
def octonionProduct4 (i j c : ℕ) : ℤ :=
  ∑ a : Fin 8, ∑ b : Fin 8, if (a.val ^^^ b.val) = c then
    cdSign 3 a.val b.val * doubledCoordinate i a.val * doubledCoordinate j b.val else 0

/-- The table of the loop agrees with the octonion product at the units numbered `i` and `j`. -/
def agrees (i j : Fin 240) : Bool :=
  (List.range 8).all fun c =>
    2 * doubledCoordinate (OctavianUnitLoop.equiv (u i * u j)) c = octonionProduct4 i j c

example : agrees 1 2 = true ∧ agrees 20 37 = true ∧ agrees 100 200 = true := by
  decide +kernel

example : agrees 239 17 = true ∧ agrees 16 31 = true ∧ agrees 155 155 = true := by
  decide +kernel

/-! The products of the sampled pairs, numbered as in the record. -/

example : OctavianUnitLoop.equiv (u 1 * u 2) = 3 ∧ OctavianUnitLoop.equiv (u 20 * u 37) = 77 ∧
    OctavianUnitLoop.equiv (u 100 * u 200) = 192 ∧ OctavianUnitLoop.equiv (u 239 * u 17) = 80 := by
  decide +kernel

/-! The loop has 240 elements, `e_0` (numbered `0`) is its identity, and `-e_0` (numbered `8`)
commutes with every unit and squares to the identity. -/

example : Fintype.card OctavianUnitLoop = 240 :=
  Fintype.card_fin 240

example : ∀ i : Fin 240, u 8 * u i = u i * u 8 := by
  decide +kernel

example : u 8 * u 8 = u 0 ∧ (1 : OctavianUnitLoop) = u 0 := by
  decide +kernel

/-! The units `e_1`, `e_2`, `e_4` (numbered `1`, `2`, `4`) satisfy `(e_1 e_2) e_4 = e_7` and
`e_1 (e_2 e_4) = -e_7` (numbered `7` and `15`). -/

example : (u 1 * u 2) * u 4 = u 7 ∧ u 1 * (u 2 * u 4) = u 15 := by
  decide +kernel

/-! The algebra: products of basis elements follow the table of the loop. -/

example (R : Type*) [CommRing R] :
    OctavianUnitLoopAlgebra.basis R 1 * OctavianUnitLoopAlgebra.basis R 2 = OctavianUnitLoopAlgebra.basis R 3 := by
  rw [OctavianUnitLoopAlgebra.basis, MagmaAlgebra.basis_mul_basis]
  congr 1

example (R : Type*) [CommRing R] :
    unitOctavianLoopAlgebraAssociator R (OctavianUnitLoopAlgebra.basis R 1) (OctavianUnitLoopAlgebra.basis R 2)
      (OctavianUnitLoopAlgebra.basis R 4) = OctavianUnitLoopAlgebra.basis R 7 - OctavianUnitLoopAlgebra.basis R 15 := by
  rw [unitOctavianLoopAlgebraAssociator, MagmaAlgebra.associatorMap, Hypercomplex.associatorMap_apply,
    OctavianUnitLoopAlgebra.basis]
  simp only [MagmaAlgebra.basis_mul_basis]
  congr 2

end Catalogue.Tests.OctavianUnitLoop
