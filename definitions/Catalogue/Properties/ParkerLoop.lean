import Catalogue.ParkerLoop
import Catalogue.Properties.CodeLoops

/-! The properties of the Parker loop that the record O000606 asserts, from the theorems on code
loops.

* The Parker loop is a diassociative Moufang loop, as every code loop is (`isMoufangLoop`,
  `isDiassociative`).
* The rows `b_2, b_3, b_5` of the generator matrix are octads that meet in three coordinates, an odd
  number, so the Parker loop is not associative (`triple_card`, `not_isAssociative`).
* The octads `b_2` and `b_3 + b_5` meet in two coordinates, so the Parker loop is not commutative
  (`pair_card`, `not_isCommutative`). -/

namespace Catalogue

open OpenTanuki Structures Properties

namespace ParkerLoop

/-- The codeword `Σ_i u_i b_i` of the Golay code with coordinates `u` in the rows `b_1, …, b_12` of
the generator matrix. -/
def word (u : Fin 12 → ZMod 2) : golayCode :=
  ⟨codeEncode golayMatrix u, ⟨u, rfl⟩⟩

/-- The rows `b_2`, `b_3`, and `b_5` of the generator matrix meet in three coordinates. -/
theorem triple_card :
    ((binarySupport (word (Pi.single 1 1)).val) ∩ (binarySupport (word (Pi.single 2 1)).val) ∩
      (binarySupport (word (Pi.single 4 1)).val)).card = 3 := by
  decide +kernel

/-- The octads `b_2` and `b_3 + b_5` meet in two coordinates. -/
theorem pair_card :
    ((binarySupport (word (Pi.single 1 1)).val) ∩
      (binarySupport (word (Pi.single 2 1 + Pi.single 4 1)).val)).card = 2 := by
  decide +kernel

/-- The Parker loop is a Moufang loop: `(xy)(zx) = x((yz)x)` for all its elements. -/
theorem isMoufangLoop : IsMoufangLoop ParkerLoop :=
  CodeLoops.isMoufangLoop _ _

/-- The Parker loop is diassociative: any two elements generate an associative subloop. -/
theorem isDiassociative : IsDiassociative ParkerLoop :=
  CodeLoops.isDiassociative _ _

/-- The Parker loop is not associative, since the octads `b_2, b_3, b_5` meet in three
coordinates. -/
theorem not_isAssociative : ¬Properties.IsAssociative ParkerLoop :=
  CodeLoops.not_isAssociative _ _
    ⟨word (Pi.single 1 1), word (Pi.single 2 1), word (Pi.single 4 1), by rw [triple_card]; decide⟩

/-- The Parker loop is not commutative, since the octads `b_2` and `b_3 + b_5` meet in two
coordinates. -/
theorem not_isCommutative : ¬Properties.IsCommutative ParkerLoop :=
  CodeLoops.not_isCommutative _ _
    ⟨word (Pi.single 1 1), word (Pi.single 2 1 + Pi.single 4 1), by rw [pair_card]⟩

end ParkerLoop

end Catalogue
