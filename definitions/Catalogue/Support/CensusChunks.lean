import Catalogue.Support.Census

/-! The Moufang check of a census row split by the first entry of the triples, so that a large
check is decided as one small kernel computation per first entry (`DivisionRow.moufangAt`) and
assembled by `DivisionRow.checkMoufang_eq`. -/

namespace Catalogue.Census

namespace DivisionRow

/-- The Moufang identity `(xy)(zx) = x((yz)x)` of the product of a row at the triples with first
entry `x`. -/
def moufangAt (r : DivisionRow) (x : ℕ) : Bool :=
  allBelow (fun y => allBelow (fun z =>
    entry r.order r.mul (entry r.order r.mul x y) (entry r.order r.mul z x) ==
      entry r.order r.mul x (entry r.order r.mul (entry r.order r.mul y z) x)) r.order) r.order

/-- The Moufang check of a row is the check of `moufangAt` at every first entry. -/
theorem checkMoufang_eq (r : DivisionRow) : r.checkMoufang = allBelow r.moufangAt r.order := rfl

end DivisionRow

end Catalogue.Census
