import Catalogue.Properties.FischerGroupFi24PowerAB28
import Catalogue.Properties.FischerGroupFi24ProductAB

/-! The kernel check that the product of the stored `P28` and `AB`, in the bitsliced representation of
`Catalogue.Properties.BitslicedTernaryMatrices`, is the identity: the relation `(ab)^{29} = 1` of
the standard generators of `Fi_24'`. -/

namespace Catalogue.Properties.FischerGroupFi24PowerAB29

open Catalogue.Properties.UnprovedSimpleGroups Catalogue.Properties.BitslicedTernaryMatrices
open Catalogue.Properties.FischerGroupFi24PowerAB28 (P28)
open Catalogue.Properties.FischerGroupFi24ProductAB (AB)

/-- The product of `P28` and `AB` is the identity. -/
theorem chk : mul 781 P28 AB = one 781 := by
  decide +kernel

end Catalogue.Properties.FischerGroupFi24PowerAB29
