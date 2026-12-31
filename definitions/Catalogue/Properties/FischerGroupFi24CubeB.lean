import Catalogue.Properties.FischerGroupFi24Generators
import Catalogue.Properties.FischerGroupFi24SquareB

/-! The kernel check that the product of the stored `B2` and `B`, in the bitsliced representation of
`Catalogue.Properties.BitslicedTernaryMatrices`, is the identity: the relation `b^3 = 1` of the
standard generators of `Fi_24'`. -/

namespace Catalogue.Properties.FischerGroupFi24CubeB

open Catalogue.Properties.UnprovedSimpleGroups Catalogue.Properties.BitslicedTernaryMatrices
open Catalogue.Properties.FischerGroupFi24Generators (B)
open Catalogue.Properties.FischerGroupFi24SquareB (B2)

/-- The product of `B2` and `B` is the identity. -/
theorem chk : mul 781 B2 B = one 781 := by
  decide +kernel

end Catalogue.Properties.FischerGroupFi24CubeB
