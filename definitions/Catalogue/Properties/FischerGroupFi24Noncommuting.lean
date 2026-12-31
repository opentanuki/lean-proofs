import Catalogue.Properties.FischerGroupFi24ProductAB

/-! The kernel check that the entries `(0, 0)` of the stored product `AB` of the standard generators
of `Fi_24'` and of the product `BA` differ, in the bitsliced representation of
`Catalogue.Properties.BitslicedTernaryMatrices`. -/

namespace Catalogue.Properties.FischerGroupFi24Noncommuting

open Catalogue.Properties.UnprovedSimpleGroups Catalogue.Properties.BitslicedTernaryMatrices
open Catalogue.Properties.FischerGroupFi24Generators (A B)
open Catalogue.Properties.FischerGroupFi24ProductAB (AB)

/-- The entries `(0, 0)` of the stored `AB` and of the product `BA` differ. -/
theorem chk : toMat 781 AB ⟨0, by decide⟩ ⟨0, by decide⟩ ≠
    toMat 781 (mul 781 B A) ⟨0, by decide⟩ ⟨0, by decide⟩ := by
  decide +kernel

end Catalogue.Properties.FischerGroupFi24Noncommuting
