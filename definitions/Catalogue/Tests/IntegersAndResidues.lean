import Catalogue.Integers
import Catalogue.IntegersModuloN

/-! Checks of the definitions of the records O000950 (Integers), M003101 (Integer multiplication),
O000951 (Integers modulo n), and M003102 (Modular multiplication). The expected values were
computed outside Lean from the records' formulas: the product `6 · (-7) = -42` and the residue
`5 · 7 = 35 ≡ 11 (mod 12)`. -/

namespace Catalogue.Tests.IntegersAndResidues

open Catalogue Module

/-! The basis `1` and the products. -/

example : Integers.basis 0 = 1 := by
  simp [Integers.basis]

example : integerMultiplication 6 (-7) = -42 := by
  simp [integerMultiplication]

example : IntegersModuloN.basis 12 0 = 1 := by
  simp [IntegersModuloN.basis]

example : modularMultiplication 12 5 7 = 11 := by
  simp [modularMultiplication]
  decide

example : modularMultiplication 7 3 5 = 1 := by
  simp [modularMultiplication]
  decide

end Catalogue.Tests.IntegersAndResidues
