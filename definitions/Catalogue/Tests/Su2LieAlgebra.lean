import Catalogue.Su2LieAlgebra

/-! Checks of the definitions of `su(2)` against the records O000322 and M001113: the structure
constants against the multiplication table of the object's page, and the bracket of two sample
elements over `ℚ` against the record's formula, the cross product of their coordinates. The matrix
construction of the record is the theorem `Su2LieAlgebra.pauli_commutator`. -/

namespace Catalogue.Tests.Su2LieAlgebra

open Catalogue OpenTanuki

example : structureTensor (Su2LieAlgebra.basis ℚ) = fun a b c =>
    (((![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]], ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]], ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]] : Fin 3 → Fin 3 → Fin 3 → ℤ) a b c : ℤ) : ℚ) := by
  rw [Su2LieAlgebra.basis, StructAlg.structureTensor_basis]
  decide +kernel

example : (StructAlg.equivFun (su2LieBracket ℚ (StructAlg.equivFun.symm fun k =>
    ((![1, -2, 3] : Fin 3 → ℤ) k : ℚ)) (StructAlg.equivFun.symm fun k =>
      ((![4, 0, -1] : Fin 3 → ℤ) k : ℚ))) : Fin 3 → ℚ) =
    fun k => ((![2, 13, 8] : Fin 3 → ℤ) k : ℚ) := by
  decide +kernel

end Catalogue.Tests.Su2LieAlgebra
