import Catalogue.Sl2LieAlgebra

/-! Checks of the definitions of `sl_2` against the records of the Lie algebra and its bracket: the
structure constants in the basis of the record against the commutators of the basis matrices, whose
coordinates are found outside Lean by solving linear systems, and the bracket of two sample
elements over `ℚ`. -/

namespace Catalogue.Tests.Sl2LieAlgebra

open Catalogue OpenTanuki

example : structureTensor (Sl2LieAlgebra.basis ℚ) = fun a b c =>
    (((![![![0, 0, 0], ![0, 0, 1], ![-2, 0, 0]], ![![0, 0, -1], ![0, 0, 0], ![0, 2, 0]], ![![2, 0, 0], ![0, -2, 0], ![0, 0, 0]]] : Fin 3 → Fin 3 → Fin 3 → ℤ) a b c : ℤ) : ℚ) := by
  rw [Sl2LieAlgebra.basis, SpecialLinearLieAlgebras.basis, StructAlg.structureTensor_basis]
  decide +kernel

/-- A sample element of `sl_2(ℚ)`. -/
abbrev x : Sl2LieAlgebra ℚ := StructAlg.equivFun.symm fun k => ((![-1, -3, 2] : Fin 3 → ℤ) k : ℚ)

/-- A sample element of `sl_2(ℚ)`. -/
abbrev y : Sl2LieAlgebra ℚ := StructAlg.equivFun.symm fun k => ((![-1, 2, 0] : Fin 3 → ℤ) k : ℚ)

example : (StructAlg.equivFun (sl2LieBracket ℚ x y) : Fin 3 → ℚ) =
    fun k => ((![-4, -8, -5] : Fin 3 → ℤ) k : ℚ) := by
  decide +kernel

end Catalogue.Tests.Sl2LieAlgebra
