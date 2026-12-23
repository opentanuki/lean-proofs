import Catalogue.Sl3LieAlgebra

/-! Checks of the definitions of `sl_3` against the records of the Lie algebra and its bracket: the
structure constants in the basis of the record against the commutators of the basis matrices, whose
coordinates are found outside Lean by solving linear systems, and the bracket of two sample
elements over `ℚ`. -/

namespace Catalogue.Tests.Sl3LieAlgebra

open Catalogue OpenTanuki

example : structureTensor (Sl3LieAlgebra.basis ℚ) = fun a b c =>
    (((![![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![-2, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 1], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0]], ![![0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, -2, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 2, 0, 0]], ![![2, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, -2, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]] : Fin 8 → Fin 8 → Fin 8 → ℤ) a b c : ℤ) : ℚ) := by
  rw [Sl3LieAlgebra.basis, SpecialLinearLieAlgebras.basis, StructAlg.structureTensor_basis]
  decide +kernel

/-- A sample element of `sl_3(ℚ)`. -/
abbrev x : Sl3LieAlgebra ℚ := StructAlg.equivFun.symm fun k => ((![-1, -3, 2, 0, -2, 3, 1, -1] : Fin 8 → ℤ) k : ℚ)

/-- A sample element of `sl_3(ℚ)`. -/
abbrev y : Sl3LieAlgebra ℚ := StructAlg.equivFun.symm fun k => ((![-1, 2, 0, -2, 1, -1, 2, 0] : Fin 8 → ℤ) k : ℚ)

example : (StructAlg.equivFun (sl3LieBracket ℚ x y) : Fin 8 → ℚ) =
    fun k => ((![-2, 8, 4, 10, -2, -6, 3, 7] : Fin 8 → ℤ) k : ℚ) := by
  decide +kernel

end Catalogue.Tests.Sl3LieAlgebra
