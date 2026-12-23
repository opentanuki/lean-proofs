import Catalogue.Se3LieAlgebra

/-! Checks of the definitions against the records O000324 and M001115: the structure constants against
the multiplication table of the object's page, and the bracket of two sample twists against the record's formula `(ω_1 × ω_2, ω_1 × v_2 - ω_2 × v_1)`. The table agrees outside Lean with the commutators of the record's `4 × 4` matrices. -/

namespace Catalogue.Tests.Se3LieAlgebra

open Catalogue OpenTanuki

example : Se3LieAlgebra.tensor ℤ = fun a b c => (![![![0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, -1, 0]], ![![0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0]], ![![0, 1, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0], ![0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]]] : Fin 6 → Fin 6 → Fin 6 → ℤ) a b c := by
  decide +kernel

example : (StructAlg.equivFun (se3LieBracket ℤ (StructAlg.equivFun.symm ![1, -2, 3, 2, 0, -1])
    (StructAlg.equivFun.symm ![4, 0, -1, 1, 3, 2])) : Fin 6 → ℤ) = ![2, 13, 8, -13, -1, 5] := by
  decide +kernel

end Catalogue.Tests.Se3LieAlgebra
