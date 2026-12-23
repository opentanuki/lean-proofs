import Catalogue.LorentzLieAlgebra

/-! Checks of the definitions against the records O000325 and M001116: the structure constants against
the multiplication table of the object's page, and the bracket of two sample elements against the record's formula `(a_1 × a_2 - b_1 × b_2, a_1 × b_2 - a_2 × b_1)`. The table agrees outside Lean with the commutators of the record's matrices `J_a` and `K_a`. -/

namespace Catalogue.Tests.LorentzLieAlgebra

open Catalogue OpenTanuki

example : LorentzLieAlgebra.tensor ℤ = fun a b c => (![![![0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, -1, 0]], ![![0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0]], ![![0, 1, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0], ![0, 1, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0], ![0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]]] : Fin 6 → Fin 6 → Fin 6 → ℤ) a b c := by
  decide +kernel

example : (StructAlg.equivFun (lorentzLieBracket ℤ (StructAlg.equivFun.symm ![1, -2, 3, 2, 0, -1])
    (StructAlg.equivFun.symm ![4, 0, -1, 1, 3, 2])) : Fin 6 → ℤ) = ![-1, 18, 2, -13, -1, 5] := by
  decide +kernel

end Catalogue.Tests.LorentzLieAlgebra
