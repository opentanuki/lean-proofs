import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.PauliAlgebra

/-! Over every field, the outer product of the Pauli algebra `Cl_{3,0}` has tensor rank at least
`8`. The scalar blade `e_∅` is a left unit of the outer product, so its values span the whole
algebra, whose dimension is `8`. -/

namespace PauliAlgebra.R010027

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the outer product of the Pauli algebra `Cl_{3,0}` over `F` has tensor rank
at least `8`: the blade `e_∅` with index `0` is a left unit. -/
theorem main (F : Type*) [Field F] :
    8 ≤ bilinearRank (pauliAlgebraOuterProduct F) := by
  have h := finrank_le_bilinearRank_of_left_unit (pauliAlgebraOuterProduct F)
    (Pi.single ⟨0, Nat.two_pow_pos _⟩ 1) (tensorBilin_left_unit _ _ fun j o => by
      simp [Fin.ext_iff])
  rw [finrank_eq_of_basis (PauliAlgebra.basis F)] at h
  exact h

end PauliAlgebra.R010027
