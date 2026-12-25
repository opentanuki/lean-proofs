import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.SpacetimeAlgebra

/-! Over every field, the outer product of the spacetime algebra `Cl_{1,3}` has tensor rank at least
`16`. The scalar blade `γ_∅` is a left unit of the outer product, so its values span the whole
algebra, whose dimension is `16`. -/

namespace SpacetimeAlgebra.R010041

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the outer product of the spacetime algebra `Cl_{1,3}` over `F` has tensor
rank at least `16`: the blade `e_∅` with index `0` is a left unit. -/
theorem main (F : Type*) [Field F] :
    16 ≤ bilinearRank (spacetimeAlgebraOuterProduct F) := by
  have h := finrank_le_bilinearRank_of_left_unit (spacetimeAlgebraOuterProduct F)
    (Pi.single ⟨0, Nat.two_pow_pos _⟩ 1) (tensorBilin_left_unit _ _ fun j o => by
      simp [Fin.ext_iff])
  rw [finrank_eq_of_basis (SpacetimeAlgebra.basis F)] at h
  exact h

end SpacetimeAlgebra.R010041
