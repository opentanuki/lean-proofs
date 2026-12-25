import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.ConformalGeometricAlgebra

/-! Over every field, the left contraction of conformal geometric algebra `Cl_{4,1}` has tensor rank
at least `32`. The scalar blade `e_∅` is a left unit of the left contraction, so its values span the
whole algebra, whose dimension is `32`. -/

namespace ConformalGeometricAlgebra.R010023

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the left contraction of conformal geometric algebra `Cl_{4,1}` over `F`
has tensor rank at least `32`: the blade `e_∅` with index `0` is a left unit. -/
theorem main (F : Type*) [Field F] :
    32 ≤ bilinearRank (conformalGeometricAlgebraLeftContraction F) := by
  have h := finrank_le_bilinearRank_of_left_unit (conformalGeometricAlgebraLeftContraction F)
    (Pi.single ⟨0, Nat.two_pow_pos _⟩ 1) (tensorBilin_left_unit _ _ fun j o => by
      simp [Fin.ext_iff])
  rw [finrank_eq_of_basis (ConformalGeometricAlgebra.basis F)] at h
  exact h

end ConformalGeometricAlgebra.R010023
