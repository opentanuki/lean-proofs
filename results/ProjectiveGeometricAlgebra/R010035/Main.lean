import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.ProjectiveGeometricAlgebra

/-! Over every field, the inner product of projective geometric algebra `Cl_{3,0,1}` has tensor rank
at least `16`. The scalar blade `e_∅` is a left unit of the inner product, so its values span the
whole algebra, whose dimension is `16`. -/

namespace ProjectiveGeometricAlgebra.R010035

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the inner product of projective geometric algebra `Cl_{3,0,1}` over `F`
has tensor rank at least `16`: the blade `e_∅` with index `0` is a left unit. -/
theorem main (F : Type*) [Field F] :
    16 ≤ bilinearRank (projectiveGeometricAlgebraInnerProduct F) := by
  have h := finrank_le_bilinearRank_of_left_unit (projectiveGeometricAlgebraInnerProduct F)
    (Pi.single ⟨0, Nat.two_pow_pos _⟩ 1) (tensorBilin_left_unit _ _ fun j o => by
      simp [Fin.ext_iff, DegenerateCliffordAlgebras.sign])
  rw [finrank_eq_of_basis (ProjectiveGeometricAlgebra.basis F)] at h
  exact h

end ProjectiveGeometricAlgebra.R010035
