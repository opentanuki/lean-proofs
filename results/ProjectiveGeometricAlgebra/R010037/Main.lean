import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.ProjectiveGeometricAlgebra

/-! Over every field, the regressive product `x ∨ y := J⁻¹(J(x) ∧ J(y))` of projective geometric
algebra `Cl_{3,0,1}` has tensor rank at least `16`. The complement map `J` sends the pseudoscalar
`e_{0123}` to the scalar blade, which is a left unit of the outer product, so `e_{0123}` is a left
unit of the regressive product and its values span the algebra. -/

namespace ProjectiveGeometricAlgebra.R010037

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the regressive product of projective geometric algebra over `F` has tensor
rank at least `16`: the pseudoscalar `e_{0123}`, the basis blade with index `15`, is a left unit,
because `J(e_{0123}) = e_∅` and `J⁻¹ (J y) = y`. -/
theorem main (F : Type*) [Field F] :
    16 ≤ bilinearRank (projectiveGeometricAlgebraRegressiveProduct F) := by
  have hJ : ProjectiveGeometricAlgebra.complement F (ProjectiveGeometricAlgebra.basis F 15) =
      Pi.single 0 1 := by
    rw [ProjectiveGeometricAlgebra.complement, Basis.constr_basis]
    simp
    have h0 : ProjectiveGeometricAlgebra.complementIndex 15 = 0 := rfl
    rw [h0]
    exact structAlg_basis_eq_single 0
  have h := finrank_le_bilinearRank_of_left_unit (projectiveGeometricAlgebraRegressiveProduct F)
    (ProjectiveGeometricAlgebra.basis F 15) fun y => by
      have hu : projectiveGeometricAlgebraOuterProduct F (Pi.single 0 1)
          (ProjectiveGeometricAlgebra.complement F y) = ProjectiveGeometricAlgebra.complement F y :=
        tensorBilin_left_unit _ _ (fun j o => by simp [Fin.ext_iff]) _
      simp only [projectiveGeometricAlgebraRegressiveProduct, LinearMap.compr₂_apply,
        LinearMap.compl₁₂_apply, hJ, hu]
      exact ProjectiveGeometricAlgebra.complementInv_complement y
  rw [finrank_eq_of_basis (ProjectiveGeometricAlgebra.basis F)] at h
  exact h

end ProjectiveGeometricAlgebra.R010037
