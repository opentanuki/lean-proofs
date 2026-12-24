import OpenTanuki.RepresentationTheory.CompactLie
import OpenTanuki.FieldTheory.CyclotomicModel
import Catalogue.Su2LieAlgebra

/-! Checks of the compact Lie-algebra equivalence in the catalogue's ordered bases. -/

namespace OpenTanuki.Tests

open Module OpenTanuki.FieldTheory OpenTanuki.RepresentationTheory
open Catalogue LieAlgebra.SpecialLinear
open scoped Matrix

private theorem catalogueCrossBracket (R : Type*) [CommRing R] (i : Fin 3) :
    ⁅So3LieAlgebra.basis R i, So3LieAlgebra.basis R (i + 1)⁆ =
      So3LieAlgebra.basis R (i + 2) := by
  apply StructAlg.ext
  intro j
  change (StructAlg.basis i * StructAlg.basis (i + 1) : So3LieAlgebra R) j =
    (StructAlg.basis (i + 2) : So3LieAlgebra R) j
  rw [StructAlg.basis_mul_basis_apply]
  fin_cases i <;> fin_cases j <;> simp [So3LieAlgebra.tensor, StructAlg.basis_apply]

private noncomputable def catalogueCompactEquiv {F : Type*} [Field F] [CharZero F]
    (i : F) (hi : i * i = -1) : So3LieAlgebra F ≃ₗ⁅F⁆ sl (Fin 2) F :=
  crossBasisEquivSl2 (So3LieAlgebra.basis F) (catalogueCrossBracket F 0)
    (catalogueCrossBracket F 1) (catalogueCrossBracket F 2) i hi

set_option maxRecDepth 10000 in
private theorem gaussian_root_sq : CycModel.root 4 * CycModel.root 4 = (-1 : CycModel 4) := by
  decide +kernel

noncomputable example : So3LieAlgebra (CycModel 4) ≃ₗ⁅CycModel 4⁆ sl (Fin 2) (CycModel 4) :=
  catalogueCompactEquiv (CycModel.root 4) gaussian_root_sq

noncomputable example : sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ Su2LieAlgebra ℂ :=
  (catalogueCompactEquiv Complex.I Complex.I_mul_I).symm

example : IsEmpty (So3LieAlgebra ℚ ≃ₗ⁅ℚ⁆ sl (Fin 2) ℚ) :=
  isEmpty_lieEquivSl2_of_crossBasis (So3LieAlgebra.basis ℚ) (catalogueCrossBracket ℚ 0)
    (catalogueCrossBracket ℚ 1) (catalogueCrossBracket ℚ 2)

example (a : Fin 3) :
    (catalogueCompactEquiv Complex.I Complex.I_mul_I (Su2LieAlgebra.basis ℂ a)).val =
      Su2LieAlgebra.pauliMatrix a := by
  rw [catalogueCompactEquiv, crossBasisEquivSl2_apply, crossCoordinatesEquivSl2_apply]
  have ha : (So3LieAlgebra.basis ℂ).equivFun (Su2LieAlgebra.basis ℂ a) = Pi.single a 1 := by
    change (So3LieAlgebra.basis ℂ).equivFun (So3LieAlgebra.basis ℂ a) = _
    funext j
    simp [Pi.single_apply, eq_comm]
  rw [ha]
  ext j k
  fin_cases a <;> fin_cases j <;> fin_cases k <;>
    simp [Su2LieAlgebra.pauliMatrix] <;>
    ring_nf <;> norm_num [Complex.I_sq]

end OpenTanuki.Tests
