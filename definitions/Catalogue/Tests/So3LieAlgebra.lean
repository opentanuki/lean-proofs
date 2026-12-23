import Catalogue.So3LieAlgebra

/-! Checks of the definitions of `so(3)` against the records O000321 and M001112: the brackets
of the basis `L_1, L_2, L_3` against the multiplication table of the object's page, and the
bracket as the cross product at a sample point. -/

namespace Catalogue.Tests.So3LieAlgebra

open Catalogue OpenTanuki Module

example (R : Type*) [CommRing R] :
    ⁅So3LieAlgebra.basis R 0, So3LieAlgebra.basis R 0⁆ = 0 := by
  refine StructAlg.ext fun k => ?_
  rw [← so3LieBracket_apply, so3LieBracket, LinearMap.mul_apply', So3LieAlgebra.basis,
    StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp [So3LieAlgebra.tensor]

example (R : Type*) [CommRing R] :
    ⁅So3LieAlgebra.basis R 0, So3LieAlgebra.basis R 1⁆ = So3LieAlgebra.basis R 2 := by
  refine StructAlg.ext fun k => ?_
  rw [← so3LieBracket_apply, so3LieBracket, LinearMap.mul_apply', So3LieAlgebra.basis,
    StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp [So3LieAlgebra.tensor, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    ⁅So3LieAlgebra.basis R 0, So3LieAlgebra.basis R 2⁆ = -So3LieAlgebra.basis R 1 := by
  refine StructAlg.ext fun k => ?_
  rw [← so3LieBracket_apply, so3LieBracket, LinearMap.mul_apply', So3LieAlgebra.basis,
    StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp [So3LieAlgebra.tensor, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    ⁅So3LieAlgebra.basis R 1, So3LieAlgebra.basis R 0⁆ = -So3LieAlgebra.basis R 2 := by
  refine StructAlg.ext fun k => ?_
  rw [← so3LieBracket_apply, so3LieBracket, LinearMap.mul_apply', So3LieAlgebra.basis,
    StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp [So3LieAlgebra.tensor, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    ⁅So3LieAlgebra.basis R 1, So3LieAlgebra.basis R 1⁆ = 0 := by
  refine StructAlg.ext fun k => ?_
  rw [← so3LieBracket_apply, so3LieBracket, LinearMap.mul_apply', So3LieAlgebra.basis,
    StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp [So3LieAlgebra.tensor]

example (R : Type*) [CommRing R] :
    ⁅So3LieAlgebra.basis R 1, So3LieAlgebra.basis R 2⁆ = So3LieAlgebra.basis R 0 := by
  refine StructAlg.ext fun k => ?_
  rw [← so3LieBracket_apply, so3LieBracket, LinearMap.mul_apply', So3LieAlgebra.basis,
    StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp [So3LieAlgebra.tensor, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    ⁅So3LieAlgebra.basis R 2, So3LieAlgebra.basis R 0⁆ = So3LieAlgebra.basis R 1 := by
  refine StructAlg.ext fun k => ?_
  rw [← so3LieBracket_apply, so3LieBracket, LinearMap.mul_apply', So3LieAlgebra.basis,
    StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp [So3LieAlgebra.tensor, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    ⁅So3LieAlgebra.basis R 2, So3LieAlgebra.basis R 1⁆ = -So3LieAlgebra.basis R 0 := by
  refine StructAlg.ext fun k => ?_
  rw [← so3LieBracket_apply, so3LieBracket, LinearMap.mul_apply', So3LieAlgebra.basis,
    StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp [So3LieAlgebra.tensor, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    ⁅So3LieAlgebra.basis R 2, So3LieAlgebra.basis R 2⁆ = 0 := by
  refine StructAlg.ext fun k => ?_
  rw [← so3LieBracket_apply, so3LieBracket, LinearMap.mul_apply', So3LieAlgebra.basis,
    StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp [So3LieAlgebra.tensor]

/-- The bracket of `(1, 2, 3)` and `(4, 5, 6)` is their cross product `(-3, 6, -3)`. -/
example : StructAlg.equivFun (so3LieBracket ℤ (StructAlg.equivFun.symm ![1, 2, 3])
    (StructAlg.equivFun.symm ![4, 5, 6])) = ![-3, 6, -3] := by
  decide

end Catalogue.Tests.So3LieAlgebra
