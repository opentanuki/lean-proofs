import Catalogue.HurwitzQuaternions
import Catalogue.Properties.Support.Rings

/-! The properties of the Hurwitz quaternions that the record O000967 asserts. The ring is
`StructAlg ℤ HurwitzQuaternions.tensor` on the coordinates in the basis `1, i, j, h` with
`h := (1 + i + j + k)/2`, and its ring structure `HurwitzQuaternions.instRing` is the one of the
support module, with associativity checked on the structure constants.

* The Hurwitz quaternions are unital, with identity the basis element `1` (`isUnital`), and
  associative (`isAssociative`), as their structure constants satisfy the associativity
  equations.
* They are not commutative, since `ij = 2h - 1 - i - j` and `ji = 1 + i + j - 2h`
  (`not_isCommutative`).
* They do not form a division ring, since `2` is not a unit (`not_isDivisionRing`).
* They form a noetherian ring, being a finitely generated module over `ℤ` (`isNoetherianRing`),
  and they are infinite (`not_isFiniteRing`). -/

namespace Catalogue.HurwitzQuaternions

open OpenTanuki Properties

/-- The Hurwitz quaternions are unital, with identity the basis element `1`. -/
theorem isUnital : Properties.IsUnital HurwitzQuaternions :=
  StructAlg.isUnital_of_tensor 0 tensor_one_left tensor_one_right

/-- The Hurwitz quaternions are associative. -/
theorem isAssociative : IsAssociative HurwitzQuaternions :=
  StructAlg.isAssociative_iff_tensor.2 tensor_assoc

/-- The Hurwitz quaternions are not commutative: the structure constants of `ij` and `ji`
differ. -/
theorem not_isCommutative : ¬IsCommutative HurwitzQuaternions := by
  rw [StructAlg.isCommutative_iff_tensor]
  decide +kernel

/-- The Hurwitz quaternions do not form a division ring, since `2` is not a unit: the coordinates
of `2q` are even. -/
theorem not_isDivisionRing : ¬IsDivisionRing HurwitzQuaternions :=
  have : Nontrivial HurwitzQuaternions :=
    ⟨⟨0, StructAlg.basis 0, fun h => by simpa [StructAlg.basis_apply] using congrFun h 0⟩⟩
  not_isDivisionRing_of_basis HurwitzQuaternions.basis

/-- The Hurwitz quaternions form a noetherian ring, being a finitely generated module over `ℤ`, so
that every left ideal is finitely generated. -/
theorem isNoetherianRing : IsNoetherianRing HurwitzQuaternions :=
  have : Module.Finite ℤ HurwitzQuaternions := Module.Finite.of_basis HurwitzQuaternions.basis
  isNoetherian_of_tower ℤ (isNoetherian_of_isNoetherianRing_of_finite ℤ HurwitzQuaternions)

/-- The Hurwitz quaternions are infinite. -/
theorem not_isFiniteRing : ¬IsFiniteRing HurwitzQuaternions :=
  not_finite_of_basis_int HurwitzQuaternions.basis

end Catalogue.HurwitzQuaternions
