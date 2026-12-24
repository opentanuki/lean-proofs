import Catalogue.LipschitzQuaternions
import Catalogue.Properties.Quaternions
import Catalogue.Properties.Support.Rings

/-! The properties of the Lipschitz quaternions `ℍ[ℤ]` that the record O000966 asserts.

* `ℍ[ℤ]` is unital and associative (`isUnital`, `isAssociative`), being the quaternions over `ℤ`,
  and not commutative, since `ij = k` and `ji = -k` (`not_isCommutative`).
* `ℍ[ℤ]` is not a division ring, since `2` is not a unit (`not_isDivisionRing`).
* `ℍ[ℤ]` is noetherian, being a finitely generated module over `ℤ` (`isNoetherianRing`), and
  infinite (`not_isFiniteRing`). -/

namespace Catalogue.LipschitzQuaternions

open Properties

/-- The Lipschitz quaternions `ℍ[ℤ]` are unital, with identity `1`. -/
theorem isUnital : Properties.IsUnital LipschitzQuaternions :=
  Quaternions.isUnital ℤ

/-- The Lipschitz quaternions `ℍ[ℤ]` are associative. -/
theorem isAssociative : IsAssociative LipschitzQuaternions :=
  Quaternions.isAssociative ℤ

/-- The Lipschitz quaternions `ℍ[ℤ]` are not commutative. -/
theorem not_isCommutative : ¬IsCommutative LipschitzQuaternions :=
  Quaternions.not_isCommutative (R := ℤ) two_ne_zero

/-- The Lipschitz quaternions `ℍ[ℤ]` do not form a division ring, since `2` is not a unit: the
coordinates of `2q` are even. -/
theorem not_isDivisionRing : ¬IsDivisionRing LipschitzQuaternions :=
  not_isDivisionRing_of_basis LipschitzQuaternions.basis

/-- The Lipschitz quaternions `ℍ[ℤ]` form a noetherian ring, being a finitely generated module over
`ℤ`, so that every left ideal is finitely generated. -/
theorem isNoetherianRing : IsNoetherianRing LipschitzQuaternions :=
  have : Module.Finite ℤ LipschitzQuaternions := Module.Finite.of_basis LipschitzQuaternions.basis
  isNoetherian_of_tower ℤ inferInstance

/-- The Lipschitz quaternions `ℍ[ℤ]` are infinite. -/
theorem not_isFiniteRing : ¬IsFiniteRing LipschitzQuaternions :=
  not_finite_of_basis_int LipschitzQuaternions.basis

end Catalogue.LipschitzQuaternions
