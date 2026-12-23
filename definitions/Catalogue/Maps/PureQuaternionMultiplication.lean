import Catalogue.Quaternions

/-! The product of pure quaternions: M000011 (Product of pure quaternions).

A pure quaternion `u₁i + u₂j + u₃k` over a commutative ring `R` is given by its coordinates
`u : Fin 3 → R` (`Catalogue.Quaternions.ofPure`), and the product of two of them is a quaternion,
`uv = -u ⬝ v + u × v`. -/

namespace Catalogue

open OpenTanuki Module

/-- The product `(u, v) ↦ uv` of two pure quaternions given by their coordinates in `i, j, k`, a
quaternion. -/
noncomputable def pureQuaternionMultiplication (R : Type*) [CommRing R] :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] Quaternions R :=
  (LinearMap.mul R (Quaternions R)).compl₁₂ (Quaternions.ofPure R) (Quaternions.ofPure R)

end Catalogue
