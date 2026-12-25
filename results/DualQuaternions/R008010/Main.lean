import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.DualQuaternions

/-! Over every field `F`, multiplication in the dual quaternions `ℍ_F[ε]/(ε²)` has tensor rank at
least `8`. The algebra is unital of dimension `8`, so every element is the product of the identity
with itself, and the values of multiplication span the whole algebra. -/

namespace DualQuaternions.R008010

open OpenTanuki Catalogue Module

/-- `DualQuaternions S` is a free `S`-module, with the declared basis. -/
local instance instFree (S : Type*) [CommRing S] : Module.Free S (DualQuaternions S) :=
  Module.Free.of_basis (Catalogue.DualQuaternions.basis S)

/-- `DualQuaternions S` is a finitely generated `S`-module, with the declared basis. -/
local instance instFinite (S : Type*) [CommRing S] : Module.Finite S (DualQuaternions S) :=
  Module.Finite.of_basis (Catalogue.DualQuaternions.basis S)

/-- Over every field `F`, multiplication in the dual quaternions `ℍ_F[ε]/(ε²)` has tensor rank at
least `8`. -/
theorem main (F : Type*) [Field F] :
    8 ≤ bilinearRank (dualQuaternionMultiplication F) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F) (Catalogue.DualQuaternions.isUnital F)
  rw [finrank_eq_of_basis (Catalogue.DualQuaternions.basis F)] at h
  exact h

end DualQuaternions.R008010
