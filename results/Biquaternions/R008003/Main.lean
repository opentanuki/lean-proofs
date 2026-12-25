import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Biquaternions

/-! Over every field `F`, multiplication in the biquaternions `ℍ_F ⊗ ℂ_F` has tensor rank at least
`8`. The algebra is unital of dimension `8`, so every element is the product of the identity with
itself, and the values of multiplication span the whole algebra. -/

namespace Biquaternions.R008003

open OpenTanuki Catalogue Module

/-- `Biquaternions S` is a free `S`-module, with the declared basis. -/
local instance instFree (S : Type*) [CommRing S] : Module.Free S (Biquaternions S) :=
  Module.Free.of_basis (Catalogue.Biquaternions.basis S)

/-- `Biquaternions S` is a finitely generated `S`-module, with the declared basis. -/
local instance instFinite (S : Type*) [CommRing S] : Module.Finite S (Biquaternions S) :=
  Module.Finite.of_basis (Catalogue.Biquaternions.basis S)

/-- Over every field `F`, multiplication in the biquaternions `ℍ_F ⊗ ℂ_F` has tensor rank at least
`8`. -/
theorem main (F : Type*) [Field F] :
    8 ≤ bilinearRank (biquaternionMultiplication F) := by
  have h := finrank_le_algebraRank F (Biquaternions F)
  rw [finrank_eq_of_basis (Catalogue.Biquaternions.basis F)] at h
  exact h

end Biquaternions.R008003
