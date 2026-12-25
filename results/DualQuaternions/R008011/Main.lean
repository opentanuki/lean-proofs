import OpenTanuki.Algebra.NaiveBounds
import Catalogue.DualQuaternions

/-! Over every commutative ring `R` with the strong rank condition, multiplication in the dual
quaternions `ℍ_R[ε]/(ε²)` has tensor rank at most `64`: one product for each pair of basis elements
of the algebra, which has dimension `8`. -/

namespace DualQuaternions.R008011

open OpenTanuki Catalogue Module

/-- `DualQuaternions S` is a free `S`-module, with the declared basis. -/
local instance instFree (S : Type*) [CommRing S] : Module.Free S (DualQuaternions S) :=
  Module.Free.of_basis (Catalogue.DualQuaternions.basis S)

/-- `DualQuaternions S` is a finitely generated `S`-module, with the declared basis. -/
local instance instFinite (S : Type*) [CommRing S] : Module.Finite S (DualQuaternions S) :=
  Module.Finite.of_basis (Catalogue.DualQuaternions.basis S)

/-- Over every commutative ring `R` with the strong rank condition, multiplication in the dual
quaternions `ℍ_R[ε]/(ε²)` has tensor rank at most `64`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (dualQuaternionMultiplication R) ≤ 8 * 8 := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := DualQuaternions R)
  rw [finrank_eq_of_basis (Catalogue.DualQuaternions.basis R)] at h
  exact h

end DualQuaternions.R008011
