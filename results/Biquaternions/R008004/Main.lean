import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Biquaternions

/-! Over every commutative ring `R` with the strong rank condition, multiplication in the
biquaternions `ℍ_R ⊗ ℂ_R` has tensor rank at most `64`: one product for each pair of basis elements
of the algebra, which has dimension `8`. -/

namespace Biquaternions.R008004

open OpenTanuki Catalogue Module

/-- `Biquaternions S` is a free `S`-module, with the declared basis. -/
local instance instFree (S : Type*) [CommRing S] : Module.Free S (Biquaternions S) :=
  Module.Free.of_basis (Catalogue.Biquaternions.basis S)

/-- `Biquaternions S` is a finitely generated `S`-module, with the declared basis. -/
local instance instFinite (S : Type*) [CommRing S] : Module.Finite S (Biquaternions S) :=
  Module.Finite.of_basis (Catalogue.Biquaternions.basis S)

/-- Over every commutative ring `R` with the strong rank condition, multiplication in the
biquaternions `ℍ_R ⊗ ℂ_R` has tensor rank at most `64`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (biquaternionMultiplication R) ≤ 8 * 8 := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := Biquaternions R)
  rw [finrank_eq_of_basis (Catalogue.Biquaternions.basis R)] at h
  exact h

end Biquaternions.R008004
