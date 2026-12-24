import Catalogue.ArtinGroups
import Catalogue.Properties.Families.InfiniteFinitelyGeneratedGroups

/-! The properties of the Artin groups that the record O000879 asserts.

* The Artin group of a Coxeter matrix on a nonempty set `S` is infinite (`infinite`), since the
  homomorphism to the integers that sends every generator to `1` is onto. -/

namespace Catalogue.ArtinGroups

open Catalogue.Properties.InfiniteGroups

/-- Let `M` be a Coxeter matrix on a nonempty set `S`. Then the Artin group `A_M` is infinite,
since the homomorphism to the integers that sends every generator `σ_s` to `1` is well defined,
both sides of each braid relation having `M_{st}` factors, and onto. -/
theorem infinite {S : Type*} (M : CoxeterMatrix S) [Nonempty S] : Infinite (ArtinGroups M) :=
  artinGroups_infinite M

end Catalogue.ArtinGroups
