import Catalogue.SteinerQuasigroupAlgebras
import Catalogue.Properties.SteinerQuasigroups

/-! The properties of the Steiner quasigroup algebras `R[Q(S)]` that the record O000623 asserts: they
are commutative, because the Steiner quasigroup `Q(S)` is, and over a nonzero ring they are not
associative when `S` has at least two points, because `Q(S)` is not. -/

namespace Catalogue

open OpenTanuki Structures Properties

namespace SteinerQuasigroupAlgebras

variable {v : ℕ} (t : SteinerTable v) (R : Type*) [CommRing R]

/-- The Steiner quasigroup algebra `R[Q(S)]` is commutative over every commutative ring `R`. -/
theorem isCommutative : Properties.IsCommutative (SteinerQuasigroupAlgebras t R) :=
  Structures.MagmaAlgebra.isCommutative R (SteinerQuasigroups.isCommutative t)

/-- The Steiner quasigroup algebra `R[Q(S)]` of a Steiner triple system on `v ≥ 2` points is not
associative over a nonzero commutative ring `R`. -/
theorem not_isAssociative [Nontrivial R] (hv : 2 ≤ v) :
    ¬Properties.IsAssociative (SteinerQuasigroupAlgebras t R) :=
  Properties.MagmaAlgebra.not_isAssociative R (SteinerQuasigroups.not_isAssociative t hv)

end SteinerQuasigroupAlgebras

end Catalogue
