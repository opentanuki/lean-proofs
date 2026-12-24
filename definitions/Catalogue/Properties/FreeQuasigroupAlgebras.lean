import Catalogue.FreeQuasigroupAlgebras
import Catalogue.Properties.FreeQuasigroups

/-! The properties of the free quasigroup algebras `R[Q_k]` that the record O000619 asserts: over a
nonzero ring they are neither associative nor commutative for `k ≥ 1`, because the free quasigroup
is neither and distinct elements of the quasigroup give independent basis elements. -/

namespace Catalogue

open OpenTanuki Structures Properties

namespace FreeQuasigroupAlgebras

variable {k : ℕ} (R : Type*) [CommRing R]

/-- For `k ≥ 1`, the free quasigroup algebra `R[Q_k]` is not associative over a nonzero
commutative ring `R`. -/
theorem not_isAssociative [Nontrivial R] (hk : 0 < k) :
    ¬Properties.IsAssociative (FreeQuasigroupAlgebras k R) :=
  Properties.MagmaAlgebra.not_isAssociative R (FreeQuasigroups.not_isAssociative hk)

/-- For `k ≥ 1`, the free quasigroup algebra `R[Q_k]` is not commutative over a nonzero
commutative ring `R`. -/
theorem not_isCommutative [Nontrivial R] (hk : 0 < k) :
    ¬Properties.IsCommutative (FreeQuasigroupAlgebras k R) :=
  Properties.MagmaAlgebra.not_isCommutative R (FreeQuasigroups.not_isCommutative hk)

end FreeQuasigroupAlgebras

end Catalogue
