import Catalogue.FreeLoopAlgebras
import Catalogue.Properties.FreeLoops

/-! The properties of the free loop algebras `R[L_k]` that the record O000617 asserts: they are
unital, and over a nonzero ring they are neither associative nor commutative for `k ≥ 1`, because
the free loop is neither and distinct elements of the loop give independent basis elements. -/

namespace Catalogue

open OpenTanuki Structures Properties

namespace FreeLoopAlgebras

variable (k : ℕ) (R : Type*) [CommRing R]

/-- The free loop algebra `R[L_k]` is unital over every commutative ring `R`, with identity `[1]`. -/
theorem isUnital : Properties.IsUnital (FreeLoopAlgebras k R) :=
  Structures.MagmaAlgebra.isUnital R (isUnital_of_loop (FreeLoops k))

variable {k} in
/-- For `k ≥ 1`, the free loop algebra `R[L_k]` is not associative over a nonzero commutative
ring `R`. -/
theorem not_isAssociative [Nontrivial R] (hk : 0 < k) :
    ¬Properties.IsAssociative (FreeLoopAlgebras k R) :=
  Properties.MagmaAlgebra.not_isAssociative R (FreeLoops.not_isAssociative hk)

variable {k} in
/-- For `k ≥ 1`, the free loop algebra `R[L_k]` is not commutative over a nonzero commutative
ring `R`. -/
theorem not_isCommutative [Nontrivial R] (hk : 0 < k) :
    ¬Properties.IsCommutative (FreeLoopAlgebras k R) :=
  Properties.MagmaAlgebra.not_isCommutative R (FreeLoops.not_isCommutative hk)

end FreeLoopAlgebras

end Catalogue
