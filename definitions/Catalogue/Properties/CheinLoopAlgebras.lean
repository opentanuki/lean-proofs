import Catalogue.CheinLoopAlgebras
import Catalogue.Properties.CheinLoops

/-! The properties of the Chein loop algebras `R[M(G, 2)]` that the record O000603 asserts, and
their commutativity.

* `R[M(G, 2)]` is unital, with the basis element of the identity `(1, 0)` as its identity
  (`isUnital`).
* Associativity and commutativity are identities in which every variable occurs once, so they hold
  in `R[M(G, 2)]` when they hold in `M(G, 2)`, and over a nonzero ring the basis elements are
  independent, so a failure in `M(G, 2)` is a failure in `R[M(G, 2)]`. Hence `R[M(G, 2)]` is
  associative when `G` is abelian (`isAssociative`) and not associative over a nonzero ring when
  `G` is not abelian (`not_isAssociative`); it is commutative when every element of `G` has order
  at most two (`isCommutative`) and not commutative over a nonzero ring when some element of `G` has
  order greater than two (`not_isCommutative`). -/

namespace Catalogue

open OpenTanuki Structures Properties

namespace CheinLoopAlgebras

variable (G : Type*) [Group G] (R : Type*) [CommRing R]

/-- The Chein loop algebra `R[M(G, 2)]` is unital over every commutative ring `R`. -/
theorem isUnital : Properties.IsUnital (CheinLoopAlgebras G R) :=
  Structures.MagmaAlgebra.isUnital R (isUnital_of_loop (CheinLoops G))

variable {G} in
/-- The Chein loop algebra `R[M(G, 2)]` of an abelian group `G` is associative over every
commutative ring `R`. -/
theorem isAssociative (hG : Properties.IsCommutative G) :
    Properties.IsAssociative (CheinLoopAlgebras G R) :=
  Structures.MagmaAlgebra.isAssociative R (CheinLoops.isAssociative_of_isCommutative hG)

variable {G} in
/-- The Chein loop algebra `R[M(G, 2)]` of a group `G` that is not abelian is not associative over
a nonzero commutative ring `R`. -/
theorem not_isAssociative [Nontrivial R] (hG : ¬Properties.IsCommutative G) :
    ¬Properties.IsAssociative (CheinLoopAlgebras G R) :=
  Properties.MagmaAlgebra.not_isAssociative R (CheinLoops.not_isAssociative hG)

variable {G} in
/-- The Chein loop algebra `R[M(G, 2)]` is commutative over every commutative ring `R` when
`g² = 1` for every `g ∈ G`. -/
theorem isCommutative (hG : ∀ g : G, g * g = 1) :
    Properties.IsCommutative (CheinLoopAlgebras G R) :=
  Structures.MagmaAlgebra.isCommutative R (CheinLoops.isCommutative_of_mul_self_eq_one hG)

variable {G} in
/-- The Chein loop algebra `R[M(G, 2)]` is not commutative over a nonzero commutative ring `R` when
some `g ∈ G` has `g² ≠ 1`. -/
theorem not_isCommutative [Nontrivial R] (hG : ∃ g : G, g * g ≠ 1) :
    ¬Properties.IsCommutative (CheinLoopAlgebras G R) :=
  Properties.MagmaAlgebra.not_isCommutative R (CheinLoops.not_isCommutative hG)

end CheinLoopAlgebras

end Catalogue
