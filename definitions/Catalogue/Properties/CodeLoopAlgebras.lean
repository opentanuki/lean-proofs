import Catalogue.CodeLoopAlgebras
import Catalogue.Properties.CodeLoops

/-! The properties of the code loop algebras `R[L(C)]`: the record O000605 asserts that they are
unital, and associativity and commutativity hold in `R[L(C)]` when they hold in `L(C)` and fail over
a nonzero ring when they fail in `L(C)`, as the conditions on the code decide. -/

namespace Catalogue

open OpenTanuki Structures Properties

namespace CodeLoopAlgebras

variable {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (h : IsDoublyEven C) (f : CodeFactorSet C)
  (R : Type*) [CommRing R]

/-- The code loop algebra `R[L(C)]` is unital over every commutative ring `R`, with identity
`[(0, 0)]`. -/
theorem isUnital : Properties.IsUnital (CodeLoopAlgebras h f R) :=
  Structures.MagmaAlgebra.isUnital R (isUnital_of_loop (CodeLoops h f))

/-- The code loop algebra `R[L(C)]` is associative over every commutative ring `R` when every three
codewords of `C` meet in an even number of coordinates. -/
theorem isAssociative (hC : ∀ x y z : C,
    2 ∣ ((binarySupport x.val) ∩ (binarySupport y.val) ∩ (binarySupport z.val)).card) :
    Properties.IsAssociative (CodeLoopAlgebras h f R) :=
  Structures.MagmaAlgebra.isAssociative R ((CodeLoops.isAssociative_iff h f).2 hC)

/-- The code loop algebra `R[L(C)]` is not associative over a nonzero commutative ring `R` when some
three codewords of `C` meet in an odd number of coordinates. -/
theorem not_isAssociative [Nontrivial R] (hC : ∃ x y z : C,
    ¬2 ∣ ((binarySupport x.val) ∩ (binarySupport y.val) ∩ (binarySupport z.val)).card) :
    ¬Properties.IsAssociative (CodeLoopAlgebras h f R) :=
  Properties.MagmaAlgebra.not_isAssociative R (CodeLoops.not_isAssociative h f hC)

/-- The code loop algebra `R[L(C)]` is commutative over every commutative ring `R` when
`|x ∩ y| / 2` is even for all codewords `x, y` of `C`. -/
theorem isCommutative (hC : ∀ x y : C,
    2 ∣ ((binarySupport x.val) ∩ (binarySupport y.val)).card / 2) :
    Properties.IsCommutative (CodeLoopAlgebras h f R) :=
  Structures.MagmaAlgebra.isCommutative R ((CodeLoops.isCommutative_iff h f).2 hC)

/-- The code loop algebra `R[L(C)]` is not commutative over a nonzero commutative ring `R` when some
two codewords of `C` meet in a number of coordinates congruent to two modulo four. -/
theorem not_isCommutative [Nontrivial R] (hC : ∃ x y : C,
    ((binarySupport x.val) ∩ (binarySupport y.val)).card % 4 = 2) :
    ¬Properties.IsCommutative (CodeLoopAlgebras h f R) :=
  Properties.MagmaAlgebra.not_isCommutative R (CodeLoops.not_isCommutative h f hC)

end CodeLoopAlgebras

end Catalogue
