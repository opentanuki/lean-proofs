import Catalogue.RankHelpers.ResidueFieldTransfer
import Catalogue.ConstacyclicConvolutionAlgebras

/-! Over every nonzero commutative ring `R` and for every unit `c` of `R`, constacyclic
convolution, the multiplication of `R[x]/(x^n - c)`, has tensor rank at least `n`. The algebra is
unital with the basis `1, x, …, x^(n - 1)`; over a field the products with the identity give every
element, and over a nonzero commutative ring the same bound follows by reducing the coefficients
to the residue field of a maximal ideal. -/

namespace ConstacyclicConvolutionAlgebras.R009016

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every nonzero commutative ring `R`, for every unit `c` of `R` and every `n ≥ 1`,
multiplication in `R[x]/(x^n - c)` has tensor rank at least `n`. -/
theorem main (n : ℕ) [NeZero n] (R : Type*) [CommRing R] [Nontrivial R] (c : Rˣ) :
    haveI := Module.Free.of_basis (ConstacyclicConvolutionAlgebras.basis n R c)
    haveI := Module.Finite.of_basis (ConstacyclicConvolutionAlgebras.basis n R c)
    n ≤ bilinearRank (constacyclicConvolution n R c) := by
  have := Module.Free.of_basis (ConstacyclicConvolutionAlgebras.basis n R c)
  have := Module.Finite.of_basis (ConstacyclicConvolutionAlgebras.basis n R c)
  exact le_algebraRank_of_left_unit (ConstacyclicConvolutionAlgebras.basis n R c) 1 one_mul

end ConstacyclicConvolutionAlgebras.R009016
