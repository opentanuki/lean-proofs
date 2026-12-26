import ConstacyclicConvolutionAlgebras.R010485.Main

/-! Over every commutative ring, negacyclic convolution of length `2` in the basis `1, x` has the
coordinates of complex multiplication in the basis `1, i`, so the circuit C000230 of complex
multiplication, which result R010374 counts, computes negacyclic convolution of length `2` as well.
-/

namespace ConstacyclicConvolutionAlgebras.R010486

open OpenTanuki Catalogue Module

/-- Let `R` be a commutative ring and `x, y ∈ R^2`. Then negacyclic convolution of length `2` at the
elements with coordinates `x` and `y` in the basis `1, x` and complex multiplication at the elements
with coordinates `x` and `y` in the basis `1, i` give values with the same coordinates. -/
theorem main (R : Type*) [CommRing R] (x y : Fin 2 → R) (k : Fin 2) :
    (ConstacyclicConvolutionAlgebras.basis 2 R (-1)).repr (constacyclicConvolution 2 R (-1)
      (∑ i, x i • ConstacyclicConvolutionAlgebras.basis 2 R (-1) i)
      (∑ i, y i • ConstacyclicConvolutionAlgebras.basis 2 R (-1) i)) k =
      (ComplexNumbers.basis R).repr (complexMultiplication R
        (∑ i, x i • ComplexNumbers.basis R i) (∑ i, y i • ComplexNumbers.basis R i)) k :=
  (ConstacyclicConvolutionAlgebras.R010485.coords R x y k).symm

end ConstacyclicConvolutionAlgebras.R010486
