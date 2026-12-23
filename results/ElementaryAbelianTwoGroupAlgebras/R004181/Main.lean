import OpenTanuki.Catalogue.Dyadic

/-! Over the field with two elements, dyadic convolution of length 4 has border rank 4. A
Kronecker power of a degeneration of length two gives the upper bound, and the first flattening
gives the lower bound. -/

namespace ElementaryAbelianTwoGroupAlgebras.R004181

open OpenTanuki

/-- Over the field with two elements, dyadic convolution of length 4 has border rank 4. -/
theorem main : borderRank (Tensor.dyadicConvolution (R := ZMod 2) 2) = 4 :=
  borderRank_dyadicConvolution_two

end ElementaryAbelianTwoGroupAlgebras.R004181
