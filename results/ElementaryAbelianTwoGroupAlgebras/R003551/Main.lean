import OpenTanuki.Catalogue.Dyadic

/-! Over the field with two elements, dyadic convolution of length 16 has border rank 16. A
Kronecker power of a degeneration of length two gives the upper bound, and the first flattening
gives the lower bound. -/

namespace ElementaryAbelianTwoGroupAlgebras.R003551

open OpenTanuki

/-- Over the field with two elements, dyadic convolution of length 16 has border rank 16. -/
theorem main : borderRank (Tensor.dyadicConvolution (R := ZMod 2) 4) = 16 :=
  borderRank_dyadicConvolution_four

end ElementaryAbelianTwoGroupAlgebras.R003551
