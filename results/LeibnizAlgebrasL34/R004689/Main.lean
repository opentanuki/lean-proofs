import OpenTanuki.Catalogue.SmallDegenerations

/-! Over the complex numbers, multiplication in the Leibniz algebra `L³₄(0)` has border rank 2. A
polynomial degeneration of length two gives the upper bound, and the first flattening has rank two.
-/

namespace LeibnizAlgebrasL34.R004689

open OpenTanuki

/-- Over the complex numbers, multiplication in the Leibniz algebra `L³₄(0)` has border rank 2. -/
theorem main : borderRank (Tensor.leibnizL34 (R := ℂ) 0) = 2 :=
  Tensor.borderRank_leibnizL34_zero

end LeibnizAlgebrasL34.R004689
