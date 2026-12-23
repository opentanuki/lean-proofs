import OpenTanuki.Catalogue.SmallDegenerations

/-! Over the complex numbers, multiplication in the null-filiform Zinbiel algebra `Z³₁` has border
rank 2. A polynomial degeneration of length two gives the upper bound, and the first flattening has
rank two. -/

namespace NullFiliformZinbielAlgebras.R004845

open OpenTanuki

/-- Over the complex numbers, multiplication in the null-filiform Zinbiel algebra `Z³₁` has border
rank 2. -/
theorem main : borderRank (Tensor.nullFiliformZinbiel (R := ℂ) 3) = 2 :=
  Tensor.borderRank_nullFiliformZinbiel_three

end NullFiliformZinbielAlgebras.R004845
