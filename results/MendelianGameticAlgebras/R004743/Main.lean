import OpenTanuki.Catalogue.Gametic

/-! Over the real numbers, multiplication in the Mendelian gametic algebra with 3 alleles has border
rank 3. A polynomial degeneration of length 3 gives the upper bound, and a diagonal minor of the
first flattening gives the lower bound. -/

namespace MendelianGameticAlgebras.R004743

open OpenTanuki

/-- Over the real numbers, multiplication in the Mendelian gametic algebra with 3 alleles has border
rank 3. -/
theorem main : borderRank (Tensor.gametic (R := ℝ) 3) = 3 :=
  Tensor.borderRank_gametic_three

end MendelianGameticAlgebras.R004743
