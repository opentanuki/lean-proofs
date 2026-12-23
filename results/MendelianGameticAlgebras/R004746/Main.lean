import OpenTanuki.Catalogue.Gametic

/-! Over the real numbers, multiplication in the Mendelian gametic algebra with 4 alleles has border
rank 4. A polynomial degeneration of length 4 gives the upper bound, and a diagonal minor of the
first flattening gives the lower bound. -/

namespace MendelianGameticAlgebras.R004746

open OpenTanuki

/-- Over the real numbers, multiplication in the Mendelian gametic algebra with 4 alleles has border
rank 4. -/
theorem main : borderRank (Tensor.gametic (R := ℝ) 4) = 4 :=
  Tensor.borderRank_gametic_four

end MendelianGameticAlgebras.R004746
