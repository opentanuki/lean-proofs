import OpenTanuki.Catalogue.Gametic

/-! Over the real numbers, multiplication in the Mendelian gametic algebra with 2 alleles has border
rank 2. A polynomial degeneration of length 2 gives the upper bound, and a diagonal minor of the
first flattening gives the lower bound. -/

namespace MendelianGameticAlgebras.R004740

open OpenTanuki

/-- Over the real numbers, multiplication in the Mendelian gametic algebra with 2 alleles has border
rank 2. -/
theorem main : borderRank (Tensor.gametic (R := ℝ) 2) = 2 :=
  Tensor.borderRank_gametic_two

end MendelianGameticAlgebras.R004740
