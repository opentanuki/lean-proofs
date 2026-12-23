import OpenTanuki.Catalogue.Zygotic
import Mathlib.Basic.Real.Basic

/-! Over the real numbers, multiplication in the Mendelian zygotic algebra with 3 alleles has border
rank 6. It has a decomposition with one term for each of its 6 genotypes, and its third flattening
has an identity submatrix of size 6. -/

namespace MendelianZygoticAlgebras.R004752

open OpenTanuki

/-- Over the real numbers, multiplication in the Mendelian zygotic algebra with 3 alleles has border
rank 6. -/
theorem main :
    borderRank (Tensor.zygotic (R := ℝ) 3) = 6 := by
  exact (Tensor.rank_zygotic 3 (by decide +kernel) (![(0, 0), (0, 3), (0, 5), (3, 3), (3, 5), (5, 5)] : Fin 6 → Fin 6 × Fin 6) (by decide +kernel) ℝ two_ne_zero).2

end MendelianZygoticAlgebras.R004752
