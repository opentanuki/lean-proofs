import OpenTanuki.Catalogue.Zygotic
import Mathlib.Basic.Real.Basic

/-! Over the real numbers, multiplication in the Mendelian zygotic algebra with 4 alleles has border
rank 10. It has a decomposition with one term for each of its 10 genotypes, and its third flattening
has an identity submatrix of size 10. -/

namespace MendelianZygoticAlgebras.R004755

open OpenTanuki

/-- Over the real numbers, multiplication in the Mendelian zygotic algebra with 4 alleles has border
rank 10. -/
theorem main :
    borderRank (Tensor.zygotic (R := ℝ) 4) = 10 := by
  exact (Tensor.rank_zygotic 4 (by decide +kernel) (![(0, 0), (0, 4), (0, 7), (0, 9), (4, 4), (4, 7), (4, 9), (7, 7), (7, 9), (9, 9)] : Fin 10 → Fin 10 × Fin 10) (by decide +kernel) ℝ two_ne_zero).2

end MendelianZygoticAlgebras.R004755
