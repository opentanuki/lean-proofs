import OpenTanuki.Catalogue.Zygotic
import Mathlib.Basic.Real.Basic

/-! Over the real numbers, multiplication in the Mendelian zygotic algebra with 2 alleles has tensor
rank 3. It has a decomposition with one term for each of its 3 genotypes, and its third flattening
has an identity submatrix of size 3. -/

namespace MendelianZygoticAlgebras.R004748

open OpenTanuki

/-- Over the real numbers, multiplication in the Mendelian zygotic algebra with 2 alleles has tensor
rank 3. -/
theorem main :
    tensorRank (Tensor.zygotic (R := ℝ) 2) = 3 := by
  exact (Tensor.rank_zygotic 2 (by decide +kernel) (![(0, 0), (0, 2), (2, 2)] : Fin 3 → Fin 3 × Fin 3) (by decide +kernel) ℝ two_ne_zero).1

end MendelianZygoticAlgebras.R004748
