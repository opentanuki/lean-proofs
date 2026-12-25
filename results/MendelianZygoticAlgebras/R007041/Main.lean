import OpenTanuki.Algebra.NaiveBounds
import Catalogue.MendelianZygoticAlgebras

/-! Over every field in which `2` is invertible, multiplication in the Mendelian zygotic algebra of
one locus with `n` alleles has tensor rank at most the square of the dimension `n * (n + 1) / 2` of
the algebra: expanding both factors in the basis writes the map with one product for each pair of
basis elements. -/

namespace MendelianZygoticAlgebras.R007041

open OpenTanuki Catalogue Module

/-- Over every field in which `2` is invertible, multiplication in the Mendelian zygotic algebra of
one locus with `n` alleles has tensor rank at most `(n * (n + 1) / 2) ^ 2`: one product for each
pair of basis elements. -/
theorem main (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    bilinearRank (mendelianZygoticMultiplication n F) ≤ (n * (n + 1) / 2) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (mendelianZygoticMultiplication n F)
  rw [finrank_eq_of_basis (MendelianZygoticAlgebras.basis n F)] at h
  exact le_of_le_of_eq h (sq _).symm

end MendelianZygoticAlgebras.R007041
