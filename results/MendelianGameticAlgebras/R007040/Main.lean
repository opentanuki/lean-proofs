import OpenTanuki.Algebra.NaiveBounds
import Catalogue.MendelianGameticAlgebras

/-! Over every field in which `2` is invertible, multiplication in the Mendelian gametic algebra of
one locus with `n` alleles has tensor rank at most the square of the dimension `n` of the algebra:
expanding both factors in the basis writes the map with one product for each pair of basis elements. -/

namespace MendelianGameticAlgebras.R007040

open OpenTanuki Catalogue Module

/-- Over every field in which `2` is invertible, multiplication in the Mendelian gametic algebra of
one locus with `n` alleles has tensor rank at most `n ^ 2`: one product for each pair of basis
elements. -/
theorem main (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    bilinearRank (mendelianGameticMultiplication n F) ≤ n ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (mendelianGameticMultiplication n F)
  rw [finrank_eq_of_basis (MendelianGameticAlgebras.basis n F)] at h
  exact le_of_le_of_eq h (sq _).symm

end MendelianGameticAlgebras.R007040
