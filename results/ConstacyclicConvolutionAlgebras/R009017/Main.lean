import OpenTanuki.Algebra.NaiveBounds
import Catalogue.ConstacyclicConvolutionAlgebras

/-! Over every commutative ring `R` with the strong rank condition, which every nonzero
commutative ring has, and for every unit `c` of `R`, constacyclic convolution in `R[x]/(x^n - c)` has tensor rank at most `n²`: expanding both factors in the
basis `1, x, …, x^(n - 1)` writes the product with one multiplication for each pair of basis elements. -/

namespace ConstacyclicConvolutionAlgebras.R009017

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, for every unit `c`
of `R` and every `n ≥ 1`, multiplication in `R[x]/(x^n - c)` has tensor rank at most `n²`. -/
theorem main (n : ℕ) [NeZero n] (R : Type*) [CommRing R] [StrongRankCondition R] (c : Rˣ) :
    haveI := Module.Free.of_basis (ConstacyclicConvolutionAlgebras.basis n R c)
    haveI := Module.Finite.of_basis (ConstacyclicConvolutionAlgebras.basis n R c)
    bilinearRank (constacyclicConvolution n R c) ≤ n ^ 2 := by
  have := Module.Free.of_basis (ConstacyclicConvolutionAlgebras.basis n R c)
  have := Module.Finite.of_basis (ConstacyclicConvolutionAlgebras.basis n R c)
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := ConstacyclicConvolutionAlgebras n R c)
  rw [finrank_eq_of_basis (ConstacyclicConvolutionAlgebras.basis n R c), ← pow_two] at h
  exact h

end ConstacyclicConvolutionAlgebras.R009017
