import MatrixAlgebras.R017773.LastCase
import MatrixAlgebras.R017773.ActiveFinish
import Catalogue.MatrixAlgebras
import Catalogue.RankHelpers.ExplicitMaps

/-!
Over every field of characteristic zero, the tensor rank of `3 × 3` matrix multiplication is at
least 22. With Laderman's decomposition into 23 terms, the rank over such a field is therefore 22
or 23.

The proof first excludes a decomposition of the tensor `⟨3, 3, 3⟩` over the complex numbers into
21 terms, where each term is a product of three arbitrary vectors and the equation holds in every
coefficient. It then transfers the bound to every field of characteristic zero, since the finitely
many coefficients of a decomposition over such a field specialize to a decomposition over the
complex numbers. The exclusion follows Ivanov's two-conductor method. A generic projection of one
factor of a putative decomposition into 21 terms determines the first conductor, the space of
physical tests, and the second conductor, and only three patterns of their dimensions remain
possible. The supporting modules of this result rule out each pattern in turn.
-/
namespace MatrixAlgebras.R017773
open OpenTanuki

namespace TwentyTwo

/-- No list of 21 terms, each a product of three arbitrary complex vectors, sums to the tensor of
`3 × 3` matrix multiplication. -/
theorem impossible (d : Decomposition (Tensor.matMul (R := ℂ) 3 3 3) 21) : False := by
  obtain ⟨a,v,P,custom,factor,_⟩ := Moving.last_case d
  obtain ⟨Q⟩ := factor
  exact P.F.no_kernel Q custom P.ne P.nk P.kill

/-- Over the complex numbers, the tensor rank of `3 × 3` matrix multiplication is at least 22. -/
theorem complex : 22 ≤ tensorRank (Tensor.matMul (R := ℂ) 3 3 3) :=
  complex_lower_bound_iff.mpr impossible

/-- Over every field `K` of characteristic zero, the tensor rank of `3 × 3` matrix multiplication is
at least 22, because the complex rank bounds the rank over `K` from below. -/
theorem lower_bound (K : Type*) [Field K] [CharZero K] :
    22 ≤ tensorRank (Tensor.matMul (R := K) 3 3 3) :=
  complex.trans (complex_le_charZero K)

/-- Over every field `K` of characteristic zero, the tensor rank of `3 × 3` matrix multiplication is
22 or 23, where the upper bound comes from Laderman's decomposition into 23 terms. -/
theorem bounds (K : Type*) [Field K] [CharZero K] :
    22 ≤ tensorRank (Tensor.matMul (R := K) 3 3 3) ∧
    tensorRank (Tensor.matMul (R := K) 3 3 3) ≤ 23 :=
  ⟨lower_bound K, MatrixAlgebras.R003471.main K⟩

end TwentyTwo

/-- Over every field `R` of characteristic zero, the tensor rank of `3 × 3` matrix multiplication is
at least 22. The catalogue's matrix multiplication is the bilinear map of the tensor `⟨3, 3, 3⟩`, whose
bilinear rank is the tensor rank of that tensor. -/
theorem main (R : Type) [Field R] [CharZero R] :
    22 ≤ OpenTanuki.bilinearRank (Catalogue.matrixMultiplication R 3 3 3) := by
  rw [Catalogue.matrixMultiplication, OpenTanuki.Phase1.bilinearRank_tensorBilin]
  exact TwentyTwo.lower_bound R

end MatrixAlgebras.R017773
