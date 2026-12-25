import OpenTanuki.Algebra.NaiveBounds
import Catalogue.HyperDualNumbers

/-! Over every commutative ring with the strong rank condition, which every nonzero
commutative ring has, hyper-dual multiplication has tensor rank at most `9`. In the basis
`1, ε₁, ε₂, ε₁ε₂` the products `ε₁ ε₁`, `ε₂ ε₂`, and all products of `ε₁ε₂` with `ε₁`, `ε₂`, or
itself vanish, which leaves `9` of the `16` pairs of basis elements with a nonzero product, and
one multiplication for each of them suffices. -/

namespace HyperDualNumbers.R009041

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, hyper-dual
multiplication has tensor rank at most `9`, the number of pairs of basis elements whose product is
not zero. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (hyperDualMultiplication R) ≤ 9 := by
  let S : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun q =>
    q.1 = 0 ∨ q.2 = 0 ∨ (q.1 = 1 ∧ q.2 = 2) ∨ (q.1 = 2 ∧ q.2 = 1)
  have hS : S.card = 9 := by decide
  rw [← hS]
  refine algebraRank_le_card_support (HyperDualNumbers.basis R) S fun i j hij => ?_
  refine StructAlg.ext fun k => ?_
  show (StructAlg.basis i * StructAlg.basis j : HyperDualNumbers R) k = 0
  rw [StructAlg.basis_mul_basis_apply]
  fin_cases i <;> fin_cases j <;> simp [S] at hij <;> fin_cases k <;>
    simp [HyperDualNumbers.tensor, Hypercomplex.tensorOfBilin, HyperDualNumbers.product]

end HyperDualNumbers.R009041
