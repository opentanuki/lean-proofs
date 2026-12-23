import Catalogue.TruncatedUnitaryConvolutionAlgebras

/-! Checks of the truncated unitary convolution definitions against the records O000116, M000316,
and M000669 for `n = 6`, where both conditions of the product matter (`e_2 e_2 = 0` because
`gcd(2, 2) ≠ 1`, `e_3 e_3 = 0` because `9 > 6`): the full table of structure constants,
computed outside Lean from the record's rule; the identity `e_1`; a product; and the squares
`z_m = ∑_{ab = m, gcd(a, b) = 1} x_a x_b`. -/

namespace Catalogue.Tests.TruncatedUnitaryConvolutionAlgebras

open Catalogue OpenTanuki MvPolynomial Module HopfQuiverLocal

/-! The structure constants of `D^*_6`, over the integers. -/

example : TruncatedUnitaryConvolutionAlgebras.tensor 6 ℤ = fun a b c => (![![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]], ![![0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]]] : Fin 6 → Fin 6 → Fin 6 → ℤ) a b c := by
  decide

/-! The identity is `e_1`, and the structure tensor in the basis is the tensor of the
definition. -/

example (R : Type*) [CommRing R] :
    (1 : TruncatedUnitaryConvolutionAlgebras 6 R) = TruncatedUnitaryConvolutionAlgebras.basis 6 R 0 := by
  refine StructAlg.ext fun k => ?_
  rw [TruncatedUnitaryConvolutionAlgebras.basis, StructAlg.basis_apply]
  fin_cases k <;> rfl

example (n : ℕ) (R : Type*) [CommRing R] :
    structureTensor (TruncatedUnitaryConvolutionAlgebras.basis n R) =
      TruncatedUnitaryConvolutionAlgebras.tensor n R :=
  StructAlg.structureTensor_basis

/-! A product: `(e_1 + e_2)(e_2 + 3 e_3) = e_2 + 3 e_3 + 3 e_6` in `D^*_6(ℤ)`, without the
term `e_4` of Dirichlet convolution. -/

example : ∀ k, ((show TruncatedUnitaryConvolutionAlgebras 6 ℤ from ![1, 1, 0, 0, 0, 0]) *
    (show TruncatedUnitaryConvolutionAlgebras 6 ℤ from ![0, 1, 3, 0, 0, 0])) k =
      (![0, 1, 3, 0, 0, 3] : Fin 6 → ℤ) k := by
  decide

/-! Squaring in `D^*_6`: `z_4 = 2 x_1 x_4` and `z_6 = 2 x_1 x_6 + 2 x_2 x_3`. -/

example (R : Type*) [CommRing R] :
    truncatedUnitaryConvolutionSquaring 6 R = ![X 0 ^ 2, 2 * X 0 * X 1, 2 * X 0 * X 2,
      2 * X 0 * X 3, 2 * X 0 * X 4, 2 * X 0 * X 5 + 2 * X 1 * X 2] := by
  funext o
  simp only [truncatedUnitaryConvolutionSquaring, TruncatedUnitaryConvolutionAlgebras.basis,
    diagonalPolynomial_structAlg, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases o <;> simp (config := { decide := true }) [TruncatedUnitaryConvolutionAlgebras.tensor] <;> ring

end Catalogue.Tests.TruncatedUnitaryConvolutionAlgebras
