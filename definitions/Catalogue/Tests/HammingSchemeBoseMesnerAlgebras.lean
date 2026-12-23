import Catalogue.HammingSchemeBoseMesnerAlgebras

/-! Checks of the Hamming Bose-Mesner definitions against the records O000283, M000533, M000866,
M000908, and M000909. The intersection numbers were computed outside Lean from the record's text
by counting, for randomly chosen words `x` and `y` at distance `k`, the words at distance `i` from
`x` and `j` from `y`; the Krawtchouk values were computed from the record's formula, and their
matrix `P` satisfies `P^2 = q^n I` as the record states. -/

namespace Catalogue.Tests.HammingSchemeBoseMesnerAlgebras

open Catalogue OpenTanuki MvPolynomial Module HammingSchemeBoseMesnerAlgebras

theorem two_le_three : 2 ≤ 3 := by norm_num

theorem two_le_two : 2 ≤ 2 := le_rfl

/-! The intersection numbers `p^k_{ij}` of `H(2, 3)`, listed by `i`, then `j`, then `k`, and of
`H(3, 2)`. -/

example : ((List.range 3).flatMap fun i => (List.range 3).flatMap fun j =>
    (List.range 3).map fun k => intersectionNumber 2 3 i j k) =
      [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 4, 1, 2, 0, 2, 2, 0, 0, 1, 0, 2, 2, 4, 2, 1] := by
  decide

example : ((List.range 4).flatMap fun i => (List.range 4).flatMap fun j =>
    (List.range 4).map fun k => intersectionNumber 3 2 i j k) =
      [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 0, 2, 0, 0, 2, 0, 3, 0, 0,
        1, 0, 0, 0, 1, 0, 0, 2, 0, 3, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0,
        1, 0, 0, 0] := by
  decide

/-! Products of basis elements of `𝒜(H(2, 3))`: `A_1 A_1 = 4 A_0 + A_1 + 2 A_2` and
`A_1 A_2 = 2 A_1 + 2 A_2`. -/

example (F : Type*) [Field F] :
    HammingSchemeBoseMesnerAlgebras.basis 2 3 two_le_three F 1 *
        HammingSchemeBoseMesnerAlgebras.basis 2 3 two_le_three F 1 =
      (4 : F) • HammingSchemeBoseMesnerAlgebras.basis 2 3 two_le_three F 0 +
        HammingSchemeBoseMesnerAlgebras.basis 2 3 two_le_three F 1 +
        (2 : F) • HammingSchemeBoseMesnerAlgebras.basis 2 3 two_le_three F 2 := by
  have h₀ : intersectionNumber 2 3 1 1 0 = 4 := by decide
  have h₁ : intersectionNumber 2 3 1 1 1 = 1 := by decide
  have h₂ : intersectionNumber 2 3 1 1 2 = 2 := by decide
  refine StructAlg.ext fun k => ?_
  rw [HammingSchemeBoseMesnerAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp [tensor, StructAlg.basis_apply, h₀, h₁, h₂]

example (F : Type*) [Field F] :
    HammingSchemeBoseMesnerAlgebras.basis 2 3 two_le_three F 1 *
        HammingSchemeBoseMesnerAlgebras.basis 2 3 two_le_three F 2 =
      (2 : F) • HammingSchemeBoseMesnerAlgebras.basis 2 3 two_le_three F 1 +
        (2 : F) • HammingSchemeBoseMesnerAlgebras.basis 2 3 two_le_three F 2 := by
  have h₀ : intersectionNumber 2 3 1 2 0 = 0 := by decide
  have h₁ : intersectionNumber 2 3 1 2 1 = 2 := by decide
  have h₂ : intersectionNumber 2 3 1 2 2 = 2 := by decide
  refine StructAlg.ext fun k => ?_
  rw [HammingSchemeBoseMesnerAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp [tensor, StructAlg.basis_apply, h₀, h₁, h₂]

/-- The multiplication map is the product: in `𝒜(H(3, 2))`, `A_1 A_2 = 2 A_1 + 3 A_3`. -/
example (F : Type*) [Field F] :
    hammingBoseMesnerMultiplication 3 2 two_le_two F
        (HammingSchemeBoseMesnerAlgebras.basis 3 2 two_le_two F 1)
        (HammingSchemeBoseMesnerAlgebras.basis 3 2 two_le_two F 2) =
      (2 : F) • HammingSchemeBoseMesnerAlgebras.basis 3 2 two_le_two F 1 +
        (3 : F) • HammingSchemeBoseMesnerAlgebras.basis 3 2 two_le_two F 3 := by
  have h₀ : intersectionNumber 3 2 1 2 0 = 0 := by decide
  have h₁ : intersectionNumber 3 2 1 2 1 = 2 := by decide
  have h₂ : intersectionNumber 3 2 1 2 2 = 0 := by decide
  have h₃ : intersectionNumber 3 2 1 2 3 = 3 := by decide
  refine StructAlg.ext fun k => ?_
  rw [hammingBoseMesnerMultiplication, LinearMap.mul_apply', HammingSchemeBoseMesnerAlgebras.basis,
    StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp [tensor, StructAlg.basis_apply, h₀, h₁, h₂, h₃]

/-- Squaring in `𝒜(H(1, 3))`: `(a A_0 + b A_1)^2 = (a^2 + 2 b^2) A_0 + (2ab + b^2) A_1`, from
`A_1^2 = 2 A_0 + A_1`. -/
example (F : Type*) [Field F] :
    hammingBoseMesnerSquaring 1 3 two_le_three F =
      ![X 0 ^ 2 + 2 * X 1 ^ 2, 2 * X 0 * X 1 + X 1 ^ 2] := by
  have h000 : intersectionNumber 1 3 0 0 0 = 1 := by decide
  have h001 : intersectionNumber 1 3 0 0 1 = 0 := by decide
  have h010 : intersectionNumber 1 3 0 1 0 = 0 := by decide
  have h011 : intersectionNumber 1 3 0 1 1 = 1 := by decide
  have h100 : intersectionNumber 1 3 1 0 0 = 0 := by decide
  have h101 : intersectionNumber 1 3 1 0 1 = 1 := by decide
  have h110 : intersectionNumber 1 3 1 1 0 = 2 := by decide
  have h111 : intersectionNumber 1 3 1 1 1 = 1 := by decide
  funext o
  fin_cases o <;>
    simp [hammingBoseMesnerSquaring, diagonalPolynomial, bilinearTensor,
      HammingSchemeBoseMesnerAlgebras.basis, StructAlg.basis_mul_basis_apply, tensor,
      h000, h001, h010, h011, h100, h101, h110, h111, Fin.sum_univ_two] <;> ring

/-! The Hadamard product `A_i ∘ A_j = δ_{ij} A_i`. -/

example (F : Type*) [Field F] :
    hammingBoseMesnerHadamardProduct 2 3 two_le_three F
        (HammingSchemeBoseMesnerAlgebras.basis 2 3 two_le_three F 1)
        (HammingSchemeBoseMesnerAlgebras.basis 2 3 two_le_three F 1) =
      HammingSchemeBoseMesnerAlgebras.basis 2 3 two_le_three F 1 := by
  rw [hammingBoseMesnerHadamardProduct, LinearMap.mk₂_apply]
  refine StructAlg.ext fun k => ?_
  fin_cases k <;> simp [HammingSchemeBoseMesnerAlgebras.basis, StructAlg.basis_apply]

example (F : Type*) [Field F] :
    hammingBoseMesnerHadamardProduct 2 3 two_le_three F
        (HammingSchemeBoseMesnerAlgebras.basis 2 3 two_le_three F 1)
        (HammingSchemeBoseMesnerAlgebras.basis 2 3 two_le_three F 2) = 0 := by
  rw [hammingBoseMesnerHadamardProduct, LinearMap.mk₂_apply]
  refine StructAlg.ext fun k => ?_
  fin_cases k <;> simp [HammingSchemeBoseMesnerAlgebras.basis, StructAlg.basis_apply]

/-! The Krawtchouk values `K_i(j)` of `H(2, 3)`, the matrix `P` with rows `j` and columns `i`:
`(1, 4, 4), (1, 1, -2), (1, -2, 1)`; the transform sends `A_i` to the column `i` of `P`. -/

example : (List.range 3).flatMap (fun j => (List.range 3).map fun i => krawtchouk 2 3 i j) =
    [1, 4, 4, 1, 1, -2, 1, -2, 1] := by
  decide

example (F : Type*) [Field F] (h3 : ((3 : ℕ) : F) ≠ 0) :
    hammingBoseMesnerFourierTransform 2 3 two_le_three F h3
        (HammingSchemeBoseMesnerAlgebras.basis 2 3 two_le_three F 1) = ![4, 1, -2] := by
  have h₀ : krawtchouk 2 3 1 0 = 4 := by decide
  have h₁ : krawtchouk 2 3 1 1 = 1 := by decide
  have h₂ : krawtchouk 2 3 1 2 = -2 := by decide
  funext j
  fin_cases j <;>
    simp [hammingBoseMesnerFourierTransform, Matrix.mulVec, dotProduct,
      Finsupp.single_apply, h₀, h₁, h₂]

end Catalogue.Tests.HammingSchemeBoseMesnerAlgebras
