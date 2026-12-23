import Catalogue.GreenAlgebrasCyclicPrimeOrder

/-! Checks of the definitions of O000125, M000325, and M000689 against the records, with values
computed outside Lean by polynomial division modulo `(x - 2) U_{p-1}(x/2)`: the basis
`v_m = U_{m-1}(x/2)`, the full multiplication table for `p = 3`, the relations
`v_2 v_m = v_{m-1} + v_{m+1}` and `v_2 v_p = 2 v_p` of the record and further products for
`p = 5`, and the squaring polynomials for `p = 3`. -/

namespace Catalogue.Tests.GreenAlgebrasCyclicPrimeOrder

open Catalogue OpenTanuki Polynomial Module

/-- `3` is prime. -/
instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- `5` is prime. -/
instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- `S_3 = U_3(x/2) = x^3 - 2x`. -/
theorem S_three (R : Type*) [CommRing R] : Chebyshev.S R 3 = X ^ 3 - 2 * X := by
  rw [show (3 : ℤ) = 1 + 2 by norm_num, Chebyshev.S_add_two, show (1 : ℤ) + 1 = 2 by norm_num,
    Chebyshev.S_two, Chebyshev.S_one]
  ring

/-- `S_4 = U_4(x/2) = x^4 - 3x^2 + 1`. -/
theorem S_four (R : Type*) [CommRing R] : Chebyshev.S R 4 = X ^ 4 - 3 * X ^ 2 + 1 := by
  rw [show (4 : ℤ) = 2 + 2 by norm_num, Chebyshev.S_add_two, show (2 : ℤ) + 1 = 3 by norm_num,
    S_three, Chebyshev.S_two]
  ring

/-- The basis of `A_3(R)` is `v_1 = 1`, `v_2 = x`, `v_3 = x^2 - 1`, and the modulus is
`(x - 2)(x^2 - 1)`. -/
theorem basis3 (R : Type*) [CommRing R] :
    GreenAlgebrasCyclicPrimeOrder.basis 3 R 0 = AdjoinRoot.mk _ 1 ∧
      GreenAlgebrasCyclicPrimeOrder.basis 3 R 1 = AdjoinRoot.mk _ X ∧
      GreenAlgebrasCyclicPrimeOrder.basis 3 R 2 = AdjoinRoot.mk _ (X ^ 2 - 1) ∧
      GreenAlgebrasCyclicPrimeOrder.modulus 3 R = (X - C 2) * (X ^ 2 - 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [GreenAlgebrasCyclicPrimeOrder.basis_apply]
  · simp [GreenAlgebrasCyclicPrimeOrder.basis_apply]
  · simp [GreenAlgebrasCyclicPrimeOrder.basis_apply, Chebyshev.S_two]
  · simp [GreenAlgebrasCyclicPrimeOrder.modulus, Chebyshev.S_two]

/-- The multiplication table of `A_3(R)`: `v_2 v_2 = v_1 + v_3`, `v_2 v_3 = 2 v_3`,
`v_3 v_3 = 3 v_3`, and `v_1` is the identity. -/
theorem table3 (R : Type*) [CommRing R] :
    let v := GreenAlgebrasCyclicPrimeOrder.basis 3 R
    v 0 * v 0 = v 0 ∧ v 0 * v 1 = v 1 ∧ v 0 * v 2 = v 2 ∧ v 1 * v 0 = v 1 ∧
      v 1 * v 1 = v 0 + v 2 ∧ v 1 * v 2 = v 2 + v 2 ∧ v 2 * v 0 = v 2 ∧ v 2 * v 1 = v 2 + v 2 ∧
      v 2 * v 2 = v 2 + v 2 + v 2 := by
  intro v
  obtain ⟨h0, h1, h2, hg⟩ := basis3 R
  simp only [v, h0, h1, h2, ← map_mul, ← map_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine AdjoinRoot.mk_eq_mk.mpr ?_ <;> rw [hg]
  · exact ⟨0, by ring⟩
  · exact ⟨0, by ring⟩
  · exact ⟨0, by ring⟩
  · exact ⟨0, by ring⟩
  · exact ⟨0, by ring⟩
  · exact ⟨1, by simp only [map_ofNat]; ring⟩
  · exact ⟨0, by ring⟩
  · exact ⟨1, by simp only [map_ofNat]; ring⟩
  · exact ⟨X + 2, by simp only [map_ofNat]; ring⟩

/-! Products in `A_5(R)`, with `v_m` of index `m - 1`. -/

/-- The basis of `A_5(R)` is `1, x, x^2 - 1, x^3 - 2x, x^4 - 3x^2 + 1`, and the modulus is `(x - 2)(x^4 - 3x^2 + 1)`. -/
theorem basis5 (R : Type*) [CommRing R] :
    GreenAlgebrasCyclicPrimeOrder.basis 5 R 0 = AdjoinRoot.mk _ 1 ∧
      GreenAlgebrasCyclicPrimeOrder.basis 5 R 1 = AdjoinRoot.mk _ X ∧
      GreenAlgebrasCyclicPrimeOrder.basis 5 R 2 = AdjoinRoot.mk _ (X ^ 2 - 1) ∧
      GreenAlgebrasCyclicPrimeOrder.basis 5 R 3 = AdjoinRoot.mk _ (X ^ 3 - 2 * X) ∧
      GreenAlgebrasCyclicPrimeOrder.basis 5 R 4 = AdjoinRoot.mk _ (X ^ 4 - 3 * X ^ 2 + 1) ∧
      GreenAlgebrasCyclicPrimeOrder.modulus 5 R = (X - C 2) * (X ^ 4 - 3 * X ^ 2 + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [GreenAlgebrasCyclicPrimeOrder.basis_apply]
  · simp [GreenAlgebrasCyclicPrimeOrder.basis_apply]
  · simp [GreenAlgebrasCyclicPrimeOrder.basis_apply, Chebyshev.S_two]
  · simp [GreenAlgebrasCyclicPrimeOrder.basis_apply, S_three]
  · simp [GreenAlgebrasCyclicPrimeOrder.basis_apply, S_four]
  · simp [GreenAlgebrasCyclicPrimeOrder.modulus, S_four]

/-- The record's relations `v_2 v_m = v_{m-1} + v_{m+1}` for `1 ≤ m < 5` and `v_2 v_5 = 2 v_5`,
and the products `v_3 v_4 = v_2 + 2 v_5`, `v_4 v_4 = v_1 + 3 v_5`, and `v_5 v_5 = 5 v_5`. -/
example (R : Type*) [CommRing R] :
    let v := GreenAlgebrasCyclicPrimeOrder.basis 5 R
    v 1 * v 0 = v 1 ∧ v 1 * v 1 = v 0 + v 2 ∧ v 1 * v 2 = v 1 + v 3 ∧ v 1 * v 3 = v 2 + v 4 ∧
      v 1 * v 4 = v 4 + v 4 ∧ v 2 * v 3 = v 1 + v 4 + v 4 ∧ v 3 * v 3 = v 0 + v 4 + v 4 + v 4 ∧
      v 4 * v 4 = v 4 + v 4 + v 4 + v 4 + v 4 := by
  intro v
  obtain ⟨h0, h1, h2, h3, h4, hg⟩ := basis5 R
  simp only [v, h0, h1, h2, h3, h4, ← map_mul, ← map_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine AdjoinRoot.mk_eq_mk.mpr ?_ <;> rw [hg]
  · exact ⟨0, by ring⟩
  · exact ⟨0, by ring⟩
  · exact ⟨0, by ring⟩
  · exact ⟨0, by ring⟩
  · exact ⟨1, by simp only [map_ofNat]; ring⟩
  · exact ⟨1, by simp only [map_ofNat]; ring⟩
  · exact ⟨X + 2, by simp only [map_ofNat]; ring⟩
  · exact ⟨X ^ 3 + 2 * X ^ 2 + X + 2, by simp only [map_ofNat]; ring⟩

/-! Squaring in `A_3(R)`: `a^2 = (a_1^2 + a_2^2) v_1 + 2 a_1 a_2 v_2 +
(2 a_1 a_3 + a_2^2 + 4 a_2 a_3 + 3 a_3^2) v_3`. -/

example (R : Type*) [CommRing R] : greenAlgebraSquaring 3 R =
    ![MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2, 2 * MvPolynomial.X 0 * MvPolynomial.X 1,
      2 * MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 ^ 2 +
        4 * MvPolynomial.X 1 * MvPolynomial.X 2 + 3 * MvPolynomial.X 2 ^ 2] := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := table3 R
  funext k
  fin_cases k <;>
    simp [greenAlgebraSquaring, diagonalPolynomial, bilinearTensor, Fin.sum_univ_three, h00, h01,
      h02, h10, h11, h12, h20, h21, h22] <;> ring

/-- Green algebra multiplication in `A_5(R)`: `v_2 v_5 = 2 v_5` and `v_3 v_4 = v_2 + 2 v_5`. -/
example (R : Type*) [CommRing R] :
    let v := GreenAlgebrasCyclicPrimeOrder.basis 5 R
    greenAlgebraMultiplication 5 R (v 1) (v 4) = v 4 + v 4 ∧
      greenAlgebraMultiplication 5 R (v 2) (v 3) = v 1 + v 4 + v 4 := by
  intro v
  obtain ⟨h0, h1, h2, h3, h4, hg⟩ := basis5 R
  simp only [greenAlgebraMultiplication, LinearMap.mul_apply', v, h1, h2, h3, h4, ← map_mul,
    ← map_add]
  refine ⟨?_, ?_⟩ <;> refine AdjoinRoot.mk_eq_mk.mpr ?_ <;> rw [hg]
  · exact ⟨1, by simp only [map_ofNat]; ring⟩
  · exact ⟨1, by simp only [map_ofNat]; ring⟩

end Catalogue.Tests.GreenAlgebrasCyclicPrimeOrder
