import Catalogue.JacobsonWittAlgebras
import Catalogue.Tests.Support.LeibnizNilpotent
import Mathlib.Algebra.Field.ZMod

/-! Checks of the definitions of the Jacobson-Witt algebras against the records O000215, M000465,
and M000953, with values computed outside Lean from derivations of the truncated polynomial ring, as
their values on the generators: all structure constants for `(n, p) = (1, 3), (1, 5), (2, 2)`, the
Jacobi identity on basis elements of `W(1; 1)` over `𝔽_3` and `𝔽_5`, and the `p`-maps of `W(1; 1)`
for `p = 2, 3` and of `W(2; 1)` for `p = 2`, from `D^p(x_l)` computed by the Leibniz rule, the last
reduced modulo two. -/

namespace Catalogue.Tests.JacobsonWittAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The fields with three and five elements. -/
instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The structure constants of `W(1; 1)` for `p = 3`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 3, JacobsonWittAlgebras.tensor 1 3 ℤ a b c =
    tableEntry [(0, 1, 0, 1), (0, 2, 1, 2), (1, 0, 0, -1), (1, 2, 2, 1), (2, 0, 1, -2), (2, 1, 2, -1)] a b c := by
  decide

/-- The structure constants of `W(1; 1)` for `p = 5`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 5, JacobsonWittAlgebras.tensor 1 5 ℤ a b c =
    tableEntry [(0, 1, 0, 1), (0, 2, 1, 2), (0, 3, 2, 3), (0, 4, 3, 4), (1, 0, 0, -1), (1, 2, 2, 1),
      (1, 3, 3, 2), (1, 4, 4, 3), (2, 0, 1, -2), (2, 1, 2, -1), (2, 3, 4, 1), (3, 0, 2, -3),
      (3, 1, 3, -2), (3, 2, 4, -1), (4, 0, 3, -4), (4, 1, 4, -3)] a b c := by
  decide

/-- The structure constants of `W(2; 1)` for `p = 2`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 8, JacobsonWittAlgebras.tensor 2 2 ℤ a b c =
    tableEntry [(0, 2, 0, 1), (0, 3, 1, 1), (0, 6, 4, 1), (0, 7, 5, 1), (1, 2, 1, 1), (1, 4, 0, -1),
      (1, 5, 1, -1), (1, 6, 2, -1), (1, 6, 5, 1), (1, 7, 3, -1), (2, 0, 0, -1),
      (2, 1, 1, -1), (2, 6, 6, 1), (2, 7, 7, 1), (3, 0, 1, -1), (3, 4, 2, -1), (3, 5, 3, -1),
      (3, 6, 7, 1), (4, 1, 0, 1), (4, 3, 2, 1), (4, 5, 4, 1), (4, 7, 6, 1), (5, 1, 1, 1),
      (5, 3, 3, 1), (5, 4, 4, -1), (5, 6, 6, -1), (6, 0, 4, -1), (6, 1, 2, 1), (6, 1, 5, -1),
      (6, 2, 6, -1), (6, 3, 7, -1), (6, 5, 6, 1), (7, 0, 5, -1), (7, 1, 3, 1), (7, 2, 7, -1),
      (7, 4, 6, -1)] a b c := by
  decide

/-- The Jacobi identity on basis elements of `W(1; 1)` over `𝔽_3`. -/
example : ∀ i j k l : Fin 3, ∑ m, JacobsonWittAlgebras.tensor 1 3 (ZMod 3) j k m * JacobsonWittAlgebras.tensor 1 3 (ZMod 3) i m l =
    ∑ m, JacobsonWittAlgebras.tensor 1 3 (ZMod 3) i j m * JacobsonWittAlgebras.tensor 1 3 (ZMod 3) m k l + ∑ m, JacobsonWittAlgebras.tensor 1 3 (ZMod 3) i k m * JacobsonWittAlgebras.tensor 1 3 (ZMod 3) j m l := by
  decide

/-- The Jacobi identity on basis elements of `W(1; 1)` over `𝔽_5`. -/
example : ∀ i j k l : Fin 5, ∑ m, JacobsonWittAlgebras.tensor 1 5 (ZMod 5) j k m * JacobsonWittAlgebras.tensor 1 5 (ZMod 5) i m l =
    ∑ m, JacobsonWittAlgebras.tensor 1 5 (ZMod 5) i j m * JacobsonWittAlgebras.tensor 1 5 (ZMod 5) m k l + ∑ m, JacobsonWittAlgebras.tensor 1 5 (ZMod 5) i k m * JacobsonWittAlgebras.tensor 1 5 (ZMod 5) j m l := by
  decide

/-- The `p`-map of `W(1; 1)` for `p = 2`, the coefficients of `D^2(x_l)`. -/
example (F : Type*) [Field F] [CharP F 2] : jacobsonWittPMap 1 2 F = ![X 0 * X 1, X 1 ^ 2] := by
  funext k
  fin_cases k <;>
    simp [jacobsonWittPMap, JacobsonWittAlgebras.applyDer, JacobsonWittAlgebras.variable_,
      JacobsonWittAlgebras.part, JacobsonWittAlgebras.der, JacobsonWittAlgebras.expo, digitsVec,
      Fin.sum_univ_succ]; ring

/-- The `p`-map of `W(1; 1)` for `p = 3`, the coefficients of `D^3(x_l)`. -/
example (F : Type*) [Field F] [CharP F 3] : jacobsonWittPMap 1 3 F = ![2 * X 0 ^ 2 * X 2 + X 0 * X 1 ^ 2, 8 * X 0 * X 1 * X 2 + X 1 ^ 3, 2 * X 0 * X 2 ^ 2 + 7 * X 1 ^ 2 * X 2] := by
  funext k
  fin_cases k <;>
    simp [jacobsonWittPMap, JacobsonWittAlgebras.applyDer, JacobsonWittAlgebras.variable_,
      JacobsonWittAlgebras.part, JacobsonWittAlgebras.der, JacobsonWittAlgebras.expo, digitsVec,
      Fin.sum_univ_succ] <;> ring

/-- The coordinate along `x^{(0, 0)} ∂_1` of the `2`-map of `W(2; 1)`, the coefficient in
`D^2(x_1)`, reduced modulo two. -/
example (F : Type*) [Field F] [CharP F 2] :
    jacobsonWittPMap 2 2 F 0 = (X 0 : MvPolynomial (Fin (2 * 2 ^ 2)) F) * (X 2 : MvPolynomial (Fin (2 * 2 ^ 2)) F) + (X 1 : MvPolynomial (Fin (2 * 2 ^ 2)) F) * (X 4 : MvPolynomial (Fin (2 * 2 ^ 2)) F) := by
  simp [jacobsonWittPMap, JacobsonWittAlgebras.applyDer, JacobsonWittAlgebras.variable_,
    JacobsonWittAlgebras.part, JacobsonWittAlgebras.der, JacobsonWittAlgebras.expo, digitsVec,
    Fin.sum_univ_succ]
  ring

/-- The coordinate along `x^{(0, 1)} ∂_1` of the `2`-map of `W(2; 1)`, the coefficient in
`D^2(x_1)`, reduced modulo two. -/
example (F : Type*) [Field F] [CharP F 2] :
    jacobsonWittPMap 2 2 F 1 = (X 0 : MvPolynomial (Fin (2 * 2 ^ 2)) F) * (X 3 : MvPolynomial (Fin (2 * 2 ^ 2)) F) + (X 1 : MvPolynomial (Fin (2 * 2 ^ 2)) F) * (X 2 : MvPolynomial (Fin (2 * 2 ^ 2)) F) + (X 1 : MvPolynomial (Fin (2 * 2 ^ 2)) F) * (X 5 : MvPolynomial (Fin (2 * 2 ^ 2)) F) := by
  simp [jacobsonWittPMap, JacobsonWittAlgebras.applyDer, JacobsonWittAlgebras.variable_,
    JacobsonWittAlgebras.part, JacobsonWittAlgebras.der, JacobsonWittAlgebras.expo, digitsVec,
    Fin.sum_univ_succ]
  ring

/-- The coordinate along `x^{(1, 0)} ∂_1` of the `2`-map of `W(2; 1)`, the coefficient in
`D^2(x_1)`, reduced modulo two. -/
example (F : Type*) [Field F] [CharP F 2] :
    jacobsonWittPMap 2 2 F 2 = (X 1 : MvPolynomial (Fin (2 * 2 ^ 2)) F) * (X 6 : MvPolynomial (Fin (2 * 2 ^ 2)) F) + (X 2 : MvPolynomial (Fin (2 * 2 ^ 2)) F) ^ 2 + (X 3 : MvPolynomial (Fin (2 * 2 ^ 2)) F) * (X 4 : MvPolynomial (Fin (2 * 2 ^ 2)) F) := by
  simp [jacobsonWittPMap, JacobsonWittAlgebras.applyDer, JacobsonWittAlgebras.variable_,
    JacobsonWittAlgebras.part, JacobsonWittAlgebras.der, JacobsonWittAlgebras.expo, digitsVec,
    Fin.sum_univ_succ]
  ring

/-- The coordinate along `x^{(1, 1)} ∂_1` of the `2`-map of `W(2; 1)`, the coefficient in
`D^2(x_1)`, reduced modulo two. -/
example (F : Type*) [Field F] [CharP F 2] :
    jacobsonWittPMap 2 2 F 3 = (X 1 : MvPolynomial (Fin (2 * 2 ^ 2)) F) * (X 7 : MvPolynomial (Fin (2 * 2 ^ 2)) F) + (X 3 : MvPolynomial (Fin (2 * 2 ^ 2)) F) * (X 5 : MvPolynomial (Fin (2 * 2 ^ 2)) F) := by
  have h2 : (2 : MvPolynomial (Fin (2 * 2 ^ 2)) F) = 0 := by
    rw [← map_ofNat (MvPolynomial.C (σ := Fin (2 * 2 ^ 2))) 2,
      show (2 : F) = 0 by exact_mod_cast CharP.cast_eq_zero F 2, map_zero]
  simp [jacobsonWittPMap, JacobsonWittAlgebras.applyDer, JacobsonWittAlgebras.variable_,
    JacobsonWittAlgebras.part, JacobsonWittAlgebras.der, JacobsonWittAlgebras.expo, digitsVec,
    Fin.sum_univ_succ]
  linear_combination ((X 2 : MvPolynomial (Fin (2 * 2 ^ 2)) F) * (X 3 : MvPolynomial (Fin (2 * 2 ^ 2)) F)) * h2

/-- The coordinate along `x^{(0, 0)} ∂_2` of the `2`-map of `W(2; 1)`, the coefficient in
`D^2(x_2)`, reduced modulo two. -/
example (F : Type*) [Field F] [CharP F 2] :
    jacobsonWittPMap 2 2 F 4 = (X 0 : MvPolynomial (Fin (2 * 2 ^ 2)) F) * (X 6 : MvPolynomial (Fin (2 * 2 ^ 2)) F) + (X 4 : MvPolynomial (Fin (2 * 2 ^ 2)) F) * (X 5 : MvPolynomial (Fin (2 * 2 ^ 2)) F) := by
  simp [jacobsonWittPMap, JacobsonWittAlgebras.applyDer, JacobsonWittAlgebras.variable_,
    JacobsonWittAlgebras.part, JacobsonWittAlgebras.der, JacobsonWittAlgebras.expo, digitsVec,
    Fin.sum_univ_succ]

/-- The coordinate along `x^{(0, 1)} ∂_2` of the `2`-map of `W(2; 1)`, the coefficient in
`D^2(x_2)`, reduced modulo two. -/
example (F : Type*) [Field F] [CharP F 2] :
    jacobsonWittPMap 2 2 F 5 = (X 0 : MvPolynomial (Fin (2 * 2 ^ 2)) F) * (X 7 : MvPolynomial (Fin (2 * 2 ^ 2)) F) + (X 1 : MvPolynomial (Fin (2 * 2 ^ 2)) F) * (X 6 : MvPolynomial (Fin (2 * 2 ^ 2)) F) + (X 5 : MvPolynomial (Fin (2 * 2 ^ 2)) F) ^ 2 := by
  simp [jacobsonWittPMap, JacobsonWittAlgebras.applyDer, JacobsonWittAlgebras.variable_,
    JacobsonWittAlgebras.part, JacobsonWittAlgebras.der, JacobsonWittAlgebras.expo, digitsVec,
    Fin.sum_univ_succ]
  ring

/-- The coordinate along `x^{(1, 0)} ∂_2` of the `2`-map of `W(2; 1)`, the coefficient in
`D^2(x_2)`, reduced modulo two. -/
example (F : Type*) [Field F] [CharP F 2] :
    jacobsonWittPMap 2 2 F 6 = (X 2 : MvPolynomial (Fin (2 * 2 ^ 2)) F) * (X 6 : MvPolynomial (Fin (2 * 2 ^ 2)) F) + (X 4 : MvPolynomial (Fin (2 * 2 ^ 2)) F) * (X 7 : MvPolynomial (Fin (2 * 2 ^ 2)) F) + (X 5 : MvPolynomial (Fin (2 * 2 ^ 2)) F) * (X 6 : MvPolynomial (Fin (2 * 2 ^ 2)) F) := by
  simp [jacobsonWittPMap, JacobsonWittAlgebras.applyDer, JacobsonWittAlgebras.variable_,
    JacobsonWittAlgebras.part, JacobsonWittAlgebras.der, JacobsonWittAlgebras.expo, digitsVec,
    Fin.sum_univ_succ]
  ring

/-- The coordinate along `x^{(1, 1)} ∂_2` of the `2`-map of `W(2; 1)`, the coefficient in
`D^2(x_2)`, reduced modulo two. -/
example (F : Type*) [Field F] [CharP F 2] :
    jacobsonWittPMap 2 2 F 7 = (X 2 : MvPolynomial (Fin (2 * 2 ^ 2)) F) * (X 7 : MvPolynomial (Fin (2 * 2 ^ 2)) F) + (X 3 : MvPolynomial (Fin (2 * 2 ^ 2)) F) * (X 6 : MvPolynomial (Fin (2 * 2 ^ 2)) F) := by
  have h2 : (2 : MvPolynomial (Fin (2 * 2 ^ 2)) F) = 0 := by
    rw [← map_ofNat (MvPolynomial.C (σ := Fin (2 * 2 ^ 2))) 2,
      show (2 : F) = 0 by exact_mod_cast CharP.cast_eq_zero F 2, map_zero]
  simp [jacobsonWittPMap, JacobsonWittAlgebras.applyDer, JacobsonWittAlgebras.variable_,
    JacobsonWittAlgebras.part, JacobsonWittAlgebras.der, JacobsonWittAlgebras.expo, digitsVec,
    Fin.sum_univ_succ]
  linear_combination ((X 5 : MvPolynomial (Fin (2 * 2 ^ 2)) F) * (X 7 : MvPolynomial (Fin (2 * 2 ^ 2)) F)) * h2

end Catalogue.Tests.JacobsonWittAlgebras
