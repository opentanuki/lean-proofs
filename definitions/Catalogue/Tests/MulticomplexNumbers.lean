import Catalogue.MulticomplexNumbers

/-! Checks of the multicomplex definitions against the records O000308, M001037, M001038, M001039,
M001040, and M001041. The expected values come from the recursive description of the record,
`ℂ_n(R) = ℂ_{n-1}(R)[i_n]/(i_n^2 + 1)` with
`(z₁ + z₂i_n)(w₁ + w₂i_n) = (z₁w₁ - z₂w₂) + (z₁w₂ + z₂w₁)i_n`, evaluated outside Lean on integer
coordinates: the structure constants of `ℂ_2` and `ℂ_3`, and the maps at sample points of `ℂ_3`. The
inverse is checked through `Z Z⁻¹ = 1` for the generic element of `ℂ_1`; its recursion
`MulticomplexNumbers.inv`, which `multicomplexInverse` applies to the generic element, is checked at
rational points of `ℂ_2` and `ℂ_3` with all coordinates nonzero, against `Z Z⁻¹ = 1` and against the
inverse computed outside Lean from the record's recursion. -/

namespace Catalogue.Tests.MulticomplexNumbers

open Catalogue OpenTanuki MvPolynomial Module

/-! The structure constants of `ℂ_2` and `ℂ_3`. -/

example : MulticomplexNumbers.tensor 2 ℤ = fun a b c =>
    (![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]], ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, -1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0]]] :
      Fin 4 → Fin 4 → Fin 4 → ℤ) a b c := by
  decide

example : MulticomplexNumbers.tensor 3 ℤ = fun a b c =>
    (![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]], ![![0, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0]], ![![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0]], ![![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0]]] :
      Fin 8 → Fin 8 → Fin 8 → ℤ) a b c := by
  decide

/-! The maps at sample points of `ℂ_3`. -/

/-- A sample element. -/
def x : MulticomplexNumbers 3 ℤ := ![2, -1, 3, 1, -2, 0, 1, 4]

/-- A sample element. -/
def y : MulticomplexNumbers 3 ℤ := ![1, 2, -1, 0, 3, -2, 1, 1]

/-- The coordinates of `x`. -/
def v : Fin (2 ^ 3) → ℤ := ![2, -1, 3, 1, -2, 0, 1, 4]

/-- Evaluating the squaring polynomials at `v` gives the coordinates of `vv`, computed from the
structure constants. -/
theorem eval_squaring (n : ℕ) (v : Fin (2 ^ n) → ℤ) (k : Fin (2 ^ n)) :
    eval v (multicomplexSquaring n ℤ k) = (MulticomplexNumbers.tensor n ℤ).eval v v k := by
  have hT : bilinearTensor (MulticomplexNumbers.basis n ℤ) (MulticomplexNumbers.basis n ℤ)
      (MulticomplexNumbers.basis n ℤ) (LinearMap.mul ℤ (MulticomplexNumbers n ℤ)) =
      MulticomplexNumbers.tensor n ℤ :=
    StructAlg.structureTensor_basis
  simp only [multicomplexSquaring, diagonalPolynomial, map_sum, map_mul, eval_C, eval_X,
    Tensor.eval]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (· * v i * v j) (congrFun (congrFun (congrFun hT i) j) k)

example : (fun k => eval v (multicomplexSquaring 3 ℤ k)) = ![-24, -2, 18, 14, -6, -22, 0, 10] := by
  funext k
  exact (eval_squaring 3 v k).trans (by revert k; decide)

/-- The basis element `e_∅` of `ℂ_3` over the integers. -/
def e₀ : MulticomplexNumbers 3 ℤ := Pi.single 0 1

example : (fun k => (e₀ * x : MulticomplexNumbers 3 ℤ) k) = fun k => x k := by
  decide

example : (fun k => multicomplexMultiplication 3 ℤ x y k) = ![10, 5, -10, 0, 1, -11, 9, 4] := by
  decide

example : (fun k => multicomplexConjugation 3 ℤ (by norm_num) x k) = ![2, -1, 3, 1, 2, 0, -1, -4] := by
  funext k
  exact (Hypercomplex.diagonalMap_structAlg_apply _ x k).trans (by revert k; decide)

/-! The norm `z₁^2 + z₂^2` of `ℂ_3` at the sample point, and in `ℂ_2` the record's formula of the
bicomplex norm. -/

example : (fun k => eval v (multicomplexNorm 3 ℤ (by norm_num) k)) = ![14, -18, 10, -18] := by
  funext k
  simp only [multicomplexNorm, map_add, map_sum, map_mul, eval_C, eval_X]
  revert k
  decide

example (R : Type*) [CommRing R] : multicomplexNorm 2 R (by norm_num) =
    ![X 0 ^ 2 - X 1 ^ 2 + X 2 ^ 2 - X 3 ^ 2, 2 * (X 0 * X 1 + X 2 * X 3)] := by
  funext k
  fin_cases k <;>
    simp [multicomplexNorm, Fin.sum_univ_two, MulticomplexNumbers.tensor,
      MulticomplexNumbers.sign] <;>
    ring

/-! The inverse: `Z Z⁻¹ = 1` for the generic element of `ℂ_1` over the rational functions, with
the product computed from the structure constants. -/

open StraightLine.Division (vars RatFun) in
example (F : Type*) [Field F] (k : Fin (2 ^ 1)) :
    (MulticomplexNumbers.tensor 1 (RatFun (2 ^ 1) F)).eval (vars (2 ^ 1) F)
      (multicomplexInverse 1 F) k = if (k : ℕ) = 0 then 1 else 0 := by
  have hN : vars 2 F 0 ^ 2 + vars 2 F 1 ^ 2 ≠ 0 := by
    intro h
    have h' : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) F) = 0 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 2) F) (RatFun 2 F)
      simpa [StraightLine.Division.vars] using h
    have := congrArg (eval ![1, 0]) h'
    simp at this
  fin_cases k <;>
    simp [multicomplexInverse, MulticomplexNumbers.inv, Tensor.eval, Fin.sum_univ_two,
      MulticomplexNumbers.tensor, MulticomplexNumbers.sign] <;>
    field_simp; ring

/-! The recursion of the inverse at rational points of `ℂ_2` and `ℂ_3` with all coordinates
nonzero: `Z Z⁻¹ = 1` with the product computed from the structure constants, and `Z⁻¹` against the
value of the record's recursion computed outside Lean. -/

/-- A sample element of `ℂ_2` over the rationals. -/
def w2 : Fin (2 ^ 2) → ℚ := ![2, -1, 3, 1]

/-- A sample element of `ℂ_3` over the rationals. -/
def w3 : Fin (2 ^ 3) → ℚ := ![2, -1, 3, 1, -2, 1, 1, 4]

example : (MulticomplexNumbers.tensor 2 ℚ).eval w2 (MulticomplexNumbers.inv 2 w2) =
    ![1, 0, 0, 0] := by
  decide +kernel

example : MulticomplexNumbers.inv 2 w2 = ![4 / 25, -3 / 25, -7 / 25, -1 / 25] := by
  decide +kernel

example : (MulticomplexNumbers.tensor 3 ℚ).eval w3 (MulticomplexNumbers.inv 3 w3) =
    ![1, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

example : MulticomplexNumbers.inv 3 w3 = ![16922 / 241995, 24979 / 241995, -9769 / 241995,
    19067 / 241995, 22106 / 241995, -3883 / 241995, 15973 / 241995, -19624 / 241995] := by
  decide +kernel

end Catalogue.Tests.MulticomplexNumbers
