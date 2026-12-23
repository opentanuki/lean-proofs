import Catalogue.BicomplexNumbers

/-! Checks of the bicomplex definitions against the records O000307, M001030, M001031, M001032,
M001033, M001034, M001035, and M001036. The expected values come from the records: the
multiplication table of `1, i₁, i₂, j` given by `i₁^2 = i₂^2 = -1`, `j^2 = 1`, `i₁i₂ = j`,
`i₁j = -i₂`, `i₂j = -i₁`; the product `(z₁ + z₂i₂)(w₁ + w₂i₂) = (z₁w₁ - z₂w₂) + (z₁w₂ + z₂w₁)i₂` of
complex coordinates, evaluated outside Lean at a sample point; the formula of the square; the
conjugations at a sample point; `Z Z^†₂ = N(Z)`; and `Z Z⁻¹ = 1` for the generic element. -/

namespace Catalogue.Tests.BicomplexNumbers

open Catalogue OpenTanuki MvPolynomial Module

/-! The multiplication table. -/

example : structureTensor (BicomplexNumbers.basis ℤ) = fun a b c =>
    (![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]], ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, -1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0]]] :
      Fin 4 → Fin 4 → Fin 4 → ℤ) a b c :=
  StructAlg.structureTensor_basis.trans (by decide)

/-! The product of complex coordinates and the conjugations at sample points. -/

/-- A sample element. -/
def x : BicomplexNumbers ℤ := ![2, -1, 3, 1]

/-- A sample element. -/
def y : BicomplexNumbers ℤ := ![1, 2, -1, 4]

example : (fun k => bicomplexMultiplication ℤ x y k) = ![11, -8, 3, 16] := by
  decide

example : (fun k => bicomplexConjugationType1 ℤ x k) = ![2, 1, 3, -1] := by
  funext k
  exact (Hypercomplex.diagonalMap_structAlg_apply _ x k).trans (by revert k; decide)

example : (fun k => bicomplexConjugationType2 ℤ x k) = ![2, -1, -3, -1] := by
  funext k
  exact (Hypercomplex.diagonalMap_structAlg_apply _ x k).trans (by revert k; decide)

example : (fun k => bicomplexConjugationType3 ℤ x k) = ![2, 1, -3, 1] := by
  funext k
  exact (Hypercomplex.diagonalMap_structAlg_apply _ x k).trans (by revert k; decide)

/-! Squaring is `(z₁^2 - z₂^2) + 2z₁z₂i₂`. -/

example (R : Type*) [CommRing R] : bicomplexSquaring R =
    ![X 0 ^ 2 - X 1 ^ 2 - X 2 ^ 2 + X 3 ^ 2, 2 * X 0 * X 1 - 2 * X 2 * X 3,
      2 * (X 0 * X 2 - X 1 * X 3), 2 * (X 0 * X 3 + X 1 * X 2)] := by
  have hT : bilinearTensor (BicomplexNumbers.basis R) (BicomplexNumbers.basis R)
      (BicomplexNumbers.basis R) (LinearMap.mul R (BicomplexNumbers R)) =
      MulticomplexNumbers.tensor 2 R :=
    StructAlg.structureTensor_basis
  funext k
  have h : bicomplexSquaring R k =
      ∑ i, ∑ j, C (MulticomplexNumbers.tensor 2 R i j k) * X i * X j := by
    simp only [bicomplexSquaring, diagonalPolynomial]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (fun c => C c * X i * X j) (congrFun (congrFun (congrFun hT i) j) k)
  rw [h]
  fin_cases k <;>
    simp (config := { decide := true }) [Fin.sum_univ_four, MulticomplexNumbers.tensor,
      MulticomplexNumbers.sign] <;>
    ring

/-! The norm: the coordinates of `Z Z^†₂` are those of `N(Z)` on `1, i₁` and `0` on `i₂, j`, and
the norm is that of `ℂ_2`. -/

example (R : Type*) [CommRing R] (x : Fin 4 → R) :
    (MulticomplexNumbers.tensor 2 R).eval x ![x 0, x 1, -x 2, -x 3] =
      ![eval x (bicomplexNorm R 0), eval x (bicomplexNorm R 1), 0, 0] := by
  funext k
  fin_cases k <;>
    simp (config := { decide := true }) [Tensor.eval, Fin.sum_univ_four,
      MulticomplexNumbers.tensor, MulticomplexNumbers.sign, bicomplexNorm] <;>
    ring

example (R : Type*) [CommRing R] : bicomplexNorm R = multicomplexNorm 2 R (by norm_num) := by
  funext k
  fin_cases k <;>
    simp [bicomplexNorm, multicomplexNorm, Fin.sum_univ_two, MulticomplexNumbers.tensor,
      MulticomplexNumbers.sign] <;>
    ring

/-! The inverse: `Z Z⁻¹ = 1` for the generic element, with the product computed from the
multiplication table. -/

open StraightLine.Division (vars RatFun) in
example (F : Type*) [Field F] (k : Fin 4) :
    (MulticomplexNumbers.tensor 2 (RatFun 4 F)).eval (vars 4 F) (bicomplexInverse F) k =
      if (k : ℕ) = 0 then 1 else 0 := by
  set u := vars 4 F 0 ^ 2 - vars 4 F 1 ^ 2 + vars 4 F 2 ^ 2 - vars 4 F 3 ^ 2 with hu
  set v := 2 * (vars 4 F 0 * vars 4 F 1 + vars 4 F 2 * vars 4 F 3) with hv
  have hD : u ^ 2 + v ^ 2 ≠ 0 := by
    intro h
    have h' : ((X 0 ^ 2 - X 1 ^ 2 + X 2 ^ 2 - X 3 ^ 2) ^ 2 +
        (2 * (X 0 * X 1 + X 2 * X 3)) ^ 2 : MvPolynomial (Fin 4) F) = 0 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 4) F) (RatFun 4 F)
      simpa [StraightLine.Division.vars, hu, hv, map_ofNat] using h
    have := congrArg (eval ![1, 0, 0, 0]) h'
    simp at this
  fin_cases k <;>
    simp (config := { decide := true }) [bicomplexInverse, Tensor.eval, Fin.sum_univ_four,
      MulticomplexNumbers.tensor, MulticomplexNumbers.sign, ← hu, ← hv] <;>
    field_simp <;> ring

end Catalogue.Tests.BicomplexNumbers
