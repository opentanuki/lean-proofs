import Catalogue.NaturalMaps.AdditionsCatalogue

/-! Checks of the addition maps of the first algebras of the catalogue (matrices, Clifford algebras, spin factors, Temperley-Lieb algebras, complex numbers, so(3), cyclic group algebras, and the AES field) against their records: the
polynomials, evaluated at the coordinates of two elements in the basis of the algebra, give the
coordinates of the sum, which is the definition in the records. -/

namespace Catalogue.Tests.AdditionsCatalogue

open Catalogue OpenTanuki MvPolynomial Module Polynomial Finset

/-- The addition polynomials of M003429 give the coordinates of the sum in the basis of O000100. -/
example (n : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (MatrixAlgebras n R)) (i₀ : Fin (n * n)) :
    MvPolynomial.eval (Fin.append ((MatrixAlgebras.basis n R).repr x₀) ((MatrixAlgebras.basis n R).repr y₀))
      (matrixAddition n R i₀) = (MatrixAlgebras.basis n R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 5`, for dimension 4 from the formula of O000100. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (matrixAddition 2 ℚ ⟨1, by decide⟩) = 6 := by
  simp [matrixAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003455 give the coordinates of the sum in the basis of O000127. -/
example (p q : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (CliffordAlgebras p q R)) (i₀ : Fin (2 ^ (p + q))) :
    MvPolynomial.eval (Fin.append ((CliffordAlgebras.basis p q R).repr x₀) ((CliffordAlgebras.basis p q R).repr y₀))
      (cliffordAddition p q R i₀) = (CliffordAlgebras.basis p q R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 33`, for dimension 32 from the formula of O000127. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (cliffordAddition 3 2 ℚ ⟨1, by decide⟩) = 34 := by
  simp [cliffordAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003490 give the coordinates of the sum in the basis of O000232. -/
example (m : ℕ) (F : Type*) [Field F] (x₀ y₀ : (JordanSpinFactors m F)) (i₀ : Fin (m + 1)) :
    MvPolynomial.eval (Fin.append ((JordanSpinFactors.basis m F).repr x₀) ((JordanSpinFactors.basis m F).repr y₀))
      (jordanSpinFactorAddition m F i₀) = (JordanSpinFactors.basis m F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 4`, for dimension 3 from the formula of O000232. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (jordanSpinFactorAddition 2 ℚ ⟨1, by decide⟩) = 5 := by
  simp [jordanSpinFactorAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003515 give the coordinates of the sum in the basis of O000257. -/
example (n : ℕ) (F : Type*) [Field F] (δ : F) (x₀ y₀ : (TemperleyLiebAlgebras n F δ)) (i₀ : Fin (catalan n)) :
    MvPolynomial.eval (Fin.append ((TemperleyLiebAlgebras.basis n F δ).repr x₀) ((TemperleyLiebAlgebras.basis n F δ).repr y₀))
      (temperleyLiebAddition n F δ i₀) = (TemperleyLiebAlgebras.basis n F δ).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003562 give the coordinates of the sum in the basis of O000304. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (ComplexNumbers R)) (i₀ : Fin 2) :
    MvPolynomial.eval (Fin.append ((ComplexNumbers.basis R).repr x₀) ((ComplexNumbers.basis R).repr y₀))
      (complexAddition R i₀) = (ComplexNumbers.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 3`, for dimension 2 from the formula of O000304. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (complexAddition ℚ ⟨1, by decide⟩) = 4 := by
  simp [complexAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003573 give the coordinates of the sum in the basis of O000321. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (So3LieAlgebra R)) (i₀ : Fin 3) :
    MvPolynomial.eval (Fin.append ((So3LieAlgebra.basis R).repr x₀) ((So3LieAlgebra.basis R).repr y₀))
      (additionInSo3 R i₀) = (So3LieAlgebra.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 4`, for dimension 3 from the formula of O000321. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (additionInSo3 ℚ ⟨1, by decide⟩) = 5 := by
  simp [additionInSo3, basisAddition]
  norm_num

/-- The addition polynomials of M003587 give the coordinates of the sum in the basis of O000355. -/
example (n : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (CyclicGroupAlgebras n R)) (i₀ : Fin n) :
    MvPolynomial.eval (Fin.append ((CyclicGroupAlgebras.basis n R).repr x₀) ((CyclicGroupAlgebras.basis n R).repr y₀))
      (cyclicGroupAlgebraAddition n R i₀) = (CyclicGroupAlgebras.basis n R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 3`, for dimension 2 from the formula of O000355. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (cyclicGroupAlgebraAddition 2 ℚ ⟨1, by decide⟩) = 4 := by
  simp [cyclicGroupAlgebraAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003593 give the coordinates of the sum in the basis of O000375. -/
example (x₀ y₀ : AesField) (i₀ : Fin 8) :
    MvPolynomial.eval (Fin.append (AesField.basis.repr x₀) (AesField.basis.repr y₀))
      (aesFieldAddition  i₀) = AesField.basis.repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

end Catalogue.Tests.AdditionsCatalogue
