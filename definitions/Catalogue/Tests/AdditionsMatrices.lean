import Catalogue.NaturalMaps.AdditionsMatrices

/-! Checks of the addition maps of the structured matrix algebras against their records: the
polynomials, evaluated at the coordinates of two elements in the basis of the algebra, give the
coordinates of the sum, which is the definition in the records. -/

namespace Catalogue.Tests.AdditionsMatrices

open Catalogue OpenTanuki MvPolynomial Module Polynomial Finset

/-- The addition polynomials of M003430 give the coordinates of the sum in the basis of O000101. -/
example (n : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (UpperTriangularMatrixAlgebras n R)) (i₀ : Fin (n * (n + 1) / 2)) :
    MvPolynomial.eval (Fin.append ((UpperTriangularMatrixAlgebras.basis n R).repr x₀) ((UpperTriangularMatrixAlgebras.basis n R).repr y₀))
      (upperTriangularMatrixAddition n R i₀) = (UpperTriangularMatrixAlgebras.basis n R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003431 give the coordinates of the sum in the basis of O000102. -/
example (n : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (StrictlyUpperTriangularMatrixAlgebras n R)) (i₀ : Fin (n * (n - 1) / 2)) :
    MvPolynomial.eval (Fin.append ((StrictlyUpperTriangularMatrixAlgebras.basis n R).repr x₀) ((StrictlyUpperTriangularMatrixAlgebras.basis n R).repr y₀))
      (strictlyUpperTriangularMatrixAddition n R i₀) = (StrictlyUpperTriangularMatrixAlgebras.basis n R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003432 give the coordinates of the sum in the basis of O000103. -/
example (a b : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (TwoBlockUpperTriangularMatrixAlgebras a b R)) (i₀ : Fin (a ^ 2 + a * b + b ^ 2)) :
    MvPolynomial.eval (Fin.append ((TwoBlockUpperTriangularMatrixAlgebras.basis a b R).repr x₀) ((TwoBlockUpperTriangularMatrixAlgebras.basis a b R).repr y₀))
      (twoBlockUpperTriangularMatrixAddition a b R i₀) = (TwoBlockUpperTriangularMatrixAlgebras.basis a b R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 13`, for dimension 12 from the formula of O000103. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (twoBlockUpperTriangularMatrixAddition 2 2 ℚ ⟨1, by decide⟩) = 14 := by
  simp [twoBlockUpperTriangularMatrixAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003433 give the coordinates of the sum in the basis of O000104. -/
example (n d : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (MatrixAlgebrasOverTruncatedPolynomialRings n d R)) (i₀ : Fin (d * (n * n))) :
    MvPolynomial.eval (Fin.append ((MatrixAlgebrasOverTruncatedPolynomialRings.basis n d R).repr x₀) ((MatrixAlgebrasOverTruncatedPolynomialRings.basis n d R).repr y₀))
      (matrixAdditionOverTruncatedPolynomialRings n d R i₀) = (MatrixAlgebrasOverTruncatedPolynomialRings.basis n d R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 9`, for dimension 8 from the formula of O000104. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (matrixAdditionOverTruncatedPolynomialRings 2 2 ℚ ⟨1, by decide⟩) = 10 := by
  simp [matrixAdditionOverTruncatedPolynomialRings, basisAddition]
  norm_num

/-- The addition polynomials of M003434 give the coordinates of the sum in the basis of O000105. -/
example (n d : ℕ) (K : Type*) [Field K] (g : K[X]) (hdeg : g.degree ≤ d) (hcoeff : g.coeff d = 1) (x₀ y₀ : (MatrixAlgebrasOverFieldExtensions n K g)) (i₀ : Fin (d * (n * n))) :
    MvPolynomial.eval (Fin.append ((MatrixAlgebrasOverFieldExtensions.basis n d K g hdeg hcoeff).repr x₀) ((MatrixAlgebrasOverFieldExtensions.basis n d K g hdeg hcoeff).repr y₀))
      (matrixAdditionOverFieldExtensions n d K g hdeg hcoeff i₀) = (MatrixAlgebrasOverFieldExtensions.basis n d K g hdeg hcoeff).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003435 give the coordinates of the sum in the basis of O000106. -/
example (k : ℕ) (n : Fin k → ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (ProductsOfMatrixAlgebras k n R)) (i₀ : Fin (∑ l, n l * n l)) :
    MvPolynomial.eval (Fin.append ((ProductsOfMatrixAlgebras.basis k n R).repr x₀) ((ProductsOfMatrixAlgebras.basis k n R).repr y₀))
      (additionInProductsOfMatrixAlgebras k n R i₀) = (ProductsOfMatrixAlgebras.basis k n R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003436 give the coordinates of the sum in the basis of O000107. -/
example (K : Type*) [Field K] (g : K[X]) (d r : ℕ) (parts : Fin r → ℕ) (x₀ y₀ : (PrimaryMatrixCentralizerAlgebras K g d r parts)) (i₀ : Fin (d * ∑ i, ∑ j, min (parts i) (parts j))) :
    MvPolynomial.eval (Fin.append ((PrimaryMatrixCentralizerAlgebras.basis K g d r parts).repr x₀) ((PrimaryMatrixCentralizerAlgebras.basis K g d r parts).repr y₀))
      (additionInCentralizerAlgebrasOfPrimaryMatrices K g d r parts i₀) = (PrimaryMatrixCentralizerAlgebras.basis K g d r parts).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003437 give the coordinates of the sum in the basis of O000108. -/
example (a b : ℕ) (R : Type*) [CommRing R] (P : Matrix (Fin b) (Fin a) R) (x₀ y₀ : (SandwichMatrixAlgebras a b R P)) (i₀ : Fin (a * b)) :
    MvPolynomial.eval (Fin.append ((SandwichMatrixAlgebras.basis a b R P).repr x₀) ((SandwichMatrixAlgebras.basis a b R P).repr y₀))
      (sandwichMatrixAddition a b R P i₀) = (SandwichMatrixAlgebras.basis a b R P).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003492 give the coordinates of the sum in the basis of O000234. -/
example (n : ℕ) (F : Type*) [Field F] (lam : F) (x₀ y₀ : (QuasiassociativeMatrixMutations n F lam)) (i₀ : Fin (n * n)) :
    MvPolynomial.eval (Fin.append ((QuasiassociativeMatrixMutations.basis n F lam).repr x₀) ((QuasiassociativeMatrixMutations.basis n F lam).repr y₀))
      (mutatedMatrixAddition n F lam i₀) = (QuasiassociativeMatrixMutations.basis n F lam).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003578 give the coordinates of the sum in the basis of O000326. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (HomogeneousTransformationMatrices R)) (i₀ : Fin 13) :
    MvPolynomial.eval (Fin.append ((HomogeneousTransformationMatrices.basis R).repr x₀) ((HomogeneousTransformationMatrices.basis R).repr y₀))
      (homogeneousTransformationAddition R i₀) = (HomogeneousTransformationMatrices.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 14`, for dimension 13 from the formula of O000326. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (homogeneousTransformationAddition ℚ ⟨1, by decide⟩) = 15 := by
  simp [homogeneousTransformationAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003603 give the coordinates of the sum in the basis of O000385. -/
example (m : ℕ) (K : Type*) [Field K] [Fintype K] (g : K[X]) (x₀ y₀ : (LinearizedPolynomialAlgebras m K g)) (i₀ : Fin (m * m)) :
    MvPolynomial.eval (Fin.append ((LinearizedPolynomialAlgebras.basis m K g).repr x₀) ((LinearizedPolynomialAlgebras.basis m K g).repr y₀))
      (linearizedPolynomialAddition m K g i₀) = (LinearizedPolynomialAlgebras.basis m K g).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003605 give the coordinates of the sum in the basis of O000410. -/
example (n : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (MatrixAlgebrasOverQuaternions n R)) (i₀ : Fin (4 * (n * n))) :
    MvPolynomial.eval (Fin.append ((MatrixAlgebrasOverQuaternions.basis n R).repr x₀) ((MatrixAlgebrasOverQuaternions.basis n R).repr y₀))
      (quaternionMatrixAddition n R i₀) = (MatrixAlgebrasOverQuaternions.basis n R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 17`, for dimension 16 from the formula of O000410. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (quaternionMatrixAddition 2 ℚ ⟨1, by decide⟩) = 18 := by
  simp [quaternionMatrixAddition, basisAddition]
  norm_num

end Catalogue.Tests.AdditionsMatrices
