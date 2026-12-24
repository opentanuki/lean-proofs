import Catalogue.NaturalMaps.AdditionsCliffordLie

/-! Checks of the addition maps of the exterior, Clifford, and geometric algebras and the Lie algebras of physics against their records: the
polynomials, evaluated at the coordinates of two elements in the basis of the algebra, give the
coordinates of the sum, which is the definition in the records. -/

namespace Catalogue.Tests.AdditionsCliffordLie

open Catalogue OpenTanuki MvPolynomial Module Polynomial Finset

/-- The addition polynomials of M003454 give the coordinates of the sum in the basis of O000126. -/
example (n : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (ExteriorAlgebras n R)) (i₀ : Fin (2 ^ n)) :
    MvPolynomial.eval (Fin.append ((ExteriorAlgebras.basis n R).repr x₀) ((ExteriorAlgebras.basis n R).repr y₀))
      (exteriorAlgebraAddition n R i₀) = (ExteriorAlgebras.basis n R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 5`, for dimension 4 from the formula of O000126. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (exteriorAlgebraAddition 2 ℚ ⟨1, by decide⟩) = 6 := by
  simp [exteriorAlgebraAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003457 give the coordinates of the sum in the basis of O000129. -/
example (n : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (EvenExteriorAlgebras n R)) (i₀ : Fin (2 ^ (n - 1))) :
    MvPolynomial.eval (Fin.append ((EvenExteriorAlgebras.basis n R).repr x₀) ((EvenExteriorAlgebras.basis n R).repr y₀))
      (evenExteriorAlgebraAddition n R i₀) = (EvenExteriorAlgebras.basis n R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 3`, for dimension 2 from the formula of O000129. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (evenExteriorAlgebraAddition 2 ℚ ⟨1, by decide⟩) = 4 := by
  simp [evenExteriorAlgebraAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003458 give the coordinates of the sum in the basis of O000200. -/
example (n : ℕ) (F : Type*) [Field F] (x₀ y₀ : (SpecialLinearLieAlgebras n F)) (i₀ : Fin (n * n - 1)) :
    MvPolynomial.eval (Fin.append ((SpecialLinearLieAlgebras.basis n F).repr x₀) ((SpecialLinearLieAlgebras.basis n F).repr y₀))
      (specialLinearLieAlgebraAddition n F i₀) = (SpecialLinearLieAlgebras.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 4`, for dimension 3 from the formula of O000200. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (specialLinearLieAlgebraAddition 2 ℚ ⟨1, by decide⟩) = 5 := by
  simp [specialLinearLieAlgebraAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003459 give the coordinates of the sum in the basis of O000201. -/
example (n : ℕ) (F : Type*) [Field F] (x₀ y₀ : (OrthogonalLieAlgebras n F)) (i₀ : Fin (n * (n - 1) / 2)) :
    MvPolynomial.eval (Fin.append ((OrthogonalLieAlgebras.basis n F).repr x₀) ((OrthogonalLieAlgebras.basis n F).repr y₀))
      (orthogonalLieAlgebraAddition n F i₀) = (OrthogonalLieAlgebras.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003558 give the coordinates of the sum in the basis of O000300. -/
example (F : Type*) [Field F] (x₀ y₀ : (Sl2LieAlgebra F)) (i₀ : Fin 3) :
    MvPolynomial.eval (Fin.append ((Sl2LieAlgebra.basis F).repr x₀) ((Sl2LieAlgebra.basis F).repr y₀))
      (additionInSl2 F i₀) = (Sl2LieAlgebra.basis F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 4`, for dimension 3 from the formula of O000300. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (additionInSl2 ℚ ⟨1, by decide⟩) = 5 := by
  simp [additionInSl2, basisAddition]
  norm_num

/-- The addition polynomials of M003559 give the coordinates of the sum in the basis of O000301. -/
example (F : Type*) [Field F] (x₀ y₀ : (Sl3LieAlgebra F)) (i₀ : Fin 8) :
    MvPolynomial.eval (Fin.append ((Sl3LieAlgebra.basis F).repr x₀) ((Sl3LieAlgebra.basis F).repr y₀))
      (additionInSl3 F i₀) = (Sl3LieAlgebra.basis F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 9`, for dimension 8 from the formula of O000301. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (additionInSl3 ℚ ⟨1, by decide⟩) = 10 := by
  simp [additionInSl3, basisAddition]
  norm_num

/-- The addition polynomials of M003560 give the coordinates of the sum in the basis of O000302. -/
example (F : Type*) [Field F] (x₀ y₀ : (Sl4LieAlgebra F)) (i₀ : Fin 15) :
    MvPolynomial.eval (Fin.append ((Sl4LieAlgebra.basis F).repr x₀) ((Sl4LieAlgebra.basis F).repr y₀))
      (additionInSl4 F i₀) = (Sl4LieAlgebra.basis F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 16`, for dimension 15 from the formula of O000302. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (additionInSl4 ℚ ⟨1, by decide⟩) = 17 := by
  simp [additionInSl4, basisAddition]
  norm_num

/-- The addition polynomials of M003572 give the coordinates of the sum in the basis of O000320. -/
example (n : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (GeneralLinearLieAlgebras n R)) (i₀ : Fin (n * n)) :
    MvPolynomial.eval (Fin.append ((GeneralLinearLieAlgebras.basis n R).repr x₀) ((GeneralLinearLieAlgebras.basis n R).repr y₀))
      (generalLinearLieAlgebraAddition n R i₀) = (GeneralLinearLieAlgebras.basis n R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 5`, for dimension 4 from the formula of O000320. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (generalLinearLieAlgebraAddition 2 ℚ ⟨1, by decide⟩) = 6 := by
  simp [generalLinearLieAlgebraAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003574 give the coordinates of the sum in the basis of O000322. -/
example (F : Type*) [Field F] (x₀ y₀ : (Su2LieAlgebra F)) (i₀ : Fin 3) :
    MvPolynomial.eval (Fin.append ((Su2LieAlgebra.basis F).repr x₀) ((Su2LieAlgebra.basis F).repr y₀))
      (additionInSu2 F i₀) = (Su2LieAlgebra.basis F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 4`, for dimension 3 from the formula of O000322. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (additionInSu2 ℚ ⟨1, by decide⟩) = 5 := by
  simp [additionInSu2, basisAddition]
  norm_num

/-- The addition polynomials of M003575 give the coordinates of the sum in the basis of O000323. -/
example (x₀ y₀ : Su3LieAlgebra) (i₀ : Fin 8) :
    MvPolynomial.eval (Fin.append (Su3LieAlgebra.basis.repr x₀) (Su3LieAlgebra.basis.repr y₀))
      (additionInSu3  i₀) = Su3LieAlgebra.basis.repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003576 give the coordinates of the sum in the basis of O000324. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (Se3LieAlgebra R)) (i₀ : Fin 6) :
    MvPolynomial.eval (Fin.append ((Se3LieAlgebra.basis R).repr x₀) ((Se3LieAlgebra.basis R).repr y₀))
      (additionInSe3 R i₀) = (Se3LieAlgebra.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 7`, for dimension 6 from the formula of O000324. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (additionInSe3 ℚ ⟨1, by decide⟩) = 8 := by
  simp [additionInSe3, basisAddition]
  norm_num

/-- The addition polynomials of M003577 give the coordinates of the sum in the basis of O000325. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (LorentzLieAlgebra R)) (i₀ : Fin 6) :
    MvPolynomial.eval (Fin.append ((LorentzLieAlgebra.basis R).repr x₀) ((LorentzLieAlgebra.basis R).repr y₀))
      (additionInTheLorentzAlgebra R i₀) = (LorentzLieAlgebra.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 7`, for dimension 6 from the formula of O000325. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (additionInTheLorentzAlgebra ℚ ⟨1, by decide⟩) = 8 := by
  simp [additionInTheLorentzAlgebra, basisAddition]
  norm_num

/-- The addition polynomials of M003579 give the coordinates of the sum in the basis of O000340. -/
example (p q r : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (DegenerateCliffordAlgebras p q r R)) (i₀ : Fin (2 ^ (p + q + r))) :
    MvPolynomial.eval (Fin.append ((DegenerateCliffordAlgebras.basis p q r R).repr x₀) ((DegenerateCliffordAlgebras.basis p q r R).repr y₀))
      (degenerateCliffordAddition p q r R i₀) = (DegenerateCliffordAlgebras.basis p q r R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 129`, for dimension 128 from the formula of O000340. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (degenerateCliffordAddition 3 2 2 ℚ ⟨1, by decide⟩) = 130 := by
  simp [degenerateCliffordAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003580 give the coordinates of the sum in the basis of O000341. -/
example (p q r : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (EvenCliffordAlgebras p q r R)) (i₀ : Fin (2 ^ (p + q + r - 1))) :
    MvPolynomial.eval (Fin.append ((EvenCliffordAlgebras.basis p q r R).repr x₀) ((EvenCliffordAlgebras.basis p q r R).repr y₀))
      (evenCliffordAddition p q r R i₀) = (EvenCliffordAlgebras.basis p q r R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 65`, for dimension 64 from the formula of O000341. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (evenCliffordAddition 3 2 2 ℚ ⟨1, by decide⟩) = 66 := by
  simp [evenCliffordAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003581 give the coordinates of the sum in the basis of O000342. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (PauliAlgebra R)) (i₀ : Fin 8) :
    MvPolynomial.eval (Fin.append ((PauliAlgebra.basis R).repr x₀) ((PauliAlgebra.basis R).repr y₀))
      (pauliAlgebraAddition R i₀) = (PauliAlgebra.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 9`, for dimension 8 from the formula of O000342. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (pauliAlgebraAddition ℚ ⟨1, by decide⟩) = 10 := by
  simp [pauliAlgebraAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003582 give the coordinates of the sum in the basis of O000343. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (SpacetimeAlgebra R)) (i₀ : Fin 16) :
    MvPolynomial.eval (Fin.append ((SpacetimeAlgebra.basis R).repr x₀) ((SpacetimeAlgebra.basis R).repr y₀))
      (spacetimeAlgebraAddition R i₀) = (SpacetimeAlgebra.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 17`, for dimension 16 from the formula of O000343. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (spacetimeAlgebraAddition ℚ ⟨1, by decide⟩) = 18 := by
  simp [spacetimeAlgebraAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003583 give the coordinates of the sum in the basis of O000344. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (DiracAlgebra R)) (i₀ : Fin 16) :
    MvPolynomial.eval (Fin.append ((DiracAlgebra.basis R).repr x₀) ((DiracAlgebra.basis R).repr y₀))
      (diracAlgebraAddition R i₀) = (DiracAlgebra.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 17`, for dimension 16 from the formula of O000344. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (diracAlgebraAddition ℚ ⟨1, by decide⟩) = 18 := by
  simp [diracAlgebraAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003584 give the coordinates of the sum in the basis of O000345. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (ProjectiveGeometricAlgebra R)) (i₀ : Fin 16) :
    MvPolynomial.eval (Fin.append ((ProjectiveGeometricAlgebra.basis R).repr x₀) ((ProjectiveGeometricAlgebra.basis R).repr y₀))
      (projectiveGeometricAlgebraAddition R i₀) = (ProjectiveGeometricAlgebra.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 17`, for dimension 16 from the formula of O000345. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (projectiveGeometricAlgebraAddition ℚ ⟨1, by decide⟩) = 18 := by
  simp [projectiveGeometricAlgebraAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003585 give the coordinates of the sum in the basis of O000346. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (MotorAlgebra R)) (i₀ : Fin 8) :
    MvPolynomial.eval (Fin.append ((MotorAlgebra.basis R).repr x₀) ((MotorAlgebra.basis R).repr y₀))
      (motorAlgebraAddition R i₀) = (MotorAlgebra.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 9`, for dimension 8 from the formula of O000346. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (motorAlgebraAddition ℚ ⟨1, by decide⟩) = 10 := by
  simp [motorAlgebraAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003586 give the coordinates of the sum in the basis of O000347. -/
example (R : Type*) [CommRing R] (x₀ y₀ : (ConformalGeometricAlgebra R)) (i₀ : Fin 32) :
    MvPolynomial.eval (Fin.append ((ConformalGeometricAlgebra.basis R).repr x₀) ((ConformalGeometricAlgebra.basis R).repr y₀))
      (conformalGeometricAlgebraAddition R i₀) = (ConformalGeometricAlgebra.basis R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 33`, for dimension 32 from the formula of O000347. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (conformalGeometricAlgebraAddition ℚ ⟨1, by decide⟩) = 34 := by
  simp [conformalGeometricAlgebraAddition, basisAddition]
  norm_num

end Catalogue.Tests.AdditionsCliffordLie
