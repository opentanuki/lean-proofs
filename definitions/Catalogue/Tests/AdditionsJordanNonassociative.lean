import Catalogue.NaturalMaps.AdditionsJordanNonassociative

/-! Checks of the addition maps of the Jordan, Norton, and genetic algebras against their records: the
polynomials, evaluated at the coordinates of two elements in the basis of the algebra, give the
coordinates of the sum, which is the definition in the records. -/

namespace Catalogue.Tests.AdditionsJordanNonassociative

open Catalogue OpenTanuki MvPolynomial Module Polynomial Finset

/-- The addition polynomials of M003480 give the coordinates of the sum in the basis of O000222. -/
example (F : Type*) [Field F] [CharZero F] (x₀ y₀ : (NortonSakumaAlgebra3a F)) (i₀ : Fin 4) :
    MvPolynomial.eval (Fin.append ((NortonSakumaAlgebra3a.basis F).repr x₀) ((NortonSakumaAlgebra3a.basis F).repr y₀))
      (nortonSakuma3aAddition F i₀) = (NortonSakumaAlgebra3a.basis F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 5`, for dimension 4 from the formula of O000222. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (nortonSakuma3aAddition ℚ ⟨1, by decide⟩) = 6 := by
  simp [nortonSakuma3aAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003481 give the coordinates of the sum in the basis of O000223. -/
example {d : ℕ} (Γ : MatsuoAlgebras.PointLineSpace d) (F : Type*) [Field F] [Invertible (2 : F)] (η : F) (x₀ y₀ : (MatsuoAlgebras Γ F η)) (i₀ : Fin d) :
    MvPolynomial.eval (Fin.append ((MatsuoAlgebras.basis Γ F η).repr x₀) ((MatsuoAlgebras.basis Γ F η).repr y₀))
      (matsuoAlgebraAddition Γ F η i₀) = (MatsuoAlgebras.basis Γ F η).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003482 give the coordinates of the sum in the basis of O000224. -/
example (n : ℕ) (F : Type*) [Field F] [CharZero F] (x₀ y₀ : (NortonAlgebrasJohnsonGraphs n F)) (i₀ : Fin (n * (n - 3) / 2)) :
    MvPolynomial.eval (Fin.append ((NortonAlgebrasJohnsonGraphs.basis n F).repr x₀) ((NortonAlgebrasJohnsonGraphs.basis n F).repr y₀))
      (nortonJohnsonAddition n F i₀) = (NortonAlgebrasJohnsonGraphs.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003483 give the coordinates of the sum in the basis of O000225. -/
example (n k q : ℕ) (K : Type*) [Field K] [DecidableEq K] (σ : Fin q ≃ K) (F : Type*) [Field F] [CharZero F] (x₀ y₀ : (NortonAlgebrasGrassmannGraphs n k q K σ F)) (i₀ : Fin ((q ^ n - 1) / (q - 1) - 1)) :
    MvPolynomial.eval (Fin.append ((NortonAlgebrasGrassmannGraphs.basis n k q K σ F).repr x₀) ((NortonAlgebrasGrassmannGraphs.basis n k q K σ F).repr y₀))
      (nortonGrassmannAddition n k q K σ F i₀) = (NortonAlgebrasGrassmannGraphs.basis n k q K σ F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003484 give the coordinates of the sum in the basis of O000226. -/
example (d e i q : ℕ) (K : Type*) [Field K] [DecidableEq K] (σ : Fin q ≃ K) (F : Type*) [Field F] (x₀ y₀ : (NortonAlgebrasBilinearFormsGraphs d e i q K σ F)) (i₀ : Fin (NortonAlgebrasBilinearFormsGraphs.dim d e i q σ)) :
    MvPolynomial.eval (Fin.append ((NortonAlgebrasBilinearFormsGraphs.basis d e i q K σ F).repr x₀) ((NortonAlgebrasBilinearFormsGraphs.basis d e i q K σ F).repr y₀))
      (nortonBilinearFormsAddition d e i q K σ F i₀) = (NortonAlgebrasBilinearFormsGraphs.basis d e i q K σ F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003485 give the coordinates of the sum in the basis of O000227. -/
example (n q i : ℕ) (F : Type*) [Field F] (x₀ y₀ : (NortonAlgebrasHammingGraphs n q i F)) (i₀ : Fin (n.choose i * (q - 1) ^ i)) :
    MvPolynomial.eval (Fin.append ((NortonAlgebrasHammingGraphs.basis n q i F).repr x₀) ((NortonAlgebrasHammingGraphs.basis n q i F).repr y₀))
      (nortonHammingAddition n q i F i₀) = (NortonAlgebrasHammingGraphs.basis n q i F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003486 give the coordinates of the sum in the basis of O000228. -/
example (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] (x₀ y₀ : (JordanAlgebrasSymmetricMatrices n F)) (i₀ : Fin (n * (n + 1) / 2)) :
    MvPolynomial.eval (Fin.append ((JordanAlgebrasSymmetricMatrices.basis n F).repr x₀) ((JordanAlgebrasSymmetricMatrices.basis n F).repr y₀))
      (symmetricMatrixJordanAddition n F i₀) = (JordanAlgebrasSymmetricMatrices.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003487 give the coordinates of the sum in the basis of O000229. -/
example (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] (x₀ y₀ : (JordanAlgebrasFullMatrices n F)) (i₀ : Fin (n * n)) :
    MvPolynomial.eval (Fin.append ((JordanAlgebrasFullMatrices.basis n F).repr x₀) ((JordanAlgebrasFullMatrices.basis n F).repr y₀))
      (matrixJordanAddition n F i₀) = (JordanAlgebrasFullMatrices.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003488 give the coordinates of the sum in the basis of O000230. -/
example (n : ℕ) (F : Type*) [Field F] (x₀ y₀ : (JordanAlgebrasComplexHermitianMatrices n F)) (i₀ : Fin (n * n)) :
    MvPolynomial.eval (Fin.append ((JordanAlgebrasComplexHermitianMatrices.basis n F).repr x₀) ((JordanAlgebrasComplexHermitianMatrices.basis n F).repr y₀))
      (hermitianMatrixJordanAddition n F i₀) = (JordanAlgebrasComplexHermitianMatrices.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 5`, for dimension 4 from the formula of O000230. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (hermitianMatrixJordanAddition 2 ℚ ⟨1, by decide⟩) = 6 := by
  simp [hermitianMatrixJordanAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003489 give the coordinates of the sum in the basis of O000231. -/
example (m : ℕ) (F : Type*) [Field F] (x₀ y₀ : (HermitianJordanAlgebrasRankThree m F)) (i₀ : Fin (3 + 3 * m)) :
    MvPolynomial.eval (Fin.append ((HermitianJordanAlgebrasRankThree.basis m F).repr x₀) ((HermitianJordanAlgebrasRankThree.basis m F).repr y₀))
      (hermitianRankThreeJordanAddition m F i₀) = (HermitianJordanAlgebrasRankThree.basis m F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 10`, for dimension 9 from the formula of O000231. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (hermitianRankThreeJordanAddition 2 ℚ ⟨1, by decide⟩) = 11 := by
  simp [hermitianRankThreeJordanAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003491 give the coordinates of the sum in the basis of O000233. -/
example (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] (x₀ y₀ : (JordanAlgebrasUpperTriangularMatrices n F)) (i₀ : Fin (n * (n + 1) / 2)) :
    MvPolynomial.eval (Fin.append ((JordanAlgebrasUpperTriangularMatrices.basis n F).repr x₀) ((JordanAlgebrasUpperTriangularMatrices.basis n F).repr y₀))
      (triangularJordanAddition n F i₀) = (JordanAlgebrasUpperTriangularMatrices.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003493 give the coordinates of the sum in the basis of O000235. -/
example (F : Type*) [Field F] [Invertible (2 : F)] (x₀ y₀ : (KaplanskyJordanSuperalgebraK3 F)) (i₀ : Fin 3) :
    MvPolynomial.eval (Fin.append ((KaplanskyJordanSuperalgebraK3.basis F).repr x₀) ((KaplanskyJordanSuperalgebraK3.basis F).repr y₀))
      (additionInTheKaplanskySuperalgebraK3 F i₀) = (KaplanskyJordanSuperalgebraK3.basis F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003494 give the coordinates of the sum in the basis of O000236. -/
example (F : Type*) [Field F] [Invertible (2 : F)] (t : F) (x₀ y₀ : (JordanSuperalgebrasDt F t)) (i₀ : Fin 4) :
    MvPolynomial.eval (Fin.append ((JordanSuperalgebrasDt.basis F t).repr x₀) ((JordanSuperalgebrasDt.basis F t).repr y₀))
      (additionInTheJordanSuperalgebrasDT F t i₀) = (JordanSuperalgebrasDt.basis F t).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003495 give the coordinates of the sum in the basis of O000237. -/
example (F : Type*) [Field F] [Invertible (2 : F)] (x₀ y₀ : (KacJordanSuperalgebraK10 F)) (i₀ : Fin 10) :
    MvPolynomial.eval (Fin.append ((KacJordanSuperalgebraK10.basis F).repr x₀) ((KacJordanSuperalgebraK10.basis F).repr y₀))
      (additionInTheKacSuperalgebraK10 F i₀) = (KacJordanSuperalgebraK10.basis F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003496 give the coordinates of the sum in the basis of O000238. -/
example (m n : ℕ) (F : Type*) [Field F] (x₀ y₀ : (JordanSuperalgebrasOfSuperforms m n F)) (i₀ : Fin (1 + m + 2 * n)) :
    MvPolynomial.eval (Fin.append ((JordanSuperalgebrasOfSuperforms.basis m n F).repr x₀) ((JordanSuperalgebrasOfSuperforms.basis m n F).repr y₀))
      (additionInTheJordanSuperalgebrasOfSuperforms m n F i₀) = (JordanSuperalgebrasOfSuperforms.basis m n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 8`, for dimension 7 from the formula of O000238. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (additionInTheJordanSuperalgebrasOfSuperforms 2 2 ℚ ⟨1, by decide⟩) = 9 := by
  simp [additionInTheJordanSuperalgebrasOfSuperforms, basisAddition]
  norm_num

/-- The addition polynomials of M003497 give the coordinates of the sum in the basis of O000239. -/
example (p : ℕ) (F : Type*) [Field F] (x₀ y₀ : (ChengKacJordanSuperalgebras p F)) (i₀ : Fin (8 * p)) :
    MvPolynomial.eval (Fin.append ((ChengKacJordanSuperalgebras.basis p F).repr x₀) ((ChengKacJordanSuperalgebras.basis p F).repr y₀))
      (additionInTheChengKacSuperalgebras p F i₀) = (ChengKacJordanSuperalgebras.basis p F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 25`, for dimension 24 from the formula of O000239. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (additionInTheChengKacSuperalgebras 3 ℚ ⟨1, by decide⟩) = 26 := by
  simp [additionInTheChengKacSuperalgebras, basisAddition]
  norm_num

/-- The addition polynomials of M003498 give the coordinates of the sum in the basis of O000240. -/
example (n : ℕ) (F : Type*) [Field F] (x₀ y₀ : (KantorDoublesGrassmannPoisson n F)) (i₀ : Fin (2 ^ (n + 1))) :
    MvPolynomial.eval (Fin.append ((KantorDoublesGrassmannPoisson.basis n F).repr x₀) ((KantorDoublesGrassmannPoisson.basis n F).repr y₀))
      (additionInTheKantorDoublesOfGrassmannAlgebras n F i₀) = (KantorDoublesGrassmannPoisson.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 9`, for dimension 8 from the formula of O000240. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (additionInTheKantorDoublesOfGrassmannAlgebras 2 ℚ ⟨1, by decide⟩) = 10 := by
  simp [additionInTheKantorDoublesOfGrassmannAlgebras, basisAddition]
  norm_num

/-- The addition polynomials of M003499 give the coordinates of the sum in the basis of O000241. -/
example (p : ℕ) (F : Type*) [Field F] (x₀ y₀ : (JordanSuperalgebrasVectorType p F)) (i₀ : Fin (2 * p)) :
    MvPolynomial.eval (Fin.append ((JordanSuperalgebrasVectorType.basis p F).repr x₀) ((JordanSuperalgebrasVectorType.basis p F).repr y₀))
      (additionInTheJordanSuperalgebrasOfVectorType p F i₀) = (JordanSuperalgebrasVectorType.basis p F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 7`, for dimension 6 from the formula of O000241. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (additionInTheJordanSuperalgebrasOfVectorType 3 ℚ ⟨1, by decide⟩) = 8 := by
  simp [additionInTheJordanSuperalgebrasOfVectorType, basisAddition]
  norm_num

/-- The addition polynomials of M003510 give the coordinates of the sum in the basis of O000252. -/
example (d : ℕ) (F : Type*) [Field F] (A : Matrix (Fin d) (Fin d) F) (x₀ y₀ : (EvolutionAlgebras d F A)) (i₀ : Fin d) :
    MvPolynomial.eval (Fin.append ((EvolutionAlgebras.basis d F A).repr x₀) ((EvolutionAlgebras.basis d F A).repr y₀))
      (evolutionAlgebraAddition d F A i₀) = (EvolutionAlgebras.basis d F A).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003511 give the coordinates of the sum in the basis of O000253. -/
example (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] (x₀ y₀ : (MendelianGameticAlgebras n F)) (i₀ : Fin n) :
    MvPolynomial.eval (Fin.append ((MendelianGameticAlgebras.basis n F).repr x₀) ((MendelianGameticAlgebras.basis n F).repr y₀))
      (mendelianGameticAddition n F i₀) = (MendelianGameticAlgebras.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003512 give the coordinates of the sum in the basis of O000254. -/
example (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] (x₀ y₀ : (MendelianZygoticAlgebras n F)) (i₀ : Fin (n * (n + 1) / 2)) :
    MvPolynomial.eval (Fin.append ((MendelianZygoticAlgebras.basis n F).repr x₀) ((MendelianZygoticAlgebras.basis n F).repr y₀))
      (mendelianZygoticAddition n F i₀) = (MendelianZygoticAlgebras.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003513 give the coordinates of the sum in the basis of O000255. -/
example (m : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] (β : Matrix (Fin m) (Fin m) F) (x₀ y₀ : (BernsteinAlgebrasOneAnnihilatingCoordinate m F β)) (i₀ : Fin (m + 2)) :
    MvPolynomial.eval (Fin.append ((BernsteinAlgebrasOneAnnihilatingCoordinate.basis m F β).repr x₀) ((BernsteinAlgebrasOneAnnihilatingCoordinate.basis m F β).repr y₀))
      (bernsteinAlgebraAddition m F β i₀) = (BernsteinAlgebrasOneAnnihilatingCoordinate.basis m F β).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003606 give the coordinates of the sum in the basis of O000411. -/
example (n : ℕ) (F : Type*) [Field F] (x₀ y₀ : (JordanAlgebrasQuaternionHermitianMatrices n F)) (i₀ : Fin (n * (2 * n - 1))) :
    MvPolynomial.eval (Fin.append ((JordanAlgebrasQuaternionHermitianMatrices.basis n F).repr x₀) ((JordanAlgebrasQuaternionHermitianMatrices.basis n F).repr y₀))
      (quaternionHermitianMatrixJordanAddition n F i₀) = (JordanAlgebrasQuaternionHermitianMatrices.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 7`, for dimension 6 from the formula of O000411. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (quaternionHermitianMatrixJordanAddition 2 ℚ ⟨1, by decide⟩) = 8 := by
  simp [quaternionHermitianMatrixJordanAddition, basisAddition]
  norm_num

end Catalogue.Tests.AdditionsJordanNonassociative
