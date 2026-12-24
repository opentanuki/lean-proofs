import Catalogue.NaturalMaps.AdditionsLeibnizNilpotent

/-! Checks of the addition maps of the nilpotent, modular, and super Lie algebras, Leibniz and Zinbiel algebras, and quandle algebras against their records: the
polynomials, evaluated at the coordinates of two elements in the basis of the algebra, give the
coordinates of the sum, which is the definition in the records. -/

namespace Catalogue.Tests.AdditionsLeibnizNilpotent

open Catalogue OpenTanuki MvPolynomial Module Polynomial Finset

/-- The addition polynomials of M003462 give the coordinates of the sum in the basis of O000204. -/
example (m : ℕ) (F : Type*) [Field F] (x₀ y₀ : (HeisenbergLieAlgebras m F)) (i₀ : Fin (2 * m + 1)) :
    MvPolynomial.eval (Fin.append ((HeisenbergLieAlgebras.basis m F).repr x₀) ((HeisenbergLieAlgebras.basis m F).repr y₀))
      (heisenbergLieAlgebraAddition m F i₀) = (HeisenbergLieAlgebras.basis m F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 6`, for dimension 5 from the formula of O000204. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (heisenbergLieAlgebraAddition 2 ℚ ⟨1, by decide⟩) = 7 := by
  simp [heisenbergLieAlgebraAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003463 give the coordinates of the sum in the basis of O000205. -/
example (m : ℕ) (F : Type*) [Field F] (x₀ y₀ : (CurrentHeisenbergLieAlgebras m F)) (i₀ : Fin (4 * m + 2)) :
    MvPolynomial.eval (Fin.append ((CurrentHeisenbergLieAlgebras.basis m F).repr x₀) ((CurrentHeisenbergLieAlgebras.basis m F).repr y₀))
      (currentHeisenbergLieAlgebraAddition m F i₀) = (CurrentHeisenbergLieAlgebras.basis m F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 11`, for dimension 10 from the formula of O000205. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (currentHeisenbergLieAlgebraAddition 2 ℚ ⟨1, by decide⟩) = 12 := by
  simp [currentHeisenbergLieAlgebraAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003464 give the coordinates of the sum in the basis of O000206. -/
example (d : ℕ) (F : Type*) [Field F] (D : Matrix (Fin (d - 1)) (Fin (d - 1)) F) (x₀ y₀ : (AlmostAbelianLieAlgebras d F D)) (i₀ : Fin d) :
    MvPolynomial.eval (Fin.append ((AlmostAbelianLieAlgebras.basis d F D).repr x₀) ((AlmostAbelianLieAlgebras.basis d F D).repr y₀))
      (almostAbelianLieAlgebraAddition d F D i₀) = (AlmostAbelianLieAlgebras.basis d F D).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003465 give the coordinates of the sum in the basis of O000207. -/
example (r c : ℕ) (F : Type*) [Field F] (x₀ y₀ : (FreeNilpotentLieAlgebras r c F)) (i₀ : Fin ((FreeNilpotentLieAlgebras.hallList r c).length)) :
    MvPolynomial.eval (Fin.append ((FreeNilpotentLieAlgebras.basis r c F).repr x₀) ((FreeNilpotentLieAlgebras.basis r c F).repr y₀))
      (freeNilpotentLieAlgebraAddition r c F i₀) = (FreeNilpotentLieAlgebras.basis r c F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003466 give the coordinates of the sum in the basis of O000208. -/
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (F : Type*) [Field F] (x₀ y₀ : (GraphLieAlgebras G F)) (i₀ : Fin (n + (GraphLieAlgebras.edges G).length)) :
    MvPolynomial.eval (Fin.append ((GraphLieAlgebras.basis G F).repr x₀) ((GraphLieAlgebras.basis G F).repr y₀))
      (graphLieAlgebraAddition G F i₀) = (GraphLieAlgebras.basis G F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003467 give the coordinates of the sum in the basis of O000209. -/
example (n : ℕ) (F : Type*) [Field F] (x₀ y₀ : (FiliformLieAlgebrasM2 n F)) (i₀ : Fin n) :
    MvPolynomial.eval (Fin.append ((FiliformLieAlgebrasM2.basis n F).repr x₀) ((FiliformLieAlgebrasM2.basis n F).repr y₀))
      (additionInTheFiliformLieAlgebrasM2n n F i₀) = (FiliformLieAlgebrasM2.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 3`, for dimension 2 from the formula of O000209. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (additionInTheFiliformLieAlgebrasM2n 2 ℚ ⟨1, by decide⟩) = 4 := by
  simp [additionInTheFiliformLieAlgebrasM2n, basisAddition]
  norm_num

/-- The addition polynomials of M003468 give the coordinates of the sum in the basis of O000210. -/
example (k : ℕ) (F : Type*) [Field F] (x₀ y₀ : (FiliformLieAlgebrasM1 k F)) (i₀ : Fin (2 * k)) :
    MvPolynomial.eval (Fin.append ((FiliformLieAlgebrasM1.basis k F).repr x₀) ((FiliformLieAlgebrasM1.basis k F).repr y₀))
      (additionInTheFiliformLieAlgebrasM12k k F i₀) = (FiliformLieAlgebrasM1.basis k F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 5`, for dimension 4 from the formula of O000210. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (additionInTheFiliformLieAlgebrasM12k 2 ℚ ⟨1, by decide⟩) = 6 := by
  simp [additionInTheFiliformLieAlgebrasM12k, basisAddition]
  norm_num

/-- The addition polynomials of M003469 give the coordinates of the sum in the basis of O000211. -/
example (n : ℕ) (F : Type*) [Field F] (x₀ y₀ : (TruncatedPositiveWittAlgebras n F)) (i₀ : Fin n) :
    MvPolynomial.eval (Fin.append ((TruncatedPositiveWittAlgebras.basis n F).repr x₀) ((TruncatedPositiveWittAlgebras.basis n F).repr y₀))
      (additionInTheTruncatedPositiveWittAlgebras n F i₀) = (TruncatedPositiveWittAlgebras.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 3`, for dimension 2 from the formula of O000211. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (additionInTheTruncatedPositiveWittAlgebras 2 ℚ ⟨1, by decide⟩) = 4 := by
  simp [additionInTheTruncatedPositiveWittAlgebras, basisAddition]
  norm_num

/-- The addition polynomials of M003470 give the coordinates of the sum in the basis of O000212. -/
example (n : ℕ) (strict : Bool) (F : Type*) [Field F] (x₀ y₀ : (TriangularLieAlgebras n strict F)) (i₀ : Fin (TriangularLieAlgebras.dim n strict)) :
    MvPolynomial.eval (Fin.append ((TriangularLieAlgebras.basis n strict F).repr x₀) ((TriangularLieAlgebras.basis n strict F).repr y₀))
      (triangularLieAlgebraAddition n strict F i₀) = (TriangularLieAlgebras.basis n strict F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003471 give the coordinates of the sum in the basis of O000213. -/
example (n : ℕ) (F : Type*) [Field F] (t : List (ℕ × ℕ × ℕ × F)) (x₀ y₀ : (NilpotentLieAlgebrasLieAlgdb n F t)) (i₀ : Fin n) :
    MvPolynomial.eval (Fin.append ((NilpotentLieAlgebrasLieAlgdb.basis n F t).repr x₀) ((NilpotentLieAlgebrasLieAlgdb.basis n F t).repr y₀))
      (additionInAClassifiedNilpotentLieAlgebra n F t i₀) = (NilpotentLieAlgebrasLieAlgdb.basis n F t).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003472 give the coordinates of the sum in the basis of O000214. -/
example (m a : ℕ) (F : Type*) [Field F] [CharP F 2] (x₀ y₀ : (KaplanskyTypeFourLieAlgebras m a F)) (i₀ : Fin ((KaplanskyTypeFourLieAlgebras.gamma m a).length)) :
    MvPolynomial.eval (Fin.append ((KaplanskyTypeFourLieAlgebras.basis m a F).repr x₀) ((KaplanskyTypeFourLieAlgebras.basis m a F).repr y₀))
      (additionInTheKaplanskyTypeFourLieAlgebras m a F i₀) = (KaplanskyTypeFourLieAlgebras.basis m a F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003473 give the coordinates of the sum in the basis of O000215. -/
example (n p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] (x₀ y₀ : (JacobsonWittAlgebras n p F)) (i₀ : Fin (n * p ^ n)) :
    MvPolynomial.eval (Fin.append ((JacobsonWittAlgebras.basis n p F).repr x₀) ((JacobsonWittAlgebras.basis n p F).repr y₀))
      (jacobsonWittAlgebraAddition n p F i₀) = (JacobsonWittAlgebras.basis n p F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003474 give the coordinates of the sum in the basis of O000216. -/
example (p r : ℕ) [Fact p.Prime] {K : Type*} [Field K] [DecidableEq K] (e : K ≃ Fin (p ^ r)) (F : Type*) [Field F] [Algebra K F] (x₀ y₀ : (ZassenhausAlgebras p r e F)) (i₀ : Fin (p ^ r)) :
    MvPolynomial.eval (Fin.append ((ZassenhausAlgebras.basis p r e F).repr x₀) ((ZassenhausAlgebras.basis p r e F).repr y₀))
      (zassenhausAlgebraAddition p r e F i₀) = (ZassenhausAlgebras.basis p r e F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003475 give the coordinates of the sum in the basis of O000217. -/
example (m p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] (x₀ y₀ : (SymplecticBlockLieAlgebras m p F)) (i₀ : Fin (p ^ (2 * m) - 1)) :
    MvPolynomial.eval (Fin.append ((SymplecticBlockLieAlgebras.basis m p F).repr x₀) ((SymplecticBlockLieAlgebras.basis m p F).repr y₀))
      (symplecticBlockLieAlgebraAddition m p F i₀) = (SymplecticBlockLieAlgebras.basis m p F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003476 give the coordinates of the sum in the basis of O000218. -/
example (m n : ℕ) (F : Type*) [Field F] (x₀ y₀ : (GeneralLinearLieSuperalgebras m n F)) (i₀ : Fin ((m + n) ^ 2)) :
    MvPolynomial.eval (Fin.append ((GeneralLinearLieSuperalgebras.basis m n F).repr x₀) ((GeneralLinearLieSuperalgebras.basis m n F).repr y₀))
      (generalLinearLieSuperalgebraAddition m n F i₀) = (GeneralLinearLieSuperalgebras.basis m n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 17`, for dimension 16 from the formula of O000218. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (generalLinearLieSuperalgebraAddition 2 2 ℚ ⟨1, by decide⟩) = 18 := by
  simp [generalLinearLieSuperalgebraAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003477 give the coordinates of the sum in the basis of O000219. -/
example (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] (x₀ y₀ : (OrthosymplecticLieSuperalgebras n F)) (i₀ : Fin (n * (2 * n + 1) + 2 * n)) :
    MvPolynomial.eval (Fin.append ((OrthosymplecticLieSuperalgebras.basis n F).repr x₀) ((OrthosymplecticLieSuperalgebras.basis n F).repr y₀))
      (additionInTheOrthosymplecticLieSuperalgebrasOsp12n n F i₀) = (OrthosymplecticLieSuperalgebras.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003478 give the coordinates of the sum in the basis of O000220. -/
example (n : ℕ) (F : Type*) [Field F] (x₀ y₀ : (QueerLieSuperalgebras n F)) (i₀ : Fin (2 * n ^ 2)) :
    MvPolynomial.eval (Fin.append ((QueerLieSuperalgebras.basis n F).repr x₀) ((QueerLieSuperalgebras.basis n F).repr y₀))
      (queerLieSuperalgebraAddition n F i₀) = (QueerLieSuperalgebras.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 9`, for dimension 8 from the formula of O000220. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (queerLieSuperalgebraAddition 2 ℚ ⟨1, by decide⟩) = 10 := by
  simp [queerLieSuperalgebraAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003500 give the coordinates of the sum in the basis of O000242. -/
example (N : ℕ) (F : Type*) [Field F] (x₀ y₀ : (TruncatedFreePreLieAlgebras N F)) (i₀ : Fin ((TruncatedFreePreLieAlgebras.basisTrees N).length)) :
    MvPolynomial.eval (Fin.append ((TruncatedFreePreLieAlgebras.basis N F).repr x₀) ((TruncatedFreePreLieAlgebras.basis N F).repr y₀))
      (truncatedPreLieAddition N F i₀) = (TruncatedFreePreLieAlgebras.basis N F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003501 give the coordinates of the sum in the basis of O000243. -/
example (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] (x₀ y₀ : (DifferentiationNovikovAlgebras p F)) (i₀ : Fin p) :
    MvPolynomial.eval (Fin.append ((DifferentiationNovikovAlgebras.basis p F).repr x₀) ((DifferentiationNovikovAlgebras.basis p F).repr y₀))
      (differentiationNovikovAddition p F i₀) = (DifferentiationNovikovAlgebras.basis p F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003502 give the coordinates of the sum in the basis of O000244. -/
example (n : ℕ) (F : Type*) [Field F] (θ : F) (x₀ y₀ : (OneParametricFiliformLeibnizAlgebras n F θ)) (i₀ : Fin n) :
    MvPolynomial.eval (Fin.append ((OneParametricFiliformLeibnizAlgebras.basis n F θ).repr x₀) ((OneParametricFiliformLeibnizAlgebras.basis n F θ).repr y₀))
      (filiformLeibnizAddition n F θ i₀) = (OneParametricFiliformLeibnizAlgebras.basis n F θ).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003503 give the coordinates of the sum in the basis of O000245. -/
example (n : ℕ) (F : Type*) [Field F] (x₀ y₀ : (NullFiliformLeibnizAlgebras n F)) (i₀ : Fin n) :
    MvPolynomial.eval (Fin.append ((NullFiliformLeibnizAlgebras.basis n F).repr x₀) ((NullFiliformLeibnizAlgebras.basis n F).repr y₀))
      (nullFiliformLeibnizAddition n F i₀) = (NullFiliformLeibnizAlgebras.basis n F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 3`, for dimension 2 from the formula of O000245. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (nullFiliformLeibnizAddition 2 ℚ ⟨1, by decide⟩) = 4 := by
  simp [nullFiliformLeibnizAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003504 give the coordinates of the sum in the basis of O000246. -/
example (d : ℕ) (F : Type*) [Field F] (x₀ y₀ : (NullFiliformZinbielAlgebras d F)) (i₀ : Fin d) :
    MvPolynomial.eval (Fin.append ((NullFiliformZinbielAlgebras.basis d F).repr x₀) ((NullFiliformZinbielAlgebras.basis d F).repr y₀))
      (nullFiliformZinbielAddition d F i₀) = (NullFiliformZinbielAlgebras.basis d F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 3`, for dimension 2 from the formula of O000246. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (nullFiliformZinbielAddition 2 ℚ ⟨1, by decide⟩) = 4 := by
  simp [nullFiliformZinbielAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003505 give the coordinates of the sum in the basis of O000247. -/
example (F : Type*) [Field F] (α : F) (x₀ y₀ : (LeibnizAlgebrasL34 F α)) (i₀ : Fin 3) :
    MvPolynomial.eval (Fin.append ((LeibnizAlgebrasL34.basis F α).repr x₀) ((LeibnizAlgebrasL34.basis F α).repr y₀))
      (leibnizL34Addition F α i₀) = (LeibnizAlgebrasL34.basis F α).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003506 give the coordinates of the sum in the basis of O000248. -/
example (F : Type*) [Field F] (x₀ y₀ : (ZinbielAlgebraZ42 F)) (i₀ : Fin 4) :
    MvPolynomial.eval (Fin.append ((ZinbielAlgebraZ42.basis F).repr x₀) ((ZinbielAlgebraZ42.basis F).repr y₀))
      (zinbielZ42Addition F i₀) = (ZinbielAlgebraZ42.basis F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 5`, for dimension 4 from the formula of O000248. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (zinbielZ42Addition ℚ ⟨1, by decide⟩) = 6 := by
  simp [zinbielZ42Addition, basisAddition]
  norm_num

/-- The addition polynomials of M003507 give the coordinates of the sum in the basis of O000249. -/
example (F : Type*) [Field F] (x₀ y₀ : (ZinbielAlgebraZ43 F)) (i₀ : Fin 4) :
    MvPolynomial.eval (Fin.append ((ZinbielAlgebraZ43.basis F).repr x₀) ((ZinbielAlgebraZ43.basis F).repr y₀))
      (zinbielZ43Addition F i₀) = (ZinbielAlgebraZ43.basis F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 5`, for dimension 4 from the formula of O000249. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (zinbielZ43Addition ℚ ⟨1, by decide⟩) = 6 := by
  simp [zinbielZ43Addition, basisAddition]
  norm_num

/-- The addition polynomials of M003508 give the coordinates of the sum in the basis of O000250. -/
example (F : Type*) [Field F] (α : F) (x₀ y₀ : (ZinbielAlgebrasZ44 F α)) (i₀ : Fin 4) :
    MvPolynomial.eval (Fin.append ((ZinbielAlgebrasZ44.basis F α).repr x₀) ((ZinbielAlgebrasZ44.basis F α).repr y₀))
      (zinbielZ44Addition F α i₀) = (ZinbielAlgebrasZ44.basis F α).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003509 give the coordinates of the sum in the basis of O000251. -/
example (F : Type*) [Field F] (α : F) (x₀ y₀ : (ZinbielAlgebrasZ45 F α)) (i₀ : Fin 4) :
    MvPolynomial.eval (Fin.append ((ZinbielAlgebrasZ45.basis F α).repr x₀) ((ZinbielAlgebrasZ45.basis F α).repr y₀))
      (zinbielZ45Addition F α i₀) = (ZinbielAlgebrasZ45.basis F α).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003514 give the coordinates of the sum in the basis of O000256. -/
example (d : ℕ) (F : Type*) [Field F] (B : Matrix (Fin (d - 1)) (Fin (d - 1)) F) (x₀ y₀ : (TwoStepNilpotentAlgebrasOneDimensionalSquare d F B)) (i₀ : Fin d) :
    MvPolynomial.eval (Fin.append ((TwoStepNilpotentAlgebrasOneDimensionalSquare.basis d F B).repr x₀) ((TwoStepNilpotentAlgebrasOneDimensionalSquare.basis d F B).repr y₀))
      (twoStepNilpotentAddition d F B i₀) = (TwoStepNilpotentAlgebrasOneDimensionalSquare.basis d F B).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003539 give the coordinates of the sum in the basis of O000281. -/
example (A : Type*) [AddCommGroup A] [Fintype A] (φ : A ≃+ A) (F : Type*) [Field F] {N : ℕ} (e : A ≃ Fin N) (x₀ y₀ : (AlexanderQuandleAlgebras A φ F)) (i₀ : Fin N) :
    MvPolynomial.eval (Fin.append ((AlexanderQuandleAlgebras.basis A φ F e).repr x₀) ((AlexanderQuandleAlgebras.basis A φ F e).repr y₀))
      (alexanderQuandleAddition A φ F e i₀) = (AlexanderQuandleAlgebras.basis A φ F e).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003540 give the coordinates of the sum in the basis of O000282. -/
example (G : Type*) [Group G] [Fintype G] (F : Type*) [Field F] {N : ℕ} (e : G ≃ Fin N) (x₀ y₀ : (ConjugationQuandleAlgebras G F)) (i₀ : Fin N) :
    MvPolynomial.eval (Fin.append ((ConjugationQuandleAlgebras.basis G F e).repr x₀) ((ConjugationQuandleAlgebras.basis G F e).repr y₀))
      (conjugationQuandleAddition G F e i₀) = (ConjugationQuandleAlgebras.basis G F e).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

end Catalogue.Tests.AdditionsLeibnizNilpotent
