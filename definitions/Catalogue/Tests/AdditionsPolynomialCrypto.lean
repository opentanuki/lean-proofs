import Catalogue.NaturalMaps.AdditionsPolynomialCrypto

/-! Checks of the addition maps of the polynomial quotient algebras, finite fields, and the rings of cryptography against their records: the
polynomials, evaluated at the coordinates of two elements in the basis of the algebra, give the
coordinates of the sum, which is the definition in the records. -/

namespace Catalogue.Tests.AdditionsPolynomialCrypto

open Catalogue OpenTanuki MvPolynomial Module Polynomial Finset

/-- The addition polynomials of M003438 give the coordinates of the sum in the basis of O000110. -/
example (n : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (TruncatedPolynomialAlgebras n R)) (i₀ : Fin n) :
    MvPolynomial.eval (Fin.append ((TruncatedPolynomialAlgebras.basis n R).repr x₀) ((TruncatedPolynomialAlgebras.basis n R).repr y₀))
      (truncatedPolynomialAddition n R i₀) = (TruncatedPolynomialAlgebras.basis n R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- At the point whose coordinates are their own indices, coordinate one of the sum is
`x_1 + y_1 = 1 + 3`, for dimension 2 from the formula of O000110. -/
example : MvPolynomial.eval (fun i : Fin _ => ((i : ℕ) : ℚ)) (truncatedPolynomialAddition 2 ℚ ⟨1, by decide⟩) = 4 := by
  simp [truncatedPolynomialAddition, basisAddition]
  norm_num

/-- The addition polynomials of M003439 give the coordinates of the sum in the basis of O000111. -/
example (n : ℕ) [NeZero n] (R : Type*) [CommRing R] (c : Rˣ) (x₀ y₀ : (ConstacyclicConvolutionAlgebras n R c)) (i₀ : Fin n) :
    MvPolynomial.eval (Fin.append ((ConstacyclicConvolutionAlgebras.basis n R c).repr x₀) ((ConstacyclicConvolutionAlgebras.basis n R c).repr y₀))
      (constacyclicConvolutionAddition n R c i₀) = (ConstacyclicConvolutionAlgebras.basis n R c).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003440 give the coordinates of the sum in the basis of O000112. -/
example (r : ℕ) (n : Fin r → ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (MultivariateTruncatedPolynomialAlgebras r n R)) (i₀ : Fin (∏ i, n i)) :
    MvPolynomial.eval (Fin.append ((MultivariateTruncatedPolynomialAlgebras.basis r n R).repr x₀) ((MultivariateTruncatedPolynomialAlgebras.basis r n R).repr y₀))
      (multivariateTruncatedPolynomialAddition r n R i₀) = (MultivariateTruncatedPolynomialAlgebras.basis r n R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003441 give the coordinates of the sum in the basis of O000113. -/
example (r d : ℕ) (R : Type*) [CommRing R] (x₀ y₀ : (TotalDegreeTruncatedPolynomialAlgebras r d R)) (i₀ : Fin ((totalDegreeMonomials r d).length)) :
    MvPolynomial.eval (Fin.append ((TotalDegreeTruncatedPolynomialAlgebras.basis r d R).repr x₀) ((TotalDegreeTruncatedPolynomialAlgebras.basis r d R).repr y₀))
      (totalDegreeTruncatedPolynomialAddition r d R i₀) = (TotalDegreeTruncatedPolynomialAlgebras.basis r d R).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003442 give the coordinates of the sum in the basis of O000114. -/
example (r : ℕ) (K : Type*) [Field K] (I : Ideal (MvPolynomial (Fin r) K)) {d : ℕ} (b : Basis (Fin d) K (FiniteDimensionalPolynomialQuotients r K I)) (x₀ y₀ : FiniteDimensionalPolynomialQuotients r K I) (i₀ : Fin d) :
    MvPolynomial.eval (Fin.append (b.repr x₀) (b.repr y₀))
      (additionInFiniteDimensionalPolynomialQuotients r K I b i₀) = b.repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003446 give the coordinates of the sum in the basis of O000118. -/
example (n : ℕ) (K : Type*) [Field K] [Fintype K] (g : Polynomial K) (hdeg : g.degree ≤ n) (hcoeff : g.coeff n = 1) (x₀ y₀ : (FiniteFieldExtensions K g)) (i₀ : Fin n) :
    MvPolynomial.eval (Fin.append ((FiniteFieldExtensions.basis n K g hdeg hcoeff).repr x₀) ((FiniteFieldExtensions.basis n K g hdeg hcoeff).repr y₀))
      (finiteFieldAddition n K g hdeg hcoeff i₀) = (FiniteFieldExtensions.basis n K g hdeg hcoeff).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003447 give the coordinates of the sum in the basis of O000119. -/
example (r l : ℕ) (K : Type*) [Field K] (g : Polynomial K) (hdeg : g.degree ≤ r) (hcoeff : g.coeff r = 1) (x₀ y₀ : (TruncatedPolynomialAlgebrasOverFieldExtensions l K g)) (i₀ : Fin (l * r)) :
    MvPolynomial.eval (Fin.append ((TruncatedPolynomialAlgebrasOverFieldExtensions.basis r l K g hdeg hcoeff).repr x₀) ((TruncatedPolynomialAlgebrasOverFieldExtensions.basis r l K g hdeg hcoeff).repr y₀))
      (truncatedPolynomialAdditionOverFieldExtensions r l K g hdeg hcoeff i₀) = (TruncatedPolynomialAlgebrasOverFieldExtensions.basis r l K g hdeg hcoeff).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003456 give the coordinates of the sum in the basis of O000128. -/
example (d : ℕ) (R : Type*) [CommRing R] (c : Fin d → Fin d → Fin d → R) (x₀ y₀ : (AlgebrasWithStructureConstants d R c)) (i₀ : Fin d) :
    MvPolynomial.eval (Fin.append ((AlgebrasWithStructureConstants.basis d R c).repr x₀) ((AlgebrasWithStructureConstants.basis d R c).repr y₀))
      (additionWithGivenStructureConstants d R c i₀) = (AlgebrasWithStructureConstants.basis d R c).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003479 give the coordinates of the sum in the basis of O000221. -/
example (p N : ℕ) [Fact p.Prime] (T : Tensor N N N (ZMod p)) (hT : IsSemifieldTensor p N T) (x₀ y₀ : (FiniteSemifields p N T hT)) (i₀ : Fin N) :
    MvPolynomial.eval (Fin.append ((FiniteSemifields.basis p N T hT).repr x₀) ((FiniteSemifields.basis p N T hT).repr y₀))
      (finiteSemifieldAddition p N T hT i₀) = (FiniteSemifields.basis p N T hT).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003594 give the coordinates of the sum in the basis of O000376. -/
example (x₀ y₀ : AesColumnRing) (i₀ : Fin 32) :
    MvPolynomial.eval (Fin.append (AesColumnRing.basis.repr x₀) (AesColumnRing.basis.repr y₀))
      (aesColumnRingAddition  i₀) = AesColumnRing.basis.repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003595 give the coordinates of the sum in the basis of O000377. -/
example (x₀ y₀ : GhashField) (i₀ : Fin 128) :
    MvPolynomial.eval (Fin.append (GhashField.basis.repr x₀) (GhashField.basis.repr y₀))
      (ghashFieldAddition  i₀) = GhashField.basis.repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003596 give the coordinates of the sum in the basis of O000378. -/
example (n : ℕ) (g : Polynomial (ZMod 2)) (hdeg : g.degree ≤ n) (hcoeff : g.coeff n = 1) (x₀ y₀ : (BinaryExtensionFields g)) (i₀ : Fin n) :
    MvPolynomial.eval (Fin.append ((BinaryExtensionFields.basis n g hdeg hcoeff).repr x₀) ((BinaryExtensionFields.basis n g hdeg hcoeff).repr y₀))
      (binaryFieldAddition n g hdeg hcoeff i₀) = (BinaryExtensionFields.basis n g hdeg hcoeff).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003597 give the coordinates of the sum in the basis of O000379. -/
example (p : ℕ) (β : ZMod p) (x₀ y₀ : (PairingQuadraticExtensionFields p β)) (i₀ : Fin 2) :
    MvPolynomial.eval (Fin.append ((PairingQuadraticExtensionFields.basis p β).repr x₀) ((PairingQuadraticExtensionFields.basis p β).repr y₀))
      (fp2Addition p β i₀) = (PairingQuadraticExtensionFields.basis p β).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003598 give the coordinates of the sum in the basis of O000380. -/
example (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) (x₀ y₀ : (PairingSexticExtensionFields p β ξ)) (i₀ : Fin 6) :
    MvPolynomial.eval (Fin.append ((PairingSexticExtensionFields.basis p β ξ).repr x₀) ((PairingSexticExtensionFields.basis p β ξ).repr y₀))
      (fp6Addition p β ξ i₀) = (PairingSexticExtensionFields.basis p β ξ).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003599 give the coordinates of the sum in the basis of O000381. -/
example (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) (x₀ y₀ : (PairingDegree12ExtensionFields p β ξ)) (i₀ : Fin 12) :
    MvPolynomial.eval (Fin.append ((PairingDegree12ExtensionFields.basis p β ξ).repr x₀) ((PairingDegree12ExtensionFields.basis p β ξ).repr y₀))
      (fp12Addition p β ξ i₀) = (PairingDegree12ExtensionFields.basis p β ξ).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003600 give the coordinates of the sum in the basis of O000382. -/
example (x₀ y₀ : MlKemPolynomialRing) (i₀ : Fin 256) :
    MvPolynomial.eval (Fin.append (MlKemPolynomialRing.basis.repr x₀) (MlKemPolynomialRing.basis.repr y₀))
      (mlKemRingAddition  i₀) = MlKemPolynomialRing.basis.repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003601 give the coordinates of the sum in the basis of O000383. -/
example (x₀ y₀ : MlDsaPolynomialRing) (i₀ : Fin 256) :
    MvPolynomial.eval (Fin.append (MlDsaPolynomialRing.basis.repr x₀) (MlDsaPolynomialRing.basis.repr y₀))
      (mlDsaRingAddition  i₀) = MlDsaPolynomialRing.basis.repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003602 give the coordinates of the sum in the basis of O000384. -/
example (n q : ℕ) [NeZero n] (x₀ y₀ : (NtruConvolutionRings n q)) (i₀ : Fin n) :
    MvPolynomial.eval (Fin.append ((NtruConvolutionRings.basis n q).repr x₀) ((NtruConvolutionRings.basis n q).repr y₀))
      (ntruRingAddition n q i₀) = (NtruConvolutionRings.basis n q).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003604 give the coordinates of the sum in the basis of O000395. -/
example (n : ℕ) (R : Type*) [CommRing R] (f : Polynomial R) (hdeg : f.degree ≤ n) (hcoeff : f.coeff n = 1) (x₀ y₀ : (UnivariatePolynomialQuotients R f)) (i₀ : Fin n) :
    MvPolynomial.eval (Fin.append ((UnivariatePolynomialQuotients.basis n R f hdeg hcoeff).repr x₀) ((UnivariatePolynomialQuotients.basis n R f hdeg hcoeff).repr y₀))
      (additionModuloAMonicPolynomial n R f hdeg hcoeff i₀) = (UnivariatePolynomialQuotients.basis n R f hdeg hcoeff).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

end Catalogue.Tests.AdditionsPolynomialCrypto
