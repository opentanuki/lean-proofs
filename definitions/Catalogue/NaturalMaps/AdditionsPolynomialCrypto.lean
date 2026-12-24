import Catalogue.Support.NaturalMaps
import Catalogue.AesColumnRing
import Catalogue.AlgebrasWithStructureConstants
import Catalogue.BinaryExtensionFields
import Catalogue.ConstacyclicConvolutionAlgebras
import Catalogue.FiniteDimensionalPolynomialQuotients
import Catalogue.FiniteFieldExtensions
import Catalogue.FiniteSemifields
import Catalogue.GhashField
import Catalogue.MlDsaPolynomialRing
import Catalogue.MlKemPolynomialRing
import Catalogue.MultivariateTruncatedPolynomialAlgebras
import Catalogue.NtruConvolutionRings
import Catalogue.PairingDegree12ExtensionFields
import Catalogue.PairingQuadraticExtensionFields
import Catalogue.PairingSexticExtensionFields
import Catalogue.TotalDegreeTruncatedPolynomialAlgebras
import Catalogue.TruncatedPolynomialAlgebras
import Catalogue.TruncatedPolynomialAlgebrasOverFieldExtensions
import Catalogue.UnivariatePolynomialQuotients

/-! Lean definitions of the addition maps of the polynomial quotient algebras, finite fields, and the rings of cryptography: M003438 (Truncated polynomial addition), M003439 (Constacyclic convolution addition), M003440 (Multivariate truncated polynomial addition), M003441 (Total-degree truncated polynomial addition), M003442 (Addition in finite-dimensional polynomial quotients), M003446 (Finite field addition), M003447 (Truncated polynomial addition over field extensions), M003456 (Addition with given structure constants), M003479 (Finite semifield addition), M003594 (AES column ring addition), M003595 (GHASH field addition), M003596 (Binary field addition), M003597 (Fp² addition), M003598 (Fp⁶ addition), M003599 (Fp¹² addition), M003600 (ML-KEM ring addition), M003601 (ML-DSA ring addition), M003602 (NTRU ring addition), M003604 (Addition modulo a monic polynomial). Each map is the polynomial
map `(x, y) ↦ x + y` in the coordinates of the basis of its algebra. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Polynomial Finset

/-- Truncated polynomial addition (M003438), `(x, y) ↦ x + y` in the truncated polynomial algebras (O000110):
output coordinate `k` is `x_k + y_k` in the basis `TruncatedPolynomialAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def truncatedPolynomialAddition (n : ℕ) (R : Type*) [CommRing R] :
    Fin n → MvPolynomial (Fin (n + n)) R :=
  basisAddition (TruncatedPolynomialAlgebras.basis n R)

/-- Constacyclic convolution addition (M003439), `(x, y) ↦ x + y` in the constacyclic convolution algebras (O000111):
output coordinate `k` is `x_k + y_k` in the basis `ConstacyclicConvolutionAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def constacyclicConvolutionAddition (n : ℕ) [NeZero n] (R : Type*) [CommRing R] (c : Rˣ) :
    Fin n → MvPolynomial (Fin (n + n)) R :=
  basisAddition (ConstacyclicConvolutionAlgebras.basis n R c)

/-- Multivariate truncated polynomial addition (M003440), `(x, y) ↦ x + y` in the multivariate truncated polynomial algebras (O000112):
output coordinate `k` is `x_k + y_k` in the basis `MultivariateTruncatedPolynomialAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def multivariateTruncatedPolynomialAddition (r : ℕ) (n : Fin r → ℕ) (R : Type*) [CommRing R] :
    Fin (∏ i, n i) → MvPolynomial (Fin ((∏ i, n i) + (∏ i, n i))) R :=
  basisAddition (MultivariateTruncatedPolynomialAlgebras.basis r n R)

/-- Total-degree truncated polynomial addition (M003441), `(x, y) ↦ x + y` in the total-degree truncated polynomial algebras (O000113):
output coordinate `k` is `x_k + y_k` in the basis `TotalDegreeTruncatedPolynomialAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def totalDegreeTruncatedPolynomialAddition (r d : ℕ) (R : Type*) [CommRing R] :
    Fin ((totalDegreeMonomials r d).length) → MvPolynomial (Fin (((totalDegreeMonomials r d).length) + ((totalDegreeMonomials r d).length))) R :=
  basisAddition (TotalDegreeTruncatedPolynomialAlgebras.basis r d R)

/-- Addition in finite-dimensional polynomial quotients (M003442), `(x, y) ↦ x + y` in the finite-dimensional quotients of polynomial rings (O000114):
output coordinate `k` is `x_k + y_k` in the basis `b`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInFiniteDimensionalPolynomialQuotients (r : ℕ) (K : Type*) [Field K] (I : Ideal (MvPolynomial (Fin r) K)) {d : ℕ} (b : Basis (Fin d) K (FiniteDimensionalPolynomialQuotients r K I)) :
    Fin d → MvPolynomial (Fin (d + d)) K :=
  basisAddition b

/-- Finite field addition (M003446), `(x, y) ↦ x + y` in the finite field extensions (O000118):
output coordinate `k` is `x_k + y_k` in the basis `FiniteFieldExtensions.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def finiteFieldAddition (n : ℕ) (K : Type*) [Field K] [Fintype K] (g : Polynomial K) (hdeg : g.degree ≤ n) (hcoeff : g.coeff n = 1) :
    Fin n → MvPolynomial (Fin (n + n)) K :=
  basisAddition (FiniteFieldExtensions.basis n K g hdeg hcoeff)

/-- Truncated polynomial addition over field extensions (M003447), `(x, y) ↦ x + y` in the truncated polynomial algebras over field extensions (O000119):
output coordinate `k` is `x_k + y_k` in the basis `TruncatedPolynomialAlgebrasOverFieldExtensions.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def truncatedPolynomialAdditionOverFieldExtensions (r l : ℕ) (K : Type*) [Field K] (g : Polynomial K) (hdeg : g.degree ≤ r) (hcoeff : g.coeff r = 1) :
    Fin (l * r) → MvPolynomial (Fin ((l * r) + (l * r))) K :=
  basisAddition (TruncatedPolynomialAlgebrasOverFieldExtensions.basis r l K g hdeg hcoeff)

/-- Addition with given structure constants (M003456), `(x, y) ↦ x + y` in the algebras with given structure constants (O000128):
output coordinate `k` is `x_k + y_k` in the basis `AlgebrasWithStructureConstants.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionWithGivenStructureConstants (d : ℕ) (R : Type*) [CommRing R] (c : Fin d → Fin d → Fin d → R) :
    Fin d → MvPolynomial (Fin (d + d)) R :=
  basisAddition (AlgebrasWithStructureConstants.basis d R c)

/-- Finite semifield addition (M003479), `(x, y) ↦ x + y` in the nonfield finite semifields of small order (O000221):
output coordinate `k` is `x_k + y_k` in the basis `FiniteSemifields.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def finiteSemifieldAddition (p N : ℕ) [Fact p.Prime] (T : Tensor N N N (ZMod p)) (hT : IsSemifieldTensor p N T) :
    Fin N → MvPolynomial (Fin (N + N)) (ZMod p) :=
  basisAddition (FiniteSemifields.basis p N T hT)

/-- AES column ring addition (M003594), `(x, y) ↦ x + y` in the AES column ring (O000376):
output coordinate `k` is `x_k + y_k` in the basis `AesColumnRing.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def aesColumnRingAddition  :
    Fin 32 → MvPolynomial (Fin (32 + 32)) (ZMod 2) :=
  basisAddition AesColumnRing.basis

/-- GHASH field addition (M003595), `(x, y) ↦ x + y` in the GHASH field (O000377):
output coordinate `k` is `x_k + y_k` in the basis `GhashField.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def ghashFieldAddition  :
    Fin 128 → MvPolynomial (Fin (128 + 128)) (ZMod 2) :=
  basisAddition GhashField.basis

/-- Binary field addition (M003596), `(x, y) ↦ x + y` in the binary extension fields (O000378):
output coordinate `k` is `x_k + y_k` in the basis `BinaryExtensionFields.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def binaryFieldAddition (n : ℕ) (g : Polynomial (ZMod 2)) (hdeg : g.degree ≤ n) (hcoeff : g.coeff n = 1) :
    Fin n → MvPolynomial (Fin (n + n)) (ZMod 2) :=
  basisAddition (BinaryExtensionFields.basis n g hdeg hcoeff)

/-- Fp² addition (M003597), `(x, y) ↦ x + y` in the quadratic extension fields for pairings (O000379):
output coordinate `k` is `x_k + y_k` in the basis `PairingQuadraticExtensionFields.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def fp2Addition (p : ℕ) (β : ZMod p) :
    Fin 2 → MvPolynomial (Fin (2 + 2)) (ZMod p) :=
  basisAddition (PairingQuadraticExtensionFields.basis p β)

/-- Fp⁶ addition (M003598), `(x, y) ↦ x + y` in the sextic extension fields for pairings (O000380):
output coordinate `k` is `x_k + y_k` in the basis `PairingSexticExtensionFields.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def fp6Addition (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    Fin 6 → MvPolynomial (Fin (6 + 6)) (ZMod p) :=
  basisAddition (PairingSexticExtensionFields.basis p β ξ)

/-- Fp¹² addition (M003599), `(x, y) ↦ x + y` in the degree-12 extension fields for pairings (O000381):
output coordinate `k` is `x_k + y_k` in the basis `PairingDegree12ExtensionFields.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def fp12Addition (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    Fin 12 → MvPolynomial (Fin (12 + 12)) (ZMod p) :=
  basisAddition (PairingDegree12ExtensionFields.basis p β ξ)

/-- ML-KEM ring addition (M003600), `(x, y) ↦ x + y` in the ML-KEM polynomial ring (O000382):
output coordinate `k` is `x_k + y_k` in the basis `MlKemPolynomialRing.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def mlKemRingAddition  :
    Fin 256 → MvPolynomial (Fin (256 + 256)) (ZMod 3329) :=
  basisAddition MlKemPolynomialRing.basis

/-- ML-DSA ring addition (M003601), `(x, y) ↦ x + y` in the ML-DSA polynomial ring (O000383):
output coordinate `k` is `x_k + y_k` in the basis `MlDsaPolynomialRing.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def mlDsaRingAddition  :
    Fin 256 → MvPolynomial (Fin (256 + 256)) (ZMod 8380417) :=
  basisAddition MlDsaPolynomialRing.basis

/-- NTRU ring addition (M003602), `(x, y) ↦ x + y` in the NTRU convolution rings (O000384):
output coordinate `k` is `x_k + y_k` in the basis `NtruConvolutionRings.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def ntruRingAddition (n q : ℕ) [NeZero n] :
    Fin n → MvPolynomial (Fin (n + n)) (ZMod q) :=
  basisAddition (NtruConvolutionRings.basis n q)

/-- Addition modulo a monic polynomial (M003604), `(x, y) ↦ x + y` in the univariate polynomial quotient algebras (O000395):
output coordinate `k` is `x_k + y_k` in the basis `UnivariatePolynomialQuotients.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionModuloAMonicPolynomial (n : ℕ) (R : Type*) [CommRing R] (f : Polynomial R) (hdeg : f.degree ≤ n) (hcoeff : f.coeff n = 1) :
    Fin n → MvPolynomial (Fin (n + n)) R :=
  basisAddition (UnivariatePolynomialQuotients.basis n R f hdeg hcoeff)

end Catalogue
