import Catalogue.Support.PolynomialCrypto
import Catalogue.AesField
import Catalogue.BinaryExtensionFields
import Catalogue.GhashField
import Catalogue.PairingDegree12ExtensionFields
import Catalogue.PairingQuadraticExtensionFields
import Catalogue.PairingSexticExtensionFields

/-! Lean definitions of the norms and traces over the prime field of the AES, GHASH, binary, and pairing
fields: M003650, M003651, M003652, M003653, M003654, M003655, M003656, M003657, M003658, M003659. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Polynomial Finset

/-- AES field norm (M003650): the norm of the AES field (O000375) over its prime field, the
determinant of the matrix of multiplication by the generic element, as a polynomial in its
coordinates. -/
noncomputable def aesFieldNorm  :
    Fin 1 → MvPolynomial (Fin 8) (ZMod 2) :=
  normPolynomial AesField.basis

/-- AES field trace (M003651): the trace of the AES field (O000375) over its prime field, the trace of
the matrix of multiplication, as a linear map with one output coordinate. -/
noncomputable def aesFieldTrace  :
    AesField →ₗ[(ZMod 2)] (Fin 1 → (ZMod 2)) :=
  traceForm AesField.basis

/-- GHASH field norm (M003652): the norm of the GHASH field (O000377) over its prime field, the
determinant of the matrix of multiplication by the generic element, as a polynomial in its
coordinates. -/
noncomputable def ghashFieldNorm  :
    Fin 1 → MvPolynomial (Fin 128) (ZMod 2) :=
  normPolynomial GhashField.basis

/-- GHASH field trace (M003653): the trace of the GHASH field (O000377) over its prime field, the trace of
the matrix of multiplication, as a linear map with one output coordinate. -/
noncomputable def ghashFieldTrace  :
    GhashField →ₗ[(ZMod 2)] (Fin 1 → (ZMod 2)) :=
  traceForm GhashField.basis

/-- Binary field norm (M003654): the norm of the binary extension fields (O000378) over its prime field, the
determinant of the matrix of multiplication by the generic element, as a polynomial in its
coordinates. -/
noncomputable def binaryFieldNorm (n : ℕ) (g : Polynomial (ZMod 2)) (hdeg : g.degree ≤ n) (hcoeff : g.coeff n = 1) :
    Fin 1 → MvPolynomial (Fin n) (ZMod 2) :=
  normPolynomial (BinaryExtensionFields.basis n g hdeg hcoeff)

/-- Fp² trace (M003655): the trace of the quadratic extension fields for pairings (O000379) over its prime field, the trace of
the matrix of multiplication, as a linear map with one output coordinate. -/
noncomputable def fp2Trace (p : ℕ) (β : ZMod p) :
    (PairingQuadraticExtensionFields p β) →ₗ[(ZMod p)] (Fin 1 → (ZMod p)) :=
  traceForm (PairingQuadraticExtensionFields.basis p β)

/-- Fp⁶ norm (M003656): the norm of the sextic extension fields for pairings (O000380) over its prime field, the
determinant of the matrix of multiplication by the generic element, as a polynomial in its
coordinates. -/
noncomputable def fp6Norm (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    Fin 1 → MvPolynomial (Fin 6) (ZMod p) :=
  normPolynomial (PairingSexticExtensionFields.basis p β ξ)

/-- Fp⁶ trace (M003657): the trace of the sextic extension fields for pairings (O000380) over its prime field, the trace of
the matrix of multiplication, as a linear map with one output coordinate. -/
noncomputable def fp6Trace (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    (PairingSexticExtensionFields p β ξ) →ₗ[(ZMod p)] (Fin 1 → (ZMod p)) :=
  traceForm (PairingSexticExtensionFields.basis p β ξ)

/-- Fp¹² norm (M003658): the norm of the degree-12 extension fields for pairings (O000381) over its prime field, the
determinant of the matrix of multiplication by the generic element, as a polynomial in its
coordinates. -/
noncomputable def fp12Norm (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    Fin 1 → MvPolynomial (Fin 12) (ZMod p) :=
  normPolynomial (PairingDegree12ExtensionFields.basis p β ξ)

/-- Fp¹² trace (M003659): the trace of the degree-12 extension fields for pairings (O000381) over its prime field, the trace of
the matrix of multiplication, as a linear map with one output coordinate. -/
noncomputable def fp12Trace (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    (PairingDegree12ExtensionFields p β ξ) →ₗ[(ZMod p)] (Fin 1 → (ZMod p)) :=
  traceForm (PairingDegree12ExtensionFields.basis p β ξ)

end Catalogue
