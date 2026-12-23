import Catalogue.Support.PolynomialCrypto
import Mathlib.Algebra.Field.ZMod
import OpenTanuki.Standard.Convolution

/-! The binary extension fields `K[y]/(g)` and their maps: O000378 (Binary extension fields),
M001361 (Binary field multiplication), M001362 (Binary field squaring), M001363 (Binary field
inverse), M001364 (Binary field trace), and M001365 (Carry-less multiplication).

The field is Mathlib's `AdjoinRoot g` over the field `K` with two elements, for a monic
polynomial `g` of degree `n`, given by `g.degree ≤ n` and `g.coeff n = 1`, with the basis
`1, y, …, y^(n - 1)`; the string of bits `a_{n-1} ⋯ a_1 a_0` stands for `∑ a_i y^i`. The record
asks for an irreducible `g`; the definitions do not use irreducibility and agree with the record
when `g` is irreducible. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The binary field `K[y]/(g)` over the field `K` with two elements, the field with `2^n`
elements when `g` is irreducible of degree `n`. -/
abbrev BinaryExtensionFields (g : Polynomial (ZMod 2)) : Type :=
  AdjoinRoot g

/-- The basis `1, y, …, y^(n - 1)` of `K[y]/(g)` for a monic `g` of degree `n`, given by
`g.degree ≤ n` and `g.coeff n = 1`. -/
noncomputable def BinaryExtensionFields.basis (n : ℕ) (g : Polynomial (ZMod 2))
    (hdeg : g.degree ≤ n) (hcoeff : g.coeff n = 1) :
    Basis (Fin n) (ZMod 2) (BinaryExtensionFields g) :=
  monicQuotientBasis g n hdeg hcoeff

/-- Binary field multiplication, the bilinear map `(a, b) ↦ ab`, the remainder on division by
`g` of the carry-less product of the bit strings. -/
noncomputable def binaryFieldMultiplication (g : Polynomial (ZMod 2)) :
    BinaryExtensionFields g →ₗ[ZMod 2] BinaryExtensionFields g →ₗ[ZMod 2]
      BinaryExtensionFields g :=
  LinearMap.mul (ZMod 2) (BinaryExtensionFields g)

/-- Binary field squaring `a ↦ a^2`: the coordinates of `a^2` in the basis `1, y, …, y^(n - 1)`
as polynomials in the bits of `a`. -/
noncomputable def binaryFieldSquaring (n : ℕ) (g : Polynomial (ZMod 2)) (hdeg : g.degree ≤ n)
    (hcoeff : g.coeff n = 1) : Fin n → MvPolynomial (Fin n) (ZMod 2) :=
  diagonalPolynomial (BinaryExtensionFields.basis n g hdeg hcoeff)
    (BinaryExtensionFields.basis n g hdeg hcoeff) (LinearMap.mul (ZMod 2) (BinaryExtensionFields g))

/-- The binary field inverse `a ↦ a⁻¹`, as rational functions of the bits of `a`: the coordinates
of the inverse of the generic element, `adj(M_a) e_0 / det(M_a)` with `M_a` the matrix of
multiplication by `a`. At a nonzero `a` of the field it takes the value `N(a)⁻¹ a^(2^n - 2)` of
the record, where `N(a) = 1`. -/
noncomputable def binaryFieldInverse (n : ℕ) (g : Polynomial (ZMod 2)) (hdeg : g.degree ≤ n)
    (hcoeff : g.coeff n = 1) : Fin n → StraightLine.Division.RatFun n (ZMod 2) :=
  inverseRational (BinaryExtensionFields.basis n g hdeg hcoeff)

/-- The binary field trace `Tr(a) := tr(M_a)`, the trace of the matrix of multiplication by `a`
in the basis `1, y, …, y^(n - 1)`, as a linear map to `K`; it is `∑ i < n, a_i Tr(y^i)`, and for
irreducible `g` it equals `a + a^2 + a^4 + ⋯ + a^(2^(n-1))`. -/
noncomputable def binaryFieldTrace (n : ℕ) (g : Polynomial (ZMod 2)) (hdeg : g.degree ≤ n)
    (hcoeff : g.coeff n = 1) : BinaryExtensionFields g →ₗ[ZMod 2] (Fin 1 → ZMod 2) :=
  traceForm (BinaryExtensionFields.basis n g hdeg hcoeff)

/-- Carry-less multiplication of two words of `w` bits, the bilinear map whose output bit `k`,
for `0 ≤ k ≤ 2w - 2`, is `z_k := ∑ i + j = k, u_i v_j` over the field with two elements: the
product of polynomials of `Tensor.polyMul w w`, with `w + w - 1 = 2w - 1` output bits. -/
noncomputable def carryLessMultiplication (w : ℕ) :
    (Fin w → ZMod 2) →ₗ[ZMod 2] (Fin w → ZMod 2) →ₗ[ZMod 2] (Fin (w + w - 1) → ZMod 2) :=
  tensorBilin (Tensor.polyMul w w)

end Catalogue
