import Catalogue.AesField
import Catalogue.Support.PolynomialCrypto

/-! The AES column ring and its maps: O000376 (AES column ring), M001355 (AES column ring
multiplication), M001356 (AES MixColumns), and M001357 (AES InvMixColumns).

The ring is `F[x]/(x^4 + 1)` over the AES field `F := K[y]/(y^8 + y^4 + y^3 + y + 1)`, Mathlib's
`AdjoinRoot (X ^ 4 + 1)` over `AesField`, viewed as an algebra over the field `K` with two
elements. A column of bytes `s_0, s_1, s_2, s_3` is `∑ s_b x^b`, and the basis over `K` is
`y^a x^b`, ordered first by `b` and then by `a`, so that `y^a x^b` has index `8b + a`. -/

namespace Catalogue

open OpenTanuki Module

/-- The AES column ring `F[x]/(x^4 + 1)`, where `F` is the AES field, viewed over the field with
two elements. -/
abbrev AesColumnRing : Type :=
  AdjoinRoot (Polynomial.X ^ 4 + 1 : Polynomial AesField)

/-- The basis `1, x, x^2, x^3` of the AES column ring over the AES field. -/
noncomputable def AesColumnRing.columnBasis : Basis (Fin 4) AesField AesColumnRing :=
  monicQuotientBasis _ 4 (by compute_degree!) (by simp [Polynomial.coeff_one])

/-- The basis `y^a x^b` of the AES column ring over the field with two elements, ordered first by
`b` and then by `a`: the element `y^a x^b` has index `8b + a`. -/
noncomputable def AesColumnRing.basis : Basis (Fin 32) (ZMod 2) AesColumnRing :=
  towerBasis AesField.basis AesColumnRing.columnBasis

/-- The element of index `8b + a` of the basis over the field with two elements is `y^a x^b`. -/
theorem AesColumnRing.basis_apply (a : Fin 8) (b : Fin 4) :
    AesColumnRing.basis (finProdFinEquiv (b, a)) =
      AesField.basis a • AesColumnRing.columnBasis b :=
  towerBasis_apply AesField.basis AesColumnRing.columnBasis a b

/-- The coordinate of index `8b + a` is the bit `a` of the byte `b`. -/
theorem AesColumnRing.basis_repr (s : AesColumnRing) (a : Fin 8) (b : Fin 4) :
    AesColumnRing.basis.repr s (finProdFinEquiv (b, a)) =
      AesField.basis.repr (AesColumnRing.columnBasis.repr s b) a :=
  towerBasis_repr AesField.basis AesColumnRing.columnBasis s a b

/-- The column `∑ s_b x^b` of four bytes, where `s_b` is the AES field element of the byte with
binary digits those of `s b`. -/
noncomputable def AesColumnRing.ofBytes (s : Fin 4 → ℕ) : AesColumnRing :=
  AesColumnRing.columnBasis.equivFun.symm fun b => AesField.ofByte (s b)

/-- Multiplication in the AES column ring, the bilinear map `(s, t) ↦ st` over the field with two
elements, whose bytes are `r_k := ∑ i < 4, s_i • t_{(k - i) mod 4}` with `•` the product of the
AES field. -/
noncomputable def aesColumnRingMultiplication :
    AesColumnRing →ₗ[ZMod 2] AesColumnRing →ₗ[ZMod 2] AesColumnRing :=
  LinearMap.mul (ZMod 2) AesColumnRing

/-- AES MixColumns, multiplication by the fixed element
`a := {03}x^3 + {01}x^2 + {01}x + {02}` modulo `x^4 + 1`, a linear map over the field with two
elements; on the bytes of a column it is the circulant matrix with first row
`({02}, {03}, {01}, {01})`. -/
noncomputable def aesMixColumns : AesColumnRing →ₗ[ZMod 2] AesColumnRing :=
  LinearMap.mulLeft (ZMod 2) (AesColumnRing.ofBytes ![0x02, 0x01, 0x01, 0x03])

/-- AES InvMixColumns, multiplication by `a⁻¹ = {0b}x^3 + {0d}x^2 + {09}x + {0e}` modulo
`x^4 + 1`, a linear map over the field with two elements; on the bytes of a column it is the
circulant matrix with first row `({0e}, {0b}, {0d}, {09})`. -/
noncomputable def aesInverseMixColumns : AesColumnRing →ₗ[ZMod 2] AesColumnRing :=
  LinearMap.mulLeft (ZMod 2) (AesColumnRing.ofBytes ![0x0e, 0x09, 0x0d, 0x0b])

end Catalogue
