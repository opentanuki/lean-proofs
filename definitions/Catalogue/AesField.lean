import Catalogue.Basic
import Mathlib.Algebra.Field.ZMod

/-! The AES field and its maps: O000375 (AES field), M001350 (AES field multiplication), M001351
(AES field squaring), M001352 (AES field inverse), M001353 (AES S-box), and M001354 (AES inverse
S-box).

The AES field is the quotient `K[y]/(m)` of the polynomial ring over the field `K` with two
elements by `m := y^8 + y^4 + y^3 + y + 1`, Mathlib's `AdjoinRoot`, with the basis
`1, y, …, y^7`. The byte with bits `b_7 ⋯ b_0` is the element `∑ b_i y^i`. The S-boxes are the
functions on the field that their records define pointwise. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The AES field `K[y]/(m)`, where `K` is the field with two elements and
`m := y^8 + y^4 + y^3 + y + 1`. -/
abbrev AesField : Type :=
  AdjoinRoot (Polynomial.X ^ 8 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X + 1 :
    Polynomial (ZMod 2))

/-- The basis `1, y, …, y^7` of the AES field. -/
noncomputable def AesField.basis : Basis (Fin 8) (ZMod 2) AesField :=
  monicQuotientBasis _ 8 (by compute_degree!) (by simp [Polynomial.coeff_X, Polynomial.coeff_one])

/-- The element `∑ b_i y^i` of the AES field for the byte with bits `b_7 ⋯ b_0`, the binary
digits of `b`. -/
noncomputable def AesField.ofByte (b : ℕ) : AesField :=
  AesField.basis.equivFun.symm fun i => if b.testBit i then 1 else 0

/-- Multiplication in the AES field, the bilinear map `(a, b) ↦ ab`. -/
noncomputable def aesFieldMultiplication : AesField →ₗ[ZMod 2] AesField →ₗ[ZMod 2] AesField :=
  LinearMap.mul (ZMod 2) AesField

/-- Squaring in the AES field `a ↦ a^2 := aa`: the coordinates of `a^2` in the basis
`1, y, …, y^7` as polynomials in the bits of `a`. -/
noncomputable def aesFieldSquaring : Fin 8 → MvPolynomial (Fin 8) (ZMod 2) :=
  diagonalPolynomial AesField.basis AesField.basis (LinearMap.mul (ZMod 2) AesField)

/-- The inverse in the AES field `a ↦ a⁻¹`, as rational functions of the bits of `a`: the
coordinates of the inverse of the generic element. -/
noncomputable def aesFieldInverse : Fin 8 → StraightLine.Division.RatFun 8 (ZMod 2) :=
  inverseRational AesField.basis

/-- The AES S-box. For `b̃ := b^254`, the inverse of `b` when `b ≠ 0` and `0` when `b = 0`, output
bit `i` is `b̃_i + b̃_{i+4} + b̃_{i+5} + b̃_{i+6} + b̃_{i+7} + c_i` with indices modulo 8, where
`c_i` are the bits of the byte `{63}`. -/
noncomputable def aesSBox : AesField → AesField :=
  fun b =>
    let t := AesField.basis.repr (b ^ 254)
    let c := AesField.basis.repr (AesField.ofByte 0x63)
    AesField.basis.equivFun.symm fun i => t i + t (i + 4) + t (i + 5) + t (i + 6) + t (i + 7) + c i

/-- The AES inverse S-box. With indices modulo 8 and `d_i` the bits of the byte `{05}`, let
`b̃_i := b_{i+2} + b_{i+5} + b_{i+7} + d_i`; the output is `b̃^254`, the inverse of `b̃` when
`b̃ ≠ 0` and `0` otherwise. -/
noncomputable def aesInverseSBox : AesField → AesField :=
  fun b =>
    let s := AesField.basis.repr b
    let d := AesField.basis.repr (AesField.ofByte 0x05)
    (AesField.basis.equivFun.symm fun i => s (i + 2) + s (i + 5) + s (i + 7) + d i) ^ 254

end Catalogue
