import Catalogue.Maps.MdsMatrixMultiplication
import Catalogue.Tests.AesColumnRing

/-! Checks of MDS matrix multiplication against the record M001401, with the MixColumns matrix of
AES over the AES field (`k = 4`, `e = 8`), the circulant matrix with first row
`({02}, {03}, {01}, {01})`, which is maximum distance separable: on the column
`{d4}{bf}{5d}{30}` of the example of FIPS 197 (Appendix B) it gives `{04}{66}{81}{e5}`. Byte
products are checked by computing with the bits of natural numbers. -/

namespace Catalogue.Tests.MdsMatrixMultiplication

open Catalogue Module Catalogue.Tests.AesColumnRing

/-- The MixColumns matrix over the AES field. -/
noncomputable def mix : Matrix (Fin 4) (Fin 4) AesField :=
  Matrix.of fun i j => AesField.ofByte (![0x02, 0x03, 0x01, 0x01] (j - i))

/-- The bits of four bytes, bit `t` of byte `j` at index `8j + t`. -/
def bytesBits (s : Fin 4 → ℕ) (o : Fin (4 * 8)) : ZMod 2 :=
  if (s (finProdFinEquiv.symm o).1).testBit (finProdFinEquiv.symm o).2 then 1 else 0

theorem hdeg : (Polynomial.X ^ 8 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X + 1 :
    Polynomial (ZMod 2)).degree ≤ 8 := by
  compute_degree!

theorem hcoeff : (Polynomial.X ^ 8 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X + 1 :
    Polynomial (ZMod 2)).coeff 8 = 1 := by
  simp [Polynomial.coeff_X, Polynomial.coeff_one]

example : mdsMatrixMultiplication 4 8 _ hdeg hcoeff mix (bytesBits ![0xd4, 0xbf, 0x5d, 0x30]) =
    bytesBits ![0x04, 0x66, 0x81, 0xe5] := by
  have helem : ∀ j : Fin 4, (monicQuotientBasis _ 8 hdeg hcoeff).equivFun.symm
      (LinearMap.funLeft (ZMod 2) (ZMod 2) (fun t => finProdFinEquiv (j, t))
        (bytesBits ![0xd4, 0xbf, 0x5d, 0x30])) =
      AesField.ofByte (![0xd4, 0xbf, 0x5d, 0x30] j) := fun j => by
    rw [show LinearMap.funLeft (ZMod 2) (ZMod 2) (fun t => finProdFinEquiv (j, t))
        (bytesBits ![0xd4, 0xbf, 0x5d, 0x30]) =
        fun t => bytesBits ![0xd4, 0xbf, 0x5d, 0x30] (finProdFinEquiv (j, t)) from rfl]
    simp only [bytesBits, Equiv.symm_apply_apply]
    rfl
  have hrepr : ∀ (N : ℕ) (t : Fin 8), (monicQuotientBasis _ 8 hdeg hcoeff).coord t
      (AesField.ofByte N) = if N.testBit t then 1 else 0 := fun N t => by
    rw [Basis.coord_apply, AesField.ofByte, ← Basis.equivFun_apply]
    exact congrFun (LinearEquiv.apply_symm_apply _ _) t
  funext o
  obtain ⟨⟨i, t⟩, rfl⟩ := (finProdFinEquiv : Fin 4 × Fin 8 ≃ Fin (4 * 8)).surjective o
  simp only [mdsMatrixMultiplication, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.mulLeft_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
    Equiv.symm_apply_apply]
  simp only [Fin.sum_univ_four, mix, Matrix.of_apply, helem]
  rw [ofByte_eq _ (by fin_cases i <;> decide), ofByte_eq _ (by fin_cases i <;> decide),
    ofByte_eq _ (by fin_cases i <;> decide), ofByte_eq _ (by fin_cases i <;> decide),
    ofByte_eq _ (by fin_cases i <;> decide), ofByte_eq _ (by fin_cases i <;> decide),
    ofByte_eq _ (by fin_cases i <;> decide), ofByte_eq _ (by fin_cases i <;> decide),
    bytes_mul _ _ (by fin_cases i <;> decide),
    bytes_mul _ _ (by fin_cases i <;> decide), bytes_mul _ _ (by fin_cases i <;> decide),
    bytes_mul _ _ (by fin_cases i <;> decide), ← bitsEval_xor y two_eq_zero,
    ← bitsEval_xor y two_eq_zero, ← bitsEval_xor y two_eq_zero, ← ofByte_eq _ (by
      fin_cases i <;> decide +kernel), hrepr]
  simp only [bytesBits, Equiv.symm_apply_apply]
  revert i t
  decide +kernel

end Catalogue.Tests.MdsMatrixMultiplication
