import Catalogue.TotalDegreeTruncatedPolynomialAlgebras
import Catalogue.Properties.TotalDegreeTruncatedPolynomialAlgebras
import Catalogue.RankHelpers.TotalDegreeTruncatedPolynomialAlgebras
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Catalogue.IntegerCertificate
import Mathlib.Analysis.Complex.Basic

/-! Over the complex numbers, multiplication in `ℂ[x_1, …, x_4]/𝔪²`, where `𝔪` is the ideal generated
by the variables, has tensor rank `9`. The algebra is local of dimension `5`, so the Alder–Strassen
bound gives at least `2 · 5 - 1`. Conversely, with `u = u_0 + ∑ u_i x_i` and `v = v_0 + ∑ v_i x_i`,
the product has the coefficients `u_0 v_0` and `u_0 v_i + u_i v_0 = (u_0 + u_i)(v_0 + v_i) - u_0 v_0 - u_i v_i`,
which use the 9 products `u_0 v_0`, `(u_0 + u_i)(v_0 + v_i)` and `u_i v_i`. -/

namespace TotalDegreeTruncatedPolynomialAlgebras.R004053
open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- The left factors of the decomposition. -/
def leftZ : Fin 9 → Fin (totalDegreeMonomials 4 1).length → ℤ :=
  ![![1, 0, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 0, 1, 0, 0], ![1, 0, 0, 1, 0], ![1, 0, 0, 0, 1], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]

/-- The right factors of the decomposition. -/
def rightZ : Fin 9 → Fin (totalDegreeMonomials 4 1).length → ℤ :=
  ![![1, 0, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 0, 1, 0, 0], ![1, 0, 0, 1, 0], ![1, 0, 0, 0, 1], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]

/-- The output factors of the decomposition. -/
def outZ : Fin 9 → Fin (totalDegreeMonomials 4 1).length → ℤ :=
  ![![1, -1, -1, -1, -1], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1], ![0, -1, 0, 0, 0], ![0, 0, -1, 0, 0], ![0, 0, 0, -1, 0], ![0, 0, 0, 0, -1]]

/-- The structure constants over any commutative ring are the images of the integer ones. -/
theorem tensor_cast (R : Type*) [CommRing R] (a b c : Fin (totalDegreeMonomials 4 1).length) :
    TotalDegreeTruncatedPolynomialAlgebras.tensor 4 1 R a b c =
      ((TotalDegreeTruncatedPolynomialAlgebras.tensor 4 1 ℤ a b c : ℤ) : R) := by
  simp only [TotalDegreeTruncatedPolynomialAlgebras.tensor]
  split_ifs <;> simp

/-- The Alder–Strassen bound for the local algebra of dimension `5`. -/
theorem lower : 9 ≤ bilinearRank (totalDegreeTruncatedPolynomialMultiplication 4 1 ℂ) := by
  let := Algebra.ofModule (R := ℂ) (A := TotalDegreeTruncatedPolynomialAlgebras 4 1 ℂ)
    smul_mul_assoc mul_smul_comm
  have : IsLocalRing (TotalDegreeTruncatedPolynomialAlgebras 4 1 ℂ) :=
    TotalDegreeTruncatedPolynomialAlgebras.isLocal 4 1 ℂ
  have h := algebraRank_alderStrassen_local ℂ (TotalDegreeTruncatedPolynomialAlgebras 4 1 ℂ)
  have hdim : finrank ℂ (TotalDegreeTruncatedPolynomialAlgebras 4 1 ℂ) = 5 := by
    rw [finrank_eq_of_basis (TotalDegreeTruncatedPolynomialAlgebras.basis 4 1 ℂ)]
    exact (length_totalDegreeMonomials 4 1).trans (by decide)
  rw [hdim] at h
  exact h

/-- The decomposition with `9` terms. -/
theorem upper : bilinearRank (totalDegreeTruncatedPolynomialMultiplication 4 1 ℂ) ≤ 9 := by
  have e : bilinearRank (totalDegreeTruncatedPolynomialMultiplication 4 1 ℂ) =
      tensorRank (TotalDegreeTruncatedPolynomialAlgebras.tensor 4 1 ℂ) :=
    algebraRank_structAlg _
  have hT : TotalDegreeTruncatedPolynomialAlgebras.tensor 4 1 ℂ =
      fun a b c => ((TotalDegreeTruncatedPolynomialAlgebras.tensor 4 1 ℤ a b c : ℤ) : ℂ) := by
    funext a b c
    exact tensor_cast ℂ a b c
  rw [e, hT]
  exact tensorRank_le_of_int ℂ _ leftZ rightZ outZ (by decide +kernel)

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.totalDegreeTruncatedPolynomialMultiplication 4 1 ℂ) = 9 := by
  exact le_antisymm upper lower

end TotalDegreeTruncatedPolynomialAlgebras.R004053