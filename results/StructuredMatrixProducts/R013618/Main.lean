import Catalogue.Maps.UpperTriangularTimesDiagonalPlusSkewMatrixMultiplication
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.StructuredMatrixProducts
import OpenTanuki.Catalogue.StructuredMatrices

/-! The entries of the product of an upper triangular and a diagonal-plus-skew `5 × 5` matrix are
sums of `75` signed products of one coordinate of each factor. Computing each product and adding it
to its entry costs two operations, `150` in all. -/

namespace StructuredMatrixProducts.R013618
open OpenTanuki Catalogue

/-- The coefficient of the coordinate `u` in a matrix entry that is zero or a signed coordinate. -/
def coeffZ {N : ℕ} : StraightLine.SEntry N → Fin N → ℤ
  | none, _ => 0
  | some (false, t), u => if t = u then 1 else 0
  | some (true, t), u => if t = u then -1 else 0

/-- The polynomial of an entry is the combination of the coordinates with its coefficients. -/
theorem toPoly_eq_sum {F : Type} [CommRing F] {N : ℕ} {σ : Type} (v : Fin N → MvPolynomial σ F)
    (e : StraightLine.SEntry N) :
    StraightLine.SEntry.toPoly v e = ∑ u, ((coeffZ e u : ℤ) : F) • v u := by
  rcases e with _ | ⟨_ | _, t⟩ <;> simp [StraightLine.SEntry.toPoly, coeffZ]

/-- A structured product whose basis matrices are given by entries that are zero or a signed
coordinate is computed with one product and one addition or subtraction per nonzero monomial. -/
theorem totalComplexity_sp_le (F : Type) [CommRing F] (s t : MatrixShape) (n m p : ℕ)
    {N₁ N₂ M₁ M₂ : ℕ} (h₁ : s.dim n m = N₁) (h₂ : t.dim m p = N₂) (e₁ : N₁ = M₁) (e₂ : N₂ = M₂)
    (A : Fin n → Fin m → StraightLine.SEntry M₁) (B : Fin m → Fin p → StraightLine.SEntry M₂)
    (hA : ∀ a i j, s.entry n m a i j = coeffZ (A i j) (Fin.cast (h₁.trans e₁) a))
    (hB : ∀ b j k, t.entry m p b j k = coeffZ (B j k) (Fin.cast (h₂.trans e₂) b))
    (v : ℕ) (hv : 2 * StraightLine.monomialCount A B ≤ v) :
    StraightLine.totalComplexity (Tensor.bilinearPolynomial (fun a b o =>
      structuredProduct (R := F) s t n m p (Fin.cast h₁.symm a) (Fin.cast h₂.symm b) o :
        Tensor N₁ N₂ (n * p) F)) ≤ v := by
  subst h₁ h₂ e₁ e₂
  refine le_of_eq_of_le (congrArg _ ?_) (StraightLine.totalComplexity_structuredMul_le (F := F) A B v hv)
  funext o
  rw [Tensor.bilinearPolynomial_eq_sum]
  simp only [StraightLine.structuredMul, toPoly_eq_sum, structuredProduct, Fin.cast_eq_self, hA, hB]
  simp only [Finset.sum_smul, Finset.smul_sum, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, b]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomials (Catalogue.upperTriangularTimesDiagonalPlusSkewMatrixMultiplication R 5)) ≤ 150 := by
  have _ := hcard
  rw [coordinatePolynomials_eq_bilinearPolynomial, bilinearTensor_upperTriangularTimesDiagonalPlusSkewMatrixMultiplication]
  exact totalComplexity_sp_le R .upper .diagSkew 5 5 5 (MatrixShape.dim_upper 5) (MatrixShape.dim_diagSkew 5) (by decide) (by decide)
    (StraightLine.upperEntry 5) (StraightLine.diagSkewEntry 5) (by decide +kernel) (by decide +kernel) 150 (by decide)

end StructuredMatrixProducts.R013618