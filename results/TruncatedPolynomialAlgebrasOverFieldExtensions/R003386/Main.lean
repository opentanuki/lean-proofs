import Catalogue.TruncatedPolynomialAlgebrasOverFieldExtensions
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.LiteralInstances
import OpenTanuki.Algebra.NaiveBounds

/-! Multiplication in `L[t]/(t^2)` with `L := K[y]/(y^2 + y + 1)` uses at most nine products. With
`u = u₀ + u₁ t`, the product is `u₀ v₀ (1 - t) - u₁ v₁ t + (u₀ + u₁)(v₀ + v₁) t`, and each product
`p q` in `L` is `p₀ q₀ (1 - y) + p₁ q₁ (y^2 - y) + (p₀ + p₁)(q₀ + q₁) y` for `p = p₀ + p₁ y`. -/

namespace TruncatedPolynomialAlgebrasOverFieldExtensions.R003386
open OpenTanuki Catalogue

/-- The polynomial `y^2 + y + 1`. -/
noncomputable abbrev g3 (K : Type) [Field K] : Polynomial K := Polynomial.X ^ 2 + Polynomial.X + 1

/-- The algebra `L[t]/(t^2)`. -/
abbrev A3 (K : Type) [Field K] : Type := TruncatedPolynomialAlgebrasOverFieldExtensions 2 K (g3 K)

theorem rank_le_nine (K : Type) [Field K] :
    bilinearRank (truncatedPolynomialMultiplicationOverFieldExtensions 2 K (g3 K)) ≤ 9 := by
  let b := TruncatedPolynomialAlgebrasOverFieldExtensions.basis 2 2 K (g3 K)
    (TruncatedPolynomialAlgebrasOverFieldExtensions.degree_X_sq_add_X_add_one_le K)
    (TruncatedPolynomialAlgebrasOverFieldExtensions.coeff_X_sq_add_X_add_one K)
  let y : A3 K := algebraMap (AdjoinRoot (g3 K)) (A3 K) (AdjoinRoot.root (g3 K))
  let t : A3 K := AdjoinRoot.root (Polynomial.X ^ 2 : Polynomial (AdjoinRoot (g3 K)))
  have hb : ∀ (a c : Fin 2), b (finProdFinEquiv (c, a)) = y ^ (a : ℕ) * t ^ (c : ℕ) := by
    intro a c
    rw [TruncatedPolynomialAlgebrasOverFieldExtensions.basis_apply, monicQuotientBasis_apply,
      TruncatedPolynomialAlgebrasOverFieldExtensions.basisOverExtension, monicQuotientBasis_apply,
      Algebra.smul_def, map_pow]
  have hb0 : b 0 = 1 := by
    rw [show (0 : Fin (2 * 2)) = finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) by decide, hb]; simp
  have hb1 : b 1 = y := by
    rw [show (1 : Fin (2 * 2)) = finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) by decide, hb]; simp
  have hb2 : b 2 = t := by
    rw [show (2 : Fin (2 * 2)) = finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) by decide, hb]; simp
  have hb3 : b 3 = y * t := by
    rw [show (3 : Fin (2 * 2)) = finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) by decide, hb]; simp
  have ht : t ^ 2 = 0 := by
    have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 : Polynomial (AdjoinRoot (g3 K)))
    simpa using h
  have hx : ∀ x : A3 K, x = b.coord 0 x • (1 : A3 K) + b.coord 1 x • y + b.coord 2 x • t +
      b.coord 3 x • (y * t) := by
    intro x
    conv_lhs => rw [← b.sum_repr x]
    rw [Fin.sum_univ_four, hb0, hb1, hb2, hb3]
    rfl
  let c0 := b.coord 0
  let c1 := b.coord 1
  let c2 := b.coord 2
  let c3 := b.coord 3
  let a : Fin 9 → A3 K →ₗ[K] K :=
    ![c0, c1, c0 + c1, c2, c3, c2 + c3, c0 + c2, c1 + c3, c0 + c1 + c2 + c3]
  let cc : Fin 9 → A3 K := ![(1 - y) * (1 - t), (y * y - y) * (1 - t), y * (1 - t), -((1 - y) * t),
    -((y * y - y) * t), -(y * t), (1 - y) * t, (y * y - y) * t, y * t]
  have h := bilinearRank_le_card_of_eq_sum Finset.univ a a cc
    (f := truncatedPolynomialMultiplicationOverFieldExtensions 2 K (g3 K)) fun x z => by
      rw [truncatedPolynomialMultiplicationOverFieldExtensions, LinearMap.mul_apply']
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, a, cc, Matrix.cons_val_zero,
        Matrix.cons_val_succ, LinearMap.add_apply, add_zero]
      conv_lhs => rw [hx x, hx z]
      simp only [c0, c1, c2, c3, Algebra.smul_def, map_add, map_mul, mul_one]
      linear_combination
        ((algebraMap K (A3 K) (b.coord 2 x) + algebraMap K (A3 K) (b.coord 3 x) * y) *
          (algebraMap K (A3 K) (b.coord 2 z) + algebraMap K (A3 K) (b.coord 3 z) * y)) * ht
  simpa using h

theorem main (K : Type) [Field K] [Fintype K] (hcard : Fintype.card K = 2) :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.truncatedPolynomialMultiplicationOverFieldExtensions 2 K (Polynomial.X ^ 2 + Polynomial.X + 1))) ≤ 9 := by
  have _ := hcard
  exact (quadraticComplexity_bilinearPolynomials_le_bilinearRank _).trans (rank_le_nine K)

end TruncatedPolynomialAlgebrasOverFieldExtensions.R003386