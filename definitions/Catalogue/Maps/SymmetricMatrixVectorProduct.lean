import Catalogue.Support.Matrices

/-! The symmetric matrix-vector product: M000105 (Symmetric matrix-vector product). The symmetric
matrix is given by its entries on and above the diagonal in row-major order, and `upperCoord` gives
the index of each of them. -/

namespace Catalogue

open OpenTanuki

/-- The product `w := Av` of a symmetric `n × n` matrix `A` over `R`, given by its entries `a_ij`
with `i ≤ j` in row-major order, and a vector `v ∈ R^n`: `w_i := ∑ j, a_{min(i,j) max(i,j)} v_j`. -/
def symmetricMatrixVectorProduct (R : Type*) [CommRing R] (n : ℕ) :
    (Fin (n * (n + 1) / 2) → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) :=
  LinearMap.mk₂ R (fun a v i => ∑ j, a (upperCoord n (min i j) (max i j) min_le_max) * v j)
    (fun a a' v => by
      funext i
      simp [add_mul, Finset.sum_add_distrib])
    (fun c a v => by
      funext i
      simp [Finset.mul_sum, mul_assoc])
    (fun a v v' => by
      funext i
      simp [mul_add, Finset.sum_add_distrib])
    (fun c a v => by
      funext i
      simp [Finset.mul_sum, mul_left_comm])

/-- The product is `Av` for the symmetric matrix `A` with the entries `a`. -/
theorem symmetricMatrixVectorProduct_apply (R : Type*) [CommRing R] (n : ℕ)
    (a : Fin (n * (n + 1) / 2) → R) (v : Fin n → R) :
    symmetricMatrixVectorProduct R n a v = (symmetricOfCoords n a).mulVec v := by
  funext i
  simp only [symmetricMatrixVectorProduct, LinearMap.mk₂_apply, Matrix.mulVec, dotProduct,
    symmetricOfCoords, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i ≤ j
  · simp [h]
  · simp [h, min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h)]

end Catalogue
