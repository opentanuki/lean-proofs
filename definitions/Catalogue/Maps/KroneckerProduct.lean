import Catalogue.Support.Matrices
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The Kronecker product: M001102 (Kronecker product), the bilinear map that sends an `m × n` and a
`p × q` matrix, given by their entries in row-major order, to the entries in row-major order of the
`mp × nq` block matrix whose blocks are the entries of the first factor times the second. The output
is indexed by `Fin (m * p * (n * q))`, which has the record's `m n p q` elements. -/

namespace Catalogue

open OpenTanuki

/-- The Kronecker product `X ⊗ Y` of an `m × n` matrix `X` and a `p × q` matrix `Y` over `R`, whose
entry in row `p i + k` and column `q j + l` is `x_ij y_kl`, all in row-major order. -/
def kroneckerProduct (R : Type*) [CommRing R] (m n p q : ℕ) :
    (Fin (m * n) → R) →ₗ[R] (Fin (p * q) → R) →ₗ[R] (Fin (m * p * (n * q)) → R) :=
  LinearMap.mk₂ R
    (fun x y => vecOfMatrix (Matrix.reindex finProdFinEquiv finProdFinEquiv
      (Matrix.kroneckerMap (· * ·) (denseOfCoords m n x) (denseOfCoords p q y))))
    (fun x x' y => by
      funext o
      simp [vecOfMatrix, Matrix.kroneckerMap_apply, denseOfCoords, add_mul])
    (fun c x y => by
      funext o
      simp [vecOfMatrix, Matrix.kroneckerMap_apply, denseOfCoords, mul_assoc])
    (fun x y y' => by
      funext o
      simp [vecOfMatrix, Matrix.kroneckerMap_apply, denseOfCoords, mul_add])
    (fun c x y => by
      funext o
      simp [vecOfMatrix, Matrix.kroneckerMap_apply, denseOfCoords, mul_left_comm])

/-- The entry of `X ⊗ Y` in row `p i + k` and column `q j + l` is `x_ij y_kl`. -/
theorem kroneckerProduct_apply (R : Type*) [CommRing R] (m n p q : ℕ) (x : Fin (m * n) → R)
    (y : Fin (p * q) → R) (i : Fin m) (j : Fin n) (k : Fin p) (l : Fin q) :
    kroneckerProduct R m n p q x y
        (finProdFinEquiv (finProdFinEquiv (i, k), finProdFinEquiv (j, l))) =
      x (finProdFinEquiv (i, j)) * y (finProdFinEquiv (k, l)) := by
  simp [kroneckerProduct, vecOfMatrix, Matrix.kroneckerMap_apply, denseOfCoords]

end Catalogue
