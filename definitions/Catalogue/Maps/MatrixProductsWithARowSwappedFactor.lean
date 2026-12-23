import Catalogue.Support.Matrices

/-! The matrix products with a row-swapped second factor: M000221 (Matrix products with a
row-swapped second factor). The output lists the `2m` entries of `AB` in row-major order and then
the `2m` entries of `AB'`: the entry `e` of the product `k` (`k = 0` for `AB`, `k = 1` for `AB'`)
has index `2m k + e` in `Fin (2 * (2 * m))`, which has the record's `4m` elements. -/

namespace Catalogue

open OpenTanuki

/-- The pair of products `(AB, AB')` of a `2 × 2` matrix `A` and a `2 × m` matrix `B` over `R`, both
given by their entries in row-major order, where `B' := ((0, 1), (1, 0)) B` is `B` with its two rows
exchanged, `b'_jk = b_{3-j,k}`: the entries of `AB` and then those of `AB'`, each in row-major
order. -/
def matrixProductsWithARowSwappedFactor (R : Type*) [CommRing R] (m : ℕ) :
    (Fin (2 * 2) → R) →ₗ[R] (Fin (2 * m) → R) →ₗ[R] (Fin (2 * (2 * m)) → R) :=
  LinearMap.mk₂ R
    (fun a b o => ![vecOfMatrix (denseOfCoords 2 2 a * denseOfCoords 2 m b),
      vecOfMatrix (denseOfCoords 2 2 a *
        Matrix.of fun j k => b (finProdFinEquiv (Fin.rev j, k)))]
      (finProdFinEquiv.symm o).1 (finProdFinEquiv.symm o).2)
    (fun a a' b => by
      funext o
      obtain ⟨⟨k, e⟩, rfl⟩ := finProdFinEquiv.surjective o
      fin_cases k <;>
        simp [-finProdFinEquiv_symm_apply, vecOfMatrix, Matrix.mul_apply, denseOfCoords,
          add_mul, Finset.sum_add_distrib])
    (fun r a b => by
      funext o
      obtain ⟨⟨k, e⟩, rfl⟩ := finProdFinEquiv.surjective o
      fin_cases k <;>
        simp [-finProdFinEquiv_symm_apply, vecOfMatrix, Matrix.mul_apply, denseOfCoords,
          mul_assoc] <;> ring)
    (fun a b b' => by
      funext o
      obtain ⟨⟨k, e⟩, rfl⟩ := finProdFinEquiv.surjective o
      fin_cases k <;>
        simp [-finProdFinEquiv_symm_apply, vecOfMatrix, Matrix.mul_apply, denseOfCoords,
          mul_add, Finset.sum_add_distrib])
    (fun r a b => by
      funext o
      obtain ⟨⟨k, e⟩, rfl⟩ := finProdFinEquiv.surjective o
      fin_cases k <;>
        simp [-finProdFinEquiv_symm_apply, vecOfMatrix, Matrix.mul_apply, denseOfCoords,
          mul_left_comm] <;> ring)

end Catalogue
