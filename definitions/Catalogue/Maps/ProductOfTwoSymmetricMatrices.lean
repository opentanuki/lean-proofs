import Catalogue.Support.Matrices

/-! The product of two symmetric matrices: M000208 (Product of two symmetric matrices). It is the
bilinear map of the library's `structuredProduct .symmetric .symmetric`, with the coordinates of the
two factors indexed by their counts `n * (n + 1) / 2` and `n * (n + 1) / 2`, and
`productOfTwoSymmetricMatrices_apply` writes it as a product of matrices. -/

namespace Catalogue

open OpenTanuki

/-- The product `C := SS'` of a symmetric `n × n` matrix `S`, given by its entries `s_ij` with
`i ≤ j`, on and above the diagonal, in row-major order, so that `S_ij = S_ji = s_ij`, and a
symmetric `n × n` matrix `S'`, given by its entries `s'_ij` with `i ≤ j`, on and above the diagonal,
in row-major order, so that `S'_ij = S'_ji = s'_ij`: the entries `C_ik = ∑ j, S_ij S'_jk` in
row-major order. -/
def productOfTwoSymmetricMatrices (R : Type*)
    [CommRing R] (n : ℕ) :
    (Fin (n * (n + 1) / 2) → R) →ₗ[R] (Fin (n * (n + 1) / 2) → R) →ₗ[R] (Fin (n * n) → R) :=
  shapeProduct R .symmetric .symmetric n n n (MatrixShape.dim_symmetric n)
    (MatrixShape.dim_symmetric n)

/-- The map multiplies the matrix `S` with the coordinates `x` by the matrix `S'` with the
coordinates `y`. -/
theorem productOfTwoSymmetricMatrices_apply (R : Type*)
    [CommRing R] (n : ℕ) (x : Fin (n * (n + 1) / 2) → R) (y : Fin (n * (n + 1) / 2) → R) :
    productOfTwoSymmetricMatrices R n x y =
      vecOfMatrix (symmetricOfCoords n x * symmetricOfCoords n y) := by
  rw [productOfTwoSymmetricMatrices, shapeProduct_apply,
    shapeMatrix_symmetric, shapeMatrix_symmetric]

/-- The coordinate tensor of the map is the library's
`structuredProduct .symmetric .symmetric n n n`, with its first two modes indexed through the counts
of coordinates. -/
theorem bilinearTensor_productOfTwoSymmetricMatrices (R : Type*)
    [CommRing R] (n : ℕ) :
    bilinearTensor (Pi.basisFun R (Fin (n * (n + 1) / 2))) (Pi.basisFun R (Fin (n * (n + 1) / 2)))
        (Pi.basisFun R (Fin (n * n)))
        (productOfTwoSymmetricMatrices R n) =
      fun i j o => structuredProduct .symmetric .symmetric n n n
        (Fin.cast (MatrixShape.dim_symmetric n).symm i)
        (Fin.cast (MatrixShape.dim_symmetric n).symm j) o :=
  bilinearTensor_shapeProduct _ _ _ _ _ _ _

end Catalogue
