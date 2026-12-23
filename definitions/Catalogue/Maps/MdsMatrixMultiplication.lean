import Catalogue.Support.PolynomialCrypto
import Mathlib.Data.ZMod.Defs

/-! MDS matrix multiplication: M001401 (MDS matrix multiplication). -/

namespace Catalogue

open Module

/-- Multiplication of a vector `x_1, …, x_k` of elements of `F := K[y]/(g)` by a fixed `k × k`
matrix `M` over `F`, `z_i := ∑ j, M_{ij} x_j`, as a linear map over the field `K` with two
elements: element `j` of the vector has its coordinates in the basis `1, y, …, y^(e-1)` (for `g`
monic of degree `e`, given by `g.degree ≤ e` and `g.coeff e = 1`) at the indices `e j + t`. The
record's `g` is irreducible and `M` is maximum distance separable (all its square submatrices are
nonsingular); the definition accepts every `g` and `M`. -/
noncomputable def mdsMatrixMultiplication (k e : ℕ) (g : Polynomial (ZMod 2)) (hdeg : g.degree ≤ e)
    (hcoeff : g.coeff e = 1) (M : Matrix (Fin k) (Fin k) (AdjoinRoot g)) :
    (Fin (k * e) → ZMod 2) →ₗ[ZMod 2] (Fin (k * e) → ZMod 2) :=
  let b := monicQuotientBasis g e hdeg hcoeff
  let elems : (Fin (k * e) → ZMod 2) →ₗ[ZMod 2] (Fin k → AdjoinRoot g) :=
    LinearMap.pi fun j => b.equivFun.symm.toLinearMap ∘ₗ
      LinearMap.funLeft (ZMod 2) (ZMod 2) fun t => finProdFinEquiv (j, t)
  LinearMap.pi fun o : Fin (k * e) =>
    b.coord (finProdFinEquiv.symm o).2 ∘ₗ
      (∑ j, LinearMap.mulLeft (ZMod 2) (M (finProdFinEquiv.symm o).1 j) ∘ₗ LinearMap.proj j) ∘ₗ
        elems

end Catalogue
