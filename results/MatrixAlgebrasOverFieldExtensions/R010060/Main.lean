import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Algebra.AlderStrassen
import Catalogue.MatrixAlgebrasOverFieldExtensions

/-! Over every field `K`, the multiplication of the `n × n` matrices over the field extension
`L = K[y]/(g)`, for a monic polynomial `g` of degree `d`, has tensor rank at most `(n^2 d)^2`, the
square of the dimension of `M_n(L)` over `K`. -/

namespace MatrixAlgebrasOverFieldExtensions.R010060

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `K`, for a polynomial `g` of degree `d` with leading coefficient `1`, the
multiplication of `M_n(K[y]/(g))` over `K` has tensor rank at most `(n ^ 2 * d) ^ 2`. -/
theorem main (n d : ℕ) (K : Type*) [Field K] (g : Polynomial K) (hdeg : g.degree ≤ d)
    (hcoeff : g.coeff d = 1) :
    letI := Module.Finite.of_basis (MatrixAlgebrasOverFieldExtensions.basis n d K g hdeg hcoeff)
    bilinearRank (matrixMultiplicationOverFieldExtensions n K g) ≤ (n ^ 2 * d) ^ 2 := by
  have : Module.Finite K (MatrixAlgebrasOverFieldExtensions n K g) :=
    Module.Finite.of_basis (MatrixAlgebrasOverFieldExtensions.basis n d K g hdeg hcoeff)
  have h := bilinearRank_le_finrank_mul_finrank (matrixMultiplicationOverFieldExtensions n K g)
  rw [finrank_eq_of_basis (MatrixAlgebrasOverFieldExtensions.basis n d K g hdeg hcoeff)] at h
  exact h.trans_eq (by ring)

end MatrixAlgebrasOverFieldExtensions.R010060
