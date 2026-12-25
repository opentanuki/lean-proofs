import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Algebra.AlderStrassen
import Catalogue.MatrixAlgebrasOverFieldExtensions

/-! Over every field `K`, the multiplication of the `n × n` matrices over the field extension
`L = K[y]/(g)`, for a monic irreducible polynomial `g` of degree `d`, has tensor rank at least
`2n^2 d - 1`. The algebra `M_n(L)` over the field `L` is simple of dimension `n^2 d` over `K`, and
the Alder-Strassen theorem bounds the rank of a simple algebra of dimension `N` below by `2N - 1`.
-/

namespace MatrixAlgebrasOverFieldExtensions.R010059

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `K`, for an irreducible polynomial `g` of degree `d` with leading coefficient
`1` and a positive `n`, the multiplication of `M_n(K[y]/(g))` over `K` has tensor rank at least
`2 * n ^ 2 * d - 1`. The basis `y^k E_ij` makes the algebra a finite-dimensional `K`-module. -/
theorem main (n d : ℕ) (hn : 0 < n) (K : Type*) [Field K] (g : Polynomial K) [Fact (Irreducible g)]
    (hdeg : g.degree ≤ d) (hcoeff : g.coeff d = 1) :
    letI := Module.Finite.of_basis (MatrixAlgebrasOverFieldExtensions.basis n d K g hdeg hcoeff)
    2 * n ^ 2 * d - 1 ≤ bilinearRank (matrixMultiplicationOverFieldExtensions n K g) := by
  have : Module.Finite K (MatrixAlgebrasOverFieldExtensions n K g) :=
    Module.Finite.of_basis (MatrixAlgebrasOverFieldExtensions.basis n d K g hdeg hcoeff)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := algebraRank_alderStrassen_simple K (MatrixAlgebrasOverFieldExtensions n K g)
  rw [finrank_eq_of_basis (MatrixAlgebrasOverFieldExtensions.basis n d K g hdeg hcoeff)] at h
  have e : 2 * n ^ 2 * d = 2 * (d * (n * n)) := by ring
  rw [e]
  exact h

end MatrixAlgebrasOverFieldExtensions.R010059
