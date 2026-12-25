import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.ProjectiveGeneralLinearGroupAlgebras
import Catalogue.RankHelpers.FiniteLinearGroups
/-! Over every nonzero commutative ring, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of
`R[PGL_n(q)]`, for `n ≥ 1` and a finite field `K` with `q` elements, has tensor rank at most
`(q^(n(n-1)/2) ∏_{i=2}^n (q^i - 1))²`. One product suffices for each of the
`(q^(n(n-1)/2) ∏_{i=2}^n (q^i - 1))²` pairs of basis elements. -/

namespace ProjectiveGeneralLinearGroupAlgebras.R006083

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, such as every nonzero
commutative ring, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of `R[PGL_n(q)]`, for
`n ≥ 1` and a finite field `K` with `q` elements, has tensor rank at most
`(q^(n(n-1)/2) ∏_{i=2}^n (q^i - 1))²`. -/
theorem main (n : ℕ) (hn : 1 ≤ n) (K : Type) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q)
    (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (finiteProjectiveGeneralLinearGroupAlgebraGroupCommutator n K R) ≤
      (q ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.Icc 2 n, (q ^ i - 1)) ^ 2 := by
  have h :=
    bilinearRank_le_finrank_mul_finrank
      (finiteProjectiveGeneralLinearGroupAlgebraGroupCommutator n K R)
  rw [finrank_monoidAlgebra, ProjectiveGeneralLinearGroups.natCard_eq n hn K hq] at h
  exact h.trans_eq (by ring)

end ProjectiveGeneralLinearGroupAlgebras.R006083
