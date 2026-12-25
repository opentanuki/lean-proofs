import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.UnitriangularGroupAlgebrasOverFiniteFields
import Catalogue.RankHelpers.UnitriangularGroups
/-! Over every nonzero commutative ring, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of
`R[UT_n(q)]`, for a finite field `K` with `q` elements, has tensor rank at most `(q^(n(n-1)/2))²`.
One product suffices for each of the `(q^(n(n-1)/2))²` pairs of basis elements. -/

namespace UnitriangularGroupAlgebrasOverFiniteFields.R006097

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, such as every nonzero
commutative ring, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of `R[UT_n(q)]`, for a
finite field `K` with `q` elements, has tensor rank at most `(q^(n(n-1)/2))²`. -/
theorem main (n : ℕ) (K : Type) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q) (R : Type*)
    [CommRing R] [StrongRankCondition R] :
    bilinearRank (finiteUnitriangularGroupAlgebraGroupCommutator n K R) ≤
      (q ^ (n * (n - 1) / 2)) ^ 2 := by
  have h :=
    bilinearRank_le_finrank_mul_finrank (finiteUnitriangularGroupAlgebraGroupCommutator n K R)
  rw [finrank_monoidAlgebra, UnitriangularGroupsOverFiniteFields.natCard_eq n K hq] at h
  exact h.trans_eq (by ring)

end UnitriangularGroupAlgebrasOverFiniteFields.R006097
