import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.ProjectiveSpecialLinearGroupAlgebras
import Catalogue.RankHelpers.ProjectiveSpecialLinearGroups
/-! Over every nonzero commutative ring, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of
`R[PSL_(n+1)(q)]`, for a finite field `K` with `q` elements, has tensor rank at most
`(q^(n(n+1)/2) ∏_{i=1}^n (q^(i+1) - 1) / gcd(n + 1, q - 1))²`. One product suffices for each of the
`(q^(n(n+1)/2) ∏_{i=1}^n (q^(i+1) - 1) / gcd(n + 1, q - 1))²` pairs of basis elements. -/

namespace ProjectiveSpecialLinearGroupAlgebras.R006141

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, such as every nonzero
commutative ring, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of `R[PSL_(n+1)(q)]`, for
a finite field `K` with `q` elements, has tensor rank at most
`(q^(n(n+1)/2) ∏_{i=1}^n (q^(i+1) - 1) / gcd(n + 1, q - 1))²`. -/
theorem main (n : ℕ) (K : Type*) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q) (R : Type*)
    [CommRing R] [StrongRankCondition R] :
    bilinearRank (projectiveSpecialLinearGroupAlgebraGroupCommutator n K R) ≤
      ((q ^ (n * (n + 1) / 2) * ∏ i ∈ Finset.Icc 1 n, (q ^ (i + 1) - 1)) / Nat.gcd (n + 1) (q - 1))
        ^ 2 := by
  have h :=
    bilinearRank_le_finrank_mul_finrank (projectiveSpecialLinearGroupAlgebraGroupCommutator n K R)
  rw [finrank_monoidAlgebra, ProjectiveSpecialLinearGroups.natCard_eq n K hq] at h
  exact h.trans_eq (by ring)

end ProjectiveSpecialLinearGroupAlgebras.R006141
