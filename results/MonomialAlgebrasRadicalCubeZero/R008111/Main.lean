import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.MonomialAlgebrasRadicalCubeZero

/-! Over every field `F`, multiplication in the unital monomial algebra `M(r, S)` with radical cube
zero has tensor rank at least `2 r + 1`. The algebra is local of dimension `1 + r + s ≥ r + 1`,
where `s` is the number of words in `S`, so it has exactly one maximal two-sided ideal, and the
Alder-Strassen theorem bounds the rank by `2 n - 1` for `n` the dimension. -/

namespace MonomialAlgebrasRadicalCubeZero.R008111

open OpenTanuki Catalogue Module

/-- Over every field `F` and for every set `S` of `s` words of length two in `r` letters,
multiplication in the unital algebra `M(r, S)` has tensor rank at least `2 r + 1`. -/
theorem main (r s : ℕ) (S : Fin s ↪ Fin r × Fin r) (F : Type*) [Field F] :
    2 * r + 1 ≤ bilinearRank (monomialRadicalCubeZeroMultiplication r s S true F) := by
  have : IsLocalRing (MonomialAlgebrasRadicalCubeZero r s S true F) := Catalogue.MonomialAlgebrasRadicalCubeZero.isLocal r s S F
  have h := algebraRank_alderStrassen_local F (MonomialAlgebrasRadicalCubeZero r s S true F)
  rw [finrank_eq_of_basis (Catalogue.MonomialAlgebrasRadicalCubeZero.basis r s S true F)] at h
  refine le_trans ?_ h
  simp only [ite_true]
  omega

end MonomialAlgebrasRadicalCubeZero.R008111
