import OpenTanuki.Algebra.NaiveBounds
import Catalogue.RankHelpers.DifferentiationNovikovAlgebras
/-! Over every field `F` of prime characteristic `p`, the commutator `[f, g] := f g' - g f'`
of the differentiation Novikov algebra on `F[x]/(x^p)` has tensor rank at least `p`. The
commutator of `f` with `1` is `-f'`, and with `x` it has the constant term of `f` as constant
term, so only `0` commutes with every element. The map `f ↦ [f, ·]` is therefore injective on the
algebra of dimension `p`, and the rank of a bilinear map is at least the dimension of the range of
this flattening. -/

namespace DifferentiationNovikovAlgebras.R009073

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F` of prime characteristic `p`, the commutator of the
differentiation Novikov algebra on `F[x]/(x^p)` has tensor rank at least `p`. -/
theorem main (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    p ≤ bilinearRank (differentiationNovikovCommutator p F) := by
  have h := finrank_le_bilinearRank_of_injective (differentiationNovikovCommutator p F)
    DifferentiationNovikovAlgebras.commutator_injective
  rw [finrank_eq_of_basis (DifferentiationNovikovAlgebras.basis p F)] at h
  exact h

end DifferentiationNovikovAlgebras.R009073
