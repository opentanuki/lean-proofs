import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.MetacyclicGroupAlgebras

/-! Over every field, the conjugation action `(e_g, e_h) ↦ e_(g h g⁻¹)` of `F[G]`, for the
metacyclic group `G` of order `m n`, has tensor rank at least `m n`. Conjugation by the identity
fixes every basis element, so the values of the action span the whole algebra, which has dimension
`m n`. -/

namespace MetacyclicGroupAlgebras.R006020

open OpenTanuki Catalogue Module

/-- Over every field `F`, the conjugation action `(e_g, e_h) ↦ e_(g h g⁻¹)` of `F[G]` has tensor
rank at least `m n`. -/
theorem main (m n r t : ℕ) [NeZero m] [NeZero n] [Fact ((r : ZMod m) ^ n = 1)] [Fact ((t : ZMod m) *
    r = t)] (F : Type*) [Field F] :
    m * n ≤ bilinearRank (metacyclicGroupAlgebraConjugationAction m n r t F) := by
  have hc : Nat.card (MetacyclicGroups m n r t) = m * n :=
    (finrank_monoidAlgebra F (MetacyclicGroups m n r t)).symm.trans
    (finrank_eq_of_basis (MetacyclicGroupAlgebras.basis m n r t F))
  have h := card_le_bilinearRank_of_single_surjective F (fun g h => g * h * g⁻¹)
    (metacyclicGroupAlgebraConjugationAction m n r t F)
      (fun g h => GroupTheory.conjAction_apply g h) 1
    (fun k => ⟨k, by simp only [one_mul, inv_one, mul_one]⟩)
  rw [hc] at h
  exact h

end MetacyclicGroupAlgebras.R006020
