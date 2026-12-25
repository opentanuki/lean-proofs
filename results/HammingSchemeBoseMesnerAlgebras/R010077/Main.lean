import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.HammingSchemeBoseMesnerAlgebras
import Catalogue.Properties.HammingSchemeBoseMesnerAlgebras

/-! Over every field, the entrywise (Hadamard) product of the Bose-Mesner algebra of the Hamming
scheme `H(n, q)` has tensor rank at most `n + 1`. The distance matrices satisfy
`A_i \circ A_j = \delta_{ij} A_i`, so only the `n + 1` pairs `(A_i, A_i)` of basis elements have a
nonzero product. -/

namespace HammingSchemeBoseMesnerAlgebras.R010077

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F` and for every alphabet size `q ≥ 2`, the entrywise product of `𝒜(H(n, q))`
over `F` has tensor rank at most `n + 1`. -/
theorem main (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] :
    bilinearRank (hammingBoseMesnerHadamardProduct n q hq F) ≤ n + 1 := by
  classical
  have h := bilinearRank_le_card_support (HammingSchemeBoseMesnerAlgebras.basis n q hq F)
    (HammingSchemeBoseMesnerAlgebras.basis n q hq F)
    (f := hammingBoseMesnerHadamardProduct n q hq F)
    (Finset.univ.image fun i => (i, i)) fun i j hij => by
      have hne : i ≠ j := fun h => hij (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [h]⟩)
      refine StructAlg.ext fun k => ?_
      change (StructAlg.basis i : HammingSchemeBoseMesnerAlgebras n q hq F) k *
        (StructAlg.basis j : HammingSchemeBoseMesnerAlgebras n q hq F) k = 0
      rw [StructAlg.basis_apply, StructAlg.basis_apply]
      by_cases hik : i = k
      · subst hik
        simp [Ne.symm hne]
      · simp [hik]
  exact h.trans (Finset.card_image_le.trans (by simp))

end HammingSchemeBoseMesnerAlgebras.R010077
