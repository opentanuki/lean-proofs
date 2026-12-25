import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.SimultaneousProducts
import Catalogue.ProductsOfMatrixAlgebras

/-! Over every commutative ring with the strong rank condition, the simultaneous multiplication of
`p` pairs of `q × q` matrices has tensor rank at most `pq^3`: its tensor has a nonzero entry only at
the pairs of matrix units `(E_{ab}, E_{bc})` of the same factor. -/

namespace ProductsOfMatrixAlgebras.R010071

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the simultaneous multiplication
of `p` pairs of `q × q` matrices over `R` has tensor rank at most `p * q ^ 3`. -/
theorem main (p q : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (simultaneousMatrixMultiplication R p q) ≤ p * q ^ 3 := by
  rw [simultaneousMatrixMultiplication, bilinearRank_tensorBilin]
  refine (tensorRank_le_card_of_support _
    (fun d : Fin p × Fin q × Fin q × Fin q =>
      (finProdFinEquiv (d.1, finProdFinEquiv (d.2.1, d.2.2.1)),
        finProdFinEquiv (d.1, finProdFinEquiv (d.2.2.1, d.2.2.2)))) fun x y z h => ?_).trans_eq
    (by simp only [Fintype.card_prod, Fintype.card_fin]; ring)
  obtain ⟨⟨l, u⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨l', v⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨l'', w⟩, rfl⟩ := finProdFinEquiv.surjective z
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨b', c⟩, rfl⟩ := finProdFinEquiv.surjective v
  obtain ⟨⟨a', c'⟩, rfl⟩ := finProdFinEquiv.surjective w
  simp only [Tensor.simMatMul, Equiv.symm_apply_apply, Tensor.matMul_apply] at h
  split_ifs at h with h1 h2
  · obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨-, rfl, -⟩ := h2
    exact ⟨(_, _, _, _), rfl⟩
  all_goals exact absurd rfl h

end ProductsOfMatrixAlgebras.R010071
