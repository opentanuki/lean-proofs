import Catalogue.RankHelpers.MatrixCoordinates
import Catalogue.Maps.SymmetricMatrixVectorProduct

/-! Over every field, the product of a symmetric `n × n` matrix, given by its entries `a_{ij}` with
`i ≤ j`, and a vector has tensor rank at least `n(n+1)/2`. The entry `a_{ij}` is the coordinate `i`
of `A e_j`, and no other entry contributes to it, so the first flattening is injective. -/

namespace MatrixAlgebras.R010092

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the product of a symmetric `n × n` matrix over `F`, given by its entries
on and above the diagonal, and a vector has tensor rank at least `n * (n + 1) / 2`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    n * (n + 1) / 2 ≤ bilinearRank (symmetricMatrixVectorProduct F n) := by
  choose ui uj uh hu using exists_upperCoord (n := n)
  have key : ∀ (a : Fin (n * (n + 1) / 2)) (i j : Fin n) (h : i ≤ j),
      symmetricMatrixVectorProduct F n (Pi.single a 1) (Pi.single j 1) i =
        if upperCoord n i j h = a then 1 else 0 := by
    intro a i j h
    simp only [symmetricMatrixVectorProduct, LinearMap.mk₂_apply]
    rw [Finset.sum_eq_single j]
    · rw [upperCoord_congr (min_eq_left h) (max_eq_right h) _ h]
      simp [Pi.single_apply, eq_comm]
    · intro j' _ hj'
      simp [Pi.single_eq_of_ne hj']
    · simp
  have h := card_le_bilinearRank_of_triangular (Pi.basisFun F (Fin (n * (n + 1) / 2)))
    (symmetricMatrixVectorProduct F n) (fun a => Pi.single (uj a) 1)
    (fun a => LinearMap.proj (ui a)) (fun _ => 0) (fun a => ?_) (fun a a' hne hz => ?_)
  · rwa [Fintype.card_fin] at h
  · simp only [Pi.basisFun_apply, LinearMap.coe_proj, Function.eval, key _ _ _ (uh a), hu a]
    simp
  · simp only [Pi.basisFun_apply, LinearMap.coe_proj, Function.eval, key _ _ _ (uh a), hu a] at hz
    exact absurd (by simpa using hz) (Ne.symm hne)

end MatrixAlgebras.R010092
