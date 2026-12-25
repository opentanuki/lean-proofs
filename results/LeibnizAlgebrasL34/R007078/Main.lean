import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.LeibnizAlgebrasL34

/-! Over every field in which `2 ≠ 0` and for every `α`, the commutator `(x, y) ↦ x y - y x` of the
Leibniz algebra `L³₄(α)` has tensor rank at least `2`: the commutators `[e_2, e_3] = 2 e_2` and
`[e_3, e_2] = -2 e_2` make the commutators with `e_2` and `e_3` linearly independent. -/

namespace LeibnizAlgebrasL34.R007078

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F` in which `2 ≠ 0` and for every `α ∈ F`, the commutator of `L³₄(α)` has
tensor rank at least `2`: the commutators `[e_2, e_3] = 2 e_2` and `[e_3, e_2] = -2 e_2` make the
commutators with `e_2` and `e_3` linearly independent. -/
theorem main (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) (α : F) :
    2 ≤ bilinearRank (leibnizL34Commutator F α) := by
  have h := le_tensorRank_of_triangular_first (fun i j k => LeibnizAlgebrasL34.tensor α i j k - LeibnizAlgebrasL34.tensor α j i k)
    ![1, 2] ![(2, 1), (1, 1)]
    (fun a b hab => by
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) |
        simp [LeibnizAlgebrasL34.tensor])
    (fun a => by
      fin_cases a <;> simp only [LeibnizAlgebrasL34.tensor] <;> norm_num <;> exact h2)
  exact h.trans_eq (bilinearRank_structAlg_commutator (LeibnizAlgebrasL34.tensor α)).symm

end LeibnizAlgebrasL34.R007078
