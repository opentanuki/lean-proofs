import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.KaplanskyJordanSuperalgebraK3

/-! Over every field in which `2` is invertible, multiplication in the Kaplansky superalgebra `K_3`
has tensor rank at least `3`. The products `e e = e`, `e z = z / 2`, and `e w = w / 2` span the
algebra, and the corresponding square submatrix of the third flattening is triangular with nonzero
diagonal. -/

namespace KaplanskyJordanSuperalgebraK3.R007066

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F` in which `2` is invertible, multiplication in `K_3` has tensor rank at
least `3`: the products `e e = e`, `e z = z / 2`, and `e w = w / 2` span the algebra. -/
theorem main (F : Type*) [Field F] [Invertible (2 : F)] :
    3 ≤ bilinearRank (kaplanskySuperalgebraMultiplication F) := by
  have h := le_tensorRank_of_triangular_third (KaplanskyJordanSuperalgebraK3.tensor F) ![0, 1, 2]
    ![(0, 0), (0, 1), (0, 2)] (fun a b hab => by
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | rfl)
    (fun a => by
      fin_cases a <;> simp [KaplanskyJordanSuperalgebraK3.tensor] <;>
        exact (isUnit_of_invertible (2 : F)).ne_zero)
  exact h.trans_eq (algebraRank_structAlg (KaplanskyJordanSuperalgebraK3.tensor F)).symm

end KaplanskyJordanSuperalgebraK3.R007066
