import Catalogue.RankHelpers.FiniteInstances
import Catalogue.KaplanskyJordanSuperalgebraK3
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.IntegerCertificate
import OpenTanuki.Catalogue.KoszulCertificate
import OpenTanuki.Tensor.FieldChange
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the Kaplansky Jordan superalgebra `K_3` has tensor
rank `5`. Twice its structure constants are integers. The Koszul flattening of the whole first mode
has a nonsingular `9 × 9` minor, with an integer inverse up to the factor `-16`, so the border rank
is at least `9/2`, that is at least `5`. Five products suffice: `(a_0 + a_1)(b_0 + b_2)`,
`(a_0 - a_1)(b_0 - b_2)`, `a_2 b_1`, `a_0 (b_1 - b_2)`, and `(a_2 - a_1) b_0`. -/

namespace KaplanskyJordanSuperalgebraK3.R004194
open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Twice the structure constants of `K_3` in the basis `e, z, w`. -/
def table : Tensor 3 3 3 ℤ := fun a b c =>
  match (a : ℕ), (b : ℕ), (c : ℕ) with
  | 0, 0, 0 => 2
  | 0, 1, 1 => 1
  | 1, 0, 1 => 1
  | 0, 2, 2 => 1
  | 2, 0, 2 => 1
  | 1, 2, 0 => 2
  | 2, 1, 0 => -2
  | _, _, _ => 0

theorem tensor_cast [Invertible (2 : ℂ)] (a b c : Fin 3) :
    (2 : ℂ) * KaplanskyJordanSuperalgebraK3.tensor ℂ a b c = (table a b c : ℂ) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [KaplanskyJordanSuperalgebraK3.tensor, table]

theorem cast_eq [Invertible (2 : ℂ)] : (fun a b c => (table a b c : ℂ)) =
    (2 : ℂ) • (KaplanskyJordanSuperalgebraK3.tensor ℂ : Tensor 3 3 3 ℂ) := by
  funext a b c
  rw [← tensor_cast]
  rfl

theorem main [Invertible (2 : ℂ)] :
    OpenTanuki.bilinearRank (Catalogue.kaplanskySuperalgebraMultiplication ℂ) = 5 := by
  rw [show OpenTanuki.bilinearRank (Catalogue.kaplanskySuperalgebraMultiplication ℂ) =
    tensorRank (KaplanskyJordanSuperalgebraK3.tensor ℂ) from algebraRank_structAlg _]
  have hrank : tensorRank (fun a b c => (table a b c : ℂ)) =
      tensorRank (KaplanskyJordanSuperalgebraK3.tensor ℂ) := by
    rw [cast_eq, tensorRank_smul_eq (by norm_num)]
  apply le_antisymm
  · rw [← hrank]
    have h := tensorRank_le_of_int ℂ ((2 : ℤ) • table)
      ![![1, 1, 0], ![1, -1, 0], ![0, 0, 1], ![1, 0, 0], ![0, -1, 1]]
      ![![1, 0, 1], ![1, 0, -1], ![0, 1, 0], ![0, 1, -1], ![1, 0, 0]]
      ![![2, 1, 1], ![2, -1, -1], ![-4, 0, 0], ![0, 2, 0], ![0, 0, 2]] (by decide)
    rwa [tensorRank_intCast_smul ℂ (by norm_num)] at h
  · have h := le_borderRank_of_int_koszul ℂ table ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
      ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]
      ![((0, 1), 0), ((0, 1), 1), ((0, 1), 2), ((0, 2), 0), ((0, 2), 1), ((0, 2), 2), ((1, 2), 0), ((1, 2), 1), ((1, 2), 2)]
      ![![0, 0, -8, 0, 0, 0, 0, 0, 0], ![-8, 0, 0, 0, 8, 0, 0, 0, -8], ![0, 0, 0, 0, 0, 16, 0, 0, 0], ![0, 8, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 16, 0], ![-8, 0, 0, 0, -8, 0, 0, 0, 8], ![4, 0, 0, 0, 4, 0, 0, 0, 4], ![0, -16, 0, 0, 0, 0, 16, 0, 0], ![0, 0, -16, -16, 0, 0, 0, 0, 0]]
      (-16) (by decide) (by norm_num)
    have hb := borderRank_le_tensorRank (fun a b c => (table a b c : ℂ))
    rw [hrank] at hb
    have h2 : 9 ≤ 2 * borderRank (fun a b c => (table a b c : ℂ)) := by simpa using h
    omega

end KaplanskyJordanSuperalgebraK3.R004194