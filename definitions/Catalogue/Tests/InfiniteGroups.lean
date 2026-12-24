import Catalogue.BraidGroups
import Catalogue.CoxeterGroups
import Catalogue.AffineWeylGroups
import Catalogue.FreeGroups
import Catalogue.SpecialLinearGroupsOverTheIntegers
import Catalogue.IntegralHeisenbergGroup

/-! Checks of the infinite finitely generated groups O000878 to O000884 and the truncated products
M002862 and M002863, with values computed by hand from the records. -/

namespace Catalogue.Tests.InfiniteGroups

open Catalogue

/-- The braid relation `σ_1 σ_2 σ_1 = σ_2 σ_1 σ_2` of `B_3` is a relation of its Artin presentation. -/
example : FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 * FreeGroup.of 0 *
    (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹ ∈ ArtinGroups.relations (CoxeterMatrix.A 2) :=
  ⟨0, 1, by decide, by decide, by
    rw [show (CoxeterMatrix.A 2).M 0 1 = 3 from by decide]
    simp [LieGroups.alternatingProduct, mul_assoc]⟩

/-- The generators `σ_1` and `σ_3` of `B_4` commute: the relation `σ_1 σ_3 σ_1⁻¹ σ_3⁻¹` is in the
presentation. -/
example : FreeGroup.of (0 : Fin 3) * FreeGroup.of 2 * (FreeGroup.of 2 * FreeGroup.of 0)⁻¹ ∈
    ArtinGroups.relations (CoxeterMatrix.A 3) :=
  ⟨0, 2, by decide, by decide, by
    rw [show (CoxeterMatrix.A 3).M 0 2 = 2 from by decide]
    simp [LieGroups.alternatingProduct, mul_assoc]⟩

/-- The extended Dynkin diagram of `Ã_2` is a triangle, so `s_0 s_2` has order `3`. -/
example : (LieGroups.affineCoxeterMatrix (.A 2)).M 0 2 = 3 := by decide

/-- In `Ã_1` the product `s_0 s_1` has infinite order, the entry `0`. -/
example : (LieGroups.affineCoxeterMatrix (.A 1)).M 0 1 = 0 := by decide

/-- In `G̃_2` the affine node is joined to `α_1` by a simple bond and `α_1` to `α_2` by a triple bond. -/
example : (LieGroups.affineCoxeterMatrix .G2).M 0 1 = 3 ∧ (LieGroups.affineCoxeterMatrix .G2).M 1 2 = 6 ∧
    (LieGroups.affineCoxeterMatrix .G2).M 0 2 = 2 := by decide

/-- In `C̃_3` the end bonds are double. -/
example : (LieGroups.affineCoxeterMatrix (.C 3)).M 0 1 = 4 ∧ (LieGroups.affineCoxeterMatrix (.C 3)).M 2 3 = 4 ∧
    (LieGroups.affineCoxeterMatrix (.C 3)).M 1 2 = 3 := by decide

/-- The balls of radius `1` and `2` of `F_2` have `1 + 4 = 5` and `1 + 4 + 12 = 17` reduced words. -/
example : (FreeGroups.ball 2 1).length = 5 ∧ (FreeGroups.ball 2 2).length = 17 := by decide

/-- The words of length at most `1` in `F_2` are `1, x_1, x_1⁻¹, x_2, x_2⁻¹`. -/
example : FreeGroups.ball 2 1 = [[], [0], [1], [2], [3]] := by decide

/-- The reduced product of `x_1` and `x_1⁻¹` is the empty word, so the truncated product sends the
pair of basis words `x_1, x_1⁻¹` to the identity, and `x_1 x_2` to the word at index `6`. -/
example : FreeGroups.truncatedTensor ℤ 2 1 1 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ = 1 ∧
    FreeGroups.truncatedTensor ℤ 2 1 1 ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨6, by decide⟩ = 1 ∧
    FreeGroups.truncatedTensor ℤ 2 1 1 ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨5, by decide⟩ = 0 := by decide

/-- The matrix `[[2, 1], [1, 1]]` of determinant `1` lies in `SL_2(ℤ)`. -/
example : ∃ g : SpecialLinearGroupsOverTheIntegers 2, (g : Matrix (Fin 2) (Fin 2) ℤ) = !![2, 1; 1, 1] :=
  ⟨⟨!![2, 1; 1, 1], by decide⟩, rfl⟩

/-- In the truncated product of `H_3(ℤ)` on the box `{0, 1}³`, `(1, 1, 0)(0, 1, 1) = (1, 2, 2)`:
the input triples have the indices `6` and `3`, the output triple the index `(1 · 3 + 2) · 4 + 2 = 22`. -/
example : IntegralHeisenbergGroup.truncatedTensor ℤ 2 6 3 22 = 1 ∧
    IntegralHeisenbergGroup.truncatedTensor ℤ 2 6 3 21 = 0 := by decide

end Catalogue.Tests.InfiniteGroups
