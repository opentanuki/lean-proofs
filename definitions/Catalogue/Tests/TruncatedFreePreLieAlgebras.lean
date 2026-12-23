import Catalogue.TruncatedFreePreLieAlgebras
import Catalogue.Tests.Support.LeibnizNilpotent
import Mathlib.Algebra.Field.ZMod

/-! Checks of the definitions of the truncated free pre-Lie algebras against the records O000242,
M000492, M000745, M000746, and M000747, with values computed outside Lean from rooted trees as
nested tuples and the record's grafting product `S ↷ T = ∑_{v ∈ T} S →_v T`: the basis trees for
`N = 4` and the dimensions for `N ≤ 5`, all structure constants for `N = 4`, a product and a
commutator at sample points for `N = 3` over the field with seven elements, associators of basis
trees with up to four vertices in all, the left pre-Lie identity for `N = 4` at the only triple of
basis trees with distinct first two entries whose associator is not zero, and the squaring
polynomials for `N = 3`. -/

namespace Catalogue.Tests.TruncatedFreePreLieAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The field with seven elements. -/
instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- The rooted trees with at most four vertices, as canonical level sequences in the basis
order. -/
example : TruncatedFreePreLieAlgebras.basisTrees 4 = [[0], [0, 1], [0, 1, 2], [0, 1, 1], [0, 1, 2, 3], [0, 1, 2, 2], [0, 1, 2, 1], [0, 1, 1, 1]] := by
  decide

/-- The dimensions `1, 2, 4, 8, 17` of `𝒯_{≤N}` for `N = 1, …, 5`. -/
example : (List.range 5).map (fun N => (TruncatedFreePreLieAlgebras.basisTrees (N + 1)).length) =
    [1, 2, 4, 8, 17] := by
  decide

/-- The structure constants of `𝒯_{≤4}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin (TruncatedFreePreLieAlgebras.basisTrees 4).length, TruncatedFreePreLieAlgebras.tensor 4 ℤ a b c =
    tableEntry [(0, 0, 1, 1), (0, 1, 2, 1), (0, 1, 3, 1), (0, 2, 4, 1), (0, 2, 5, 1), (0, 2, 6, 1),
      (0, 3, 6, 2), (0, 3, 7, 1), (1, 0, 2, 1), (1, 1, 4, 1), (1, 1, 6, 1), (2, 0, 4, 1),
      (3, 0, 5, 1)] a b c := by
  decide

/-- A grafting product in `𝒯_{≤3}` over the field with seven elements. -/
example : ∀ k : Fin (TruncatedFreePreLieAlgebras.basisTrees 3).length,
    StructAlg.equivFun (truncatedPreLieGrafting 3 (ZMod 7)
      (StructAlg.equivFun.symm fun i => [1, 2, 3, 4].getD i 0)
      (StructAlg.equivFun.symm fun i => [3, 1, 4, 6].getD i 0)) k = [0, 3, 0, 1].getD k 0 := by
  decide

/-- A commutator in `𝒯_{≤3}` over the field with seven elements. -/
example : ∀ k : Fin (TruncatedFreePreLieAlgebras.basisTrees 3).length,
    StructAlg.equivFun (truncatedPreLieCommutator 3 (ZMod 7)
      (StructAlg.equivFun.symm fun i => [1, 2, 3, 4].getD i 0)
      (StructAlg.equivFun.symm fun i => [3, 1, 4, 6].getD i 0)) k = [0, 0, 0, 2].getD k 0 := by
  decide

/-- The associator of the basis trees at the indices 0, 0, and 0 of `𝒯_{≤4}` over the field with
seven elements. -/
example : ∀ l, truncatedPreLieAssociator 4 (ZMod 7) (TruncatedFreePreLieAlgebras.basis 4 (ZMod 7) ⟨0, by decide⟩) (TruncatedFreePreLieAlgebras.basis 4 (ZMod 7) ⟨0, by decide⟩) (TruncatedFreePreLieAlgebras.basis 4 (ZMod 7) ⟨0, by decide⟩) l =
    [0, 0, 0, 6, 0, 0, 0, 0].getD l 0 := by
  intro l
  simp only [truncatedPreLieAssociator, associatorMap_apply, StructAlg.sub_apply,
    TruncatedFreePreLieAlgebras.basis, StructAlg.basis_mul_basis, StructAlg.mul_basis_apply,
    StructAlg.basis_mul_apply, StructAlg.equivFun_symm_apply']
  revert l
  decide

/-- The associator of the basis trees at the indices 0, 0, and 1 of `𝒯_{≤4}` over the field with
seven elements. -/
example : ∀ l, truncatedPreLieAssociator 4 (ZMod 7) (TruncatedFreePreLieAlgebras.basis 4 (ZMod 7) ⟨0, by decide⟩) (TruncatedFreePreLieAlgebras.basis 4 (ZMod 7) ⟨0, by decide⟩) (TruncatedFreePreLieAlgebras.basis 4 (ZMod 7) ⟨1, by decide⟩) l =
    [0, 0, 0, 0, 0, 6, 5, 6].getD l 0 := by
  intro l
  simp only [truncatedPreLieAssociator, associatorMap_apply, StructAlg.sub_apply,
    TruncatedFreePreLieAlgebras.basis, StructAlg.basis_mul_basis, StructAlg.mul_basis_apply,
    StructAlg.basis_mul_apply, StructAlg.equivFun_symm_apply']
  revert l
  decide

/-- The associator of the basis trees at the indices 0, 1, and 0 of `𝒯_{≤4}` over the field with
seven elements. -/
example : ∀ l, truncatedPreLieAssociator 4 (ZMod 7) (TruncatedFreePreLieAlgebras.basis 4 (ZMod 7) ⟨0, by decide⟩) (TruncatedFreePreLieAlgebras.basis 4 (ZMod 7) ⟨1, by decide⟩) (TruncatedFreePreLieAlgebras.basis 4 (ZMod 7) ⟨0, by decide⟩) l =
    [0, 0, 0, 0, 0, 0, 6, 0].getD l 0 := by
  intro l
  simp only [truncatedPreLieAssociator, associatorMap_apply, StructAlg.sub_apply,
    TruncatedFreePreLieAlgebras.basis, StructAlg.basis_mul_basis, StructAlg.mul_basis_apply,
    StructAlg.basis_mul_apply, StructAlg.equivFun_symm_apply']
  revert l
  decide

/-- The associator of the basis trees at the indices 1, 0, and 0 of `𝒯_{≤4}` over the field with
seven elements. -/
example : ∀ l, truncatedPreLieAssociator 4 (ZMod 7) (TruncatedFreePreLieAlgebras.basis 4 (ZMod 7) ⟨1, by decide⟩) (TruncatedFreePreLieAlgebras.basis 4 (ZMod 7) ⟨0, by decide⟩) (TruncatedFreePreLieAlgebras.basis 4 (ZMod 7) ⟨0, by decide⟩) l =
    [0, 0, 0, 0, 0, 0, 6, 0].getD l 0 := by
  intro l
  simp only [truncatedPreLieAssociator, associatorMap_apply, StructAlg.sub_apply,
    TruncatedFreePreLieAlgebras.basis, StructAlg.basis_mul_basis, StructAlg.mul_basis_apply,
    StructAlg.basis_mul_apply, StructAlg.equivFun_symm_apply']
  revert l
  decide

/-- The associator of the basis trees at the indices 1, 1, and 0 of `𝒯_{≤4}` over the field with
seven elements. -/
example : ∀ l, truncatedPreLieAssociator 4 (ZMod 7) (TruncatedFreePreLieAlgebras.basis 4 (ZMod 7) ⟨1, by decide⟩) (TruncatedFreePreLieAlgebras.basis 4 (ZMod 7) ⟨1, by decide⟩) (TruncatedFreePreLieAlgebras.basis 4 (ZMod 7) ⟨0, by decide⟩) l =
    [0, 0, 0, 0, 0, 0, 0, 0].getD l 0 := by
  intro l
  simp only [truncatedPreLieAssociator, associatorMap_apply, StructAlg.sub_apply,
    TruncatedFreePreLieAlgebras.basis, StructAlg.basis_mul_basis, StructAlg.mul_basis_apply,
    StructAlg.basis_mul_apply, StructAlg.equivFun_symm_apply']
  revert l
  decide

/-- The left pre-Lie identity `(x, y, z) = (y, x, z)` for `x` a vertex, `y` an edge, and `z` a
vertex in `𝒯_{≤4}`, the only triple of basis trees with `x ≠ y` whose associator is not zero. -/
example : truncatedPreLieAssociator 4 (ZMod 7) (TruncatedFreePreLieAlgebras.basis 4 (ZMod 7) ⟨0, by decide⟩) (TruncatedFreePreLieAlgebras.basis 4 (ZMod 7) ⟨1, by decide⟩) (TruncatedFreePreLieAlgebras.basis 4 (ZMod 7) ⟨0, by decide⟩) =
    truncatedPreLieAssociator 4 (ZMod 7) (TruncatedFreePreLieAlgebras.basis 4 (ZMod 7) ⟨1, by decide⟩) (TruncatedFreePreLieAlgebras.basis 4 (ZMod 7) ⟨0, by decide⟩) (TruncatedFreePreLieAlgebras.basis 4 (ZMod 7) ⟨0, by decide⟩) := by
  refine StructAlg.ext fun l => ?_
  simp only [truncatedPreLieAssociator, associatorMap_apply, StructAlg.sub_apply,
    TruncatedFreePreLieAlgebras.basis, StructAlg.basis_mul_basis, StructAlg.mul_basis_apply,
    StructAlg.basis_mul_apply, StructAlg.equivFun_symm_apply']
  revert l
  decide

/-- Squaring in `𝒯_{{≤3}}`, whose basis trees are a vertex, an edge, a path with three
vertices, and a root with two leaves. -/
example (F : Type*) [Field F] :
    truncatedPreLieSquaring 3 F ⟨0, by decide⟩ = 0 ∧
    truncatedPreLieSquaring 3 F ⟨1, by decide⟩ = X (⟨0, by decide⟩ : Fin (TruncatedFreePreLieAlgebras.basisTrees 3).length) ^ 2 ∧
    truncatedPreLieSquaring 3 F ⟨2, by decide⟩ = 2 * X (⟨0, by decide⟩ : Fin (TruncatedFreePreLieAlgebras.basisTrees 3).length) * X (⟨1, by decide⟩ : Fin (TruncatedFreePreLieAlgebras.basisTrees 3).length) ∧
    truncatedPreLieSquaring 3 F ⟨3, by decide⟩ = X (⟨0, by decide⟩ : Fin (TruncatedFreePreLieAlgebras.basisTrees 3).length) * X (⟨1, by decide⟩ : Fin (TruncatedFreePreLieAlgebras.basisTrees 3).length) := by
  have hu : (Finset.univ : Finset (Fin (TruncatedFreePreLieAlgebras.basisTrees 3).length)) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
  have h : ∀ a b c : Fin (TruncatedFreePreLieAlgebras.basisTrees 3).length,
      ((TruncatedFreePreLieAlgebras.graftAll ((TruncatedFreePreLieAlgebras.basisTrees 3).getD a [])
        ((TruncatedFreePreLieAlgebras.basisTrees 3).getD b [])).count
        ((TruncatedFreePreLieAlgebras.basisTrees 3).getD c [])) =
        tableEntry [(0, 0, 1, 1), (0, 1, 2, 1), (0, 1, 3, 1), (1, 0, 2, 1)] a b c := by
    decide
  have ht : ∀ a b c : Fin (TruncatedFreePreLieAlgebras.basisTrees 3).length,
      TruncatedFreePreLieAlgebras.tensor 3 F a b c = ((tableEntry [(0, 0, 1, 1), (0, 1, 2, 1), (0, 1, 3, 1), (1, 0, 2, 1)] a b c : ℕ) : F) := by
    intro a b c
    rw [TruncatedFreePreLieAlgebras.tensor, h]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [truncatedPreLieSquaring, diagonalPolynomial, bilinearTensor,
      TruncatedFreePreLieAlgebras.basis, StructAlg.basis_mul_basis_apply, ht, hu, tableEntry] <;>
    ring

end Catalogue.Tests.TruncatedFreePreLieAlgebras
