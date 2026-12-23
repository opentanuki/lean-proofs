import Catalogue.TriangularLieAlgebras
import Catalogue.Tests.Support.LeibnizNilpotent
import Mathlib.Algebra.Field.ZMod

/-! Checks of the definitions of the triangular Lie algebras against the records O000212, M000462,
and M000952, with values computed outside Lean by solving for the coordinates of the commutators of
the basis matrices `E_{ij}`, `i < j`, in lexicographic order, followed for `𝔟_n` by
`E_{ii} - E_{i+1,i+1}`: the number of positions, all structure constants for `n = 3, 4`, the Jacobi
identity on basis elements of `𝔟_3`, a bracket at a sample point, and the `p`-maps of `𝔟_2` for
`p = 2, 3` and of `𝔫_3` and `𝔟_3` for `p = 2`, with the coordinates of `𝔟_3` reduced modulo two. -/

namespace Catalogue.Tests.TriangularLieAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The number of positions `(i, j)` with `i < j < n` is `n(n - 1)/2` for `n ≤ 6`. -/
example : (TriangularLieAlgebras.pairs 0).length = 0 ∧
    (TriangularLieAlgebras.pairs 1).length = 0 ∧
    (TriangularLieAlgebras.pairs 2).length = 1 ∧
    (TriangularLieAlgebras.pairs 3).length = 3 ∧
    (TriangularLieAlgebras.pairs 4).length = 6 ∧
    (TriangularLieAlgebras.pairs 5).length = 10 ∧
    (TriangularLieAlgebras.pairs 6).length = 15 := by
  decide

/-- The structure constants of `𝔫_3`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin (TriangularLieAlgebras.dim 3 true), TriangularLieAlgebras.tensor 3 true ℤ a b c =
    tableEntry [(0, 2, 1, 1), (2, 0, 1, -1)] a b c := by
  decide

/-- The structure constants of `𝔟_3`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin (TriangularLieAlgebras.dim 3 false), TriangularLieAlgebras.tensor 3 false ℤ a b c =
    tableEntry [(0, 2, 1, 1), (0, 3, 0, -2), (0, 4, 0, 1), (1, 3, 1, -1), (1, 4, 1, -1),
      (2, 0, 1, -1), (2, 3, 2, 1), (2, 4, 2, -2), (3, 0, 0, 2), (3, 1, 1, 1), (3, 2, 2, -1),
      (4, 0, 0, -1), (4, 1, 1, 1), (4, 2, 2, 2)] a b c := by
  decide

/-- The structure constants of `𝔫_4`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin (TriangularLieAlgebras.dim 4 true), TriangularLieAlgebras.tensor 4 true ℤ a b c =
    tableEntry [(0, 3, 1, 1), (0, 4, 2, 1), (1, 5, 2, 1), (3, 0, 1, -1), (3, 5, 4, 1), (4, 0, 2, -1),
      (5, 1, 2, -1), (5, 3, 4, -1)] a b c := by
  decide

/-- The structure constants of `𝔟_4`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin (TriangularLieAlgebras.dim 4 false), TriangularLieAlgebras.tensor 4 false ℤ a b c =
    tableEntry [(0, 3, 1, 1), (0, 4, 2, 1), (0, 6, 0, -2), (0, 7, 0, 1), (1, 5, 2, 1), (1, 6, 1, -1),
      (1, 7, 1, -1), (1, 8, 1, 1), (2, 6, 2, -1), (2, 8, 2, -1), (3, 0, 1, -1), (3, 5, 4, 1),
      (3, 6, 3, 1), (3, 7, 3, -2), (3, 8, 3, 1), (4, 0, 2, -1), (4, 6, 4, 1), (4, 7, 4, -1),
      (4, 8, 4, -1), (5, 1, 2, -1), (5, 3, 4, -1), (5, 7, 5, 1), (5, 8, 5, -2), (6, 0, 0, 2),
      (6, 1, 1, 1), (6, 2, 2, 1), (6, 3, 3, -1), (6, 4, 4, -1), (7, 0, 0, -1), (7, 1, 1, 1),
      (7, 3, 3, 2), (7, 4, 4, 1), (7, 5, 5, -1), (8, 1, 1, -1), (8, 2, 2, 1), (8, 3, 3, -1),
      (8, 4, 4, 1), (8, 5, 5, 2)] a b c := by
  decide

/-- The Jacobi identity on basis elements of `𝔟_3`. -/
example : ∀ i j k l : Fin (TriangularLieAlgebras.dim 3 false), ∑ m, TriangularLieAlgebras.tensor 3 false ℤ j k m * TriangularLieAlgebras.tensor 3 false ℤ i m l =
    ∑ m, TriangularLieAlgebras.tensor 3 false ℤ i j m * TriangularLieAlgebras.tensor 3 false ℤ m k l + ∑ m, TriangularLieAlgebras.tensor 3 false ℤ i k m * TriangularLieAlgebras.tensor 3 false ℤ j m l := by
  decide

/-- The field with seven elements. -/
instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- A bracket in `𝔟_3` over the field with seven elements. -/
example : ∀ k : Fin (TriangularLieAlgebras.dim 3 false),
    StructAlg.equivFun (triangularLieBracket 3 false (ZMod 7)
      (StructAlg.equivFun.symm fun i => [1, 2, 3, 4, 5].getD i 0)
      (StructAlg.equivFun.symm fun i => [3, 1, 4, 1, 6].getD i 0)) k = [6, 4, 5, 0, 0].getD k 0 := by
  decide

/-- The `2`-map of `𝔟_2` over a field of characteristic `2`, the coordinates of `x^2`. -/
example (F : Type*) [Field F] [CharP F 2] :
    triangularLiePMap 2 false 2 F ⟨0, by decide⟩ = 0 ∧
    triangularLiePMap 2 false 2 F ⟨1, by decide⟩ = X (⟨1, by decide⟩ : Fin (TriangularLieAlgebras.dim 2 false)) ^ 2 := by
  have hp : TriangularLieAlgebras.pairs 2 = [(0, 1)] := by decide
  have hu : (Finset.univ : Finset (Fin (TriangularLieAlgebras.dim 2 false))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  refine ⟨?_, ?_⟩ <;>
    simp [triangularLiePMap, TriangularLieAlgebras.coord, TriangularLieAlgebras.entry,
      TriangularLieAlgebras.basisMat, TriangularLieAlgebras.unitMat, hp, hu, Fin.sum_univ_succ,
      pow_succ, Matrix.mul_apply]; ring

/-- The `3`-map of `𝔟_2` over a field of characteristic `3`, the coordinates of `x^3`. -/
example (F : Type*) [Field F] [CharP F 3] :
    triangularLiePMap 2 false 3 F ⟨0, by decide⟩ = X (⟨0, by decide⟩ : Fin (TriangularLieAlgebras.dim 2 false)) * X (⟨1, by decide⟩ : Fin (TriangularLieAlgebras.dim 2 false)) ^ 2 ∧
    triangularLiePMap 2 false 3 F ⟨1, by decide⟩ = X (⟨1, by decide⟩ : Fin (TriangularLieAlgebras.dim 2 false)) ^ 3 := by
  have hp : TriangularLieAlgebras.pairs 2 = [(0, 1)] := by decide
  have hu : (Finset.univ : Finset (Fin (TriangularLieAlgebras.dim 2 false))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  refine ⟨?_, ?_⟩ <;>
    simp [triangularLiePMap, TriangularLieAlgebras.coord, TriangularLieAlgebras.entry,
      TriangularLieAlgebras.basisMat, TriangularLieAlgebras.unitMat, hp, hu, Fin.sum_univ_succ,
      pow_succ, Matrix.mul_apply]; ring

/-- The `2`-map of `𝔫_3` over a field of characteristic `2`, the coordinates of `x^2`. -/
example (F : Type*) [Field F] [CharP F 2] :
    triangularLiePMap 3 true 2 F ⟨0, by decide⟩ = 0 ∧
    triangularLiePMap 3 true 2 F ⟨1, by decide⟩ = X (⟨0, by decide⟩ : Fin (TriangularLieAlgebras.dim 3 true)) * X (⟨2, by decide⟩ : Fin (TriangularLieAlgebras.dim 3 true)) ∧
    triangularLiePMap 3 true 2 F ⟨2, by decide⟩ = 0 := by
  have hp : TriangularLieAlgebras.pairs 3 = [(0, 1), (0, 2), (1, 2)] := by decide
  have hu : (Finset.univ : Finset (Fin (TriangularLieAlgebras.dim 3 true))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [triangularLiePMap, TriangularLieAlgebras.coord, TriangularLieAlgebras.entry,
      TriangularLieAlgebras.basisMat, TriangularLieAlgebras.unitMat, hp, hu, Fin.sum_univ_succ,
      pow_succ, Matrix.mul_apply]

/-- The coordinate at the index 0 of the `2`-map of `𝔟_3` over a field of characteristic two. -/
example (F : Type*) [Field F] [CharP F 2] :
    triangularLiePMap 3 false 2 F ⟨0, by decide⟩ = X (⟨0, by decide⟩ : Fin (TriangularLieAlgebras.dim 3 false)) * X (⟨4, by decide⟩ : Fin (TriangularLieAlgebras.dim 3 false)) := by
  have hp : TriangularLieAlgebras.pairs 3 = [(0, 1), (0, 2), (1, 2)] := by decide
  have hu : (Finset.univ : Finset (Fin (TriangularLieAlgebras.dim 3 false))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩} := by decide
  simp [triangularLiePMap, TriangularLieAlgebras.coord, TriangularLieAlgebras.entry,
    TriangularLieAlgebras.basisMat, TriangularLieAlgebras.unitMat, hp, hu, Fin.sum_univ_succ,
    pow_succ, Matrix.mul_apply]
  ring

/-- The coordinate at the index 1 of the `2`-map of `𝔟_3` over a field of characteristic two. -/
example (F : Type*) [Field F] [CharP F 2] :
    triangularLiePMap 3 false 2 F ⟨1, by decide⟩ = X (⟨0, by decide⟩ : Fin (TriangularLieAlgebras.dim 3 false)) * X (⟨2, by decide⟩ : Fin (TriangularLieAlgebras.dim 3 false)) + X (⟨1, by decide⟩ : Fin (TriangularLieAlgebras.dim 3 false)) * X (⟨3, by decide⟩ : Fin (TriangularLieAlgebras.dim 3 false)) + X (⟨1, by decide⟩ : Fin (TriangularLieAlgebras.dim 3 false)) * X (⟨4, by decide⟩ : Fin (TriangularLieAlgebras.dim 3 false)) := by
  have hp : TriangularLieAlgebras.pairs 3 = [(0, 1), (0, 2), (1, 2)] := by decide
  have hu : (Finset.univ : Finset (Fin (TriangularLieAlgebras.dim 3 false))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩} := by decide
  have h2 : (2 : MvPolynomial (Fin (TriangularLieAlgebras.dim 3 false)) F) = 0 := by
    rw [← map_ofNat (MvPolynomial.C (σ := Fin (TriangularLieAlgebras.dim 3 false))) 2,
      show (2 : F) = 0 by exact_mod_cast CharP.cast_eq_zero F 2, map_zero]
  simp [triangularLiePMap, TriangularLieAlgebras.coord, TriangularLieAlgebras.entry,
    TriangularLieAlgebras.basisMat, TriangularLieAlgebras.unitMat, hp, hu, Fin.sum_univ_succ,
    pow_succ, Matrix.mul_apply]
  linear_combination (-X (⟨1, by decide⟩ : Fin (TriangularLieAlgebras.dim 3 false)) * X (⟨4, by decide⟩ : Fin (TriangularLieAlgebras.dim 3 false))) * h2

/-- The coordinate at the index 2 of the `2`-map of `𝔟_3` over a field of characteristic two. -/
example (F : Type*) [Field F] [CharP F 2] :
    triangularLiePMap 3 false 2 F ⟨2, by decide⟩ = X (⟨2, by decide⟩ : Fin (TriangularLieAlgebras.dim 3 false)) * X (⟨3, by decide⟩ : Fin (TriangularLieAlgebras.dim 3 false)) := by
  have hp : TriangularLieAlgebras.pairs 3 = [(0, 1), (0, 2), (1, 2)] := by decide
  have hu : (Finset.univ : Finset (Fin (TriangularLieAlgebras.dim 3 false))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩} := by decide
  have h2 : (2 : MvPolynomial (Fin (TriangularLieAlgebras.dim 3 false)) F) = 0 := by
    rw [← map_ofNat (MvPolynomial.C (σ := Fin (TriangularLieAlgebras.dim 3 false))) 2,
      show (2 : F) = 0 by exact_mod_cast CharP.cast_eq_zero F 2, map_zero]
  simp [triangularLiePMap, TriangularLieAlgebras.coord, TriangularLieAlgebras.entry,
    TriangularLieAlgebras.basisMat, TriangularLieAlgebras.unitMat, hp, hu, Fin.sum_univ_succ,
    pow_succ, Matrix.mul_apply]
  linear_combination (-X (⟨2, by decide⟩ : Fin (TriangularLieAlgebras.dim 3 false)) * X (⟨3, by decide⟩ : Fin (TriangularLieAlgebras.dim 3 false))) * h2

/-- The coordinate at the index 3 of the `2`-map of `𝔟_3` over a field of characteristic two. -/
example (F : Type*) [Field F] [CharP F 2] :
    triangularLiePMap 3 false 2 F ⟨3, by decide⟩ = X (⟨3, by decide⟩ : Fin (TriangularLieAlgebras.dim 3 false)) ^ 2 := by
  have hp : TriangularLieAlgebras.pairs 3 = [(0, 1), (0, 2), (1, 2)] := by decide
  have hu : (Finset.univ : Finset (Fin (TriangularLieAlgebras.dim 3 false))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩} := by decide
  simp [triangularLiePMap, TriangularLieAlgebras.coord, TriangularLieAlgebras.entry,
    TriangularLieAlgebras.basisMat, TriangularLieAlgebras.unitMat, hp, hu, Fin.sum_univ_succ,
    pow_succ, Matrix.mul_apply]


/-- The coordinate at the index 4 of the `2`-map of `𝔟_3` over a field of characteristic two. -/
example (F : Type*) [Field F] [CharP F 2] :
    triangularLiePMap 3 false 2 F ⟨4, by decide⟩ = X (⟨4, by decide⟩ : Fin (TriangularLieAlgebras.dim 3 false)) ^ 2 := by
  have hp : TriangularLieAlgebras.pairs 3 = [(0, 1), (0, 2), (1, 2)] := by decide
  have hu : (Finset.univ : Finset (Fin (TriangularLieAlgebras.dim 3 false))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩} := by decide
  have h2 : (2 : MvPolynomial (Fin (TriangularLieAlgebras.dim 3 false)) F) = 0 := by
    rw [← map_ofNat (MvPolynomial.C (σ := Fin (TriangularLieAlgebras.dim 3 false))) 2,
      show (2 : F) = 0 by exact_mod_cast CharP.cast_eq_zero F 2, map_zero]
  simp [triangularLiePMap, TriangularLieAlgebras.coord, TriangularLieAlgebras.entry,
    TriangularLieAlgebras.basisMat, TriangularLieAlgebras.unitMat, hp, hu, Fin.sum_univ_succ,
    pow_succ, Matrix.mul_apply, Finset.sum_range_succ]
  linear_combination (X (⟨3, by decide⟩ : Fin (TriangularLieAlgebras.dim 3 false)) ^ 2 - X (⟨3, by decide⟩ : Fin (TriangularLieAlgebras.dim 3 false)) * X (⟨4, by decide⟩ : Fin (TriangularLieAlgebras.dim 3 false))) * h2

end Catalogue.Tests.TriangularLieAlgebras
