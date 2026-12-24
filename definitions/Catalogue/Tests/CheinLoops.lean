import Catalogue.CheinLoopAlgebras
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.ZMod.Basic

/-! Checks of the definitions of the Chein loops and their algebras against the records O000602,
O000603, and M002206 to M002211, for the Chein loop `M(S_3, 2)` of order twelve, with `S_3` realized
as the dihedral group of order six numbered `r 0, r 1, r 2, sr 0, sr 1, sr 2`. The expected tables of
the product and the divisions were computed outside Lean from the record's product rule. -/

namespace Catalogue.Tests.CheinLoops

open Catalogue OpenTanuki Structures

/-- The numbering `r 0, r 1, r 2, sr 0, sr 1, sr 2` of the dihedral group of order six. -/
def e : DihedralGroup 3 ≃ Fin 6 := DihedralGroup.equivSum.trans finSumFinEquiv

/-- The numbering of `M(S_3, 2)`. -/
def E : CheinLoops (DihedralGroup 3) ≃ Fin 12 := CheinLoops.equiv e

/-- The product table of `M(S_3, 2)` in the numbering `E`. -/
def T : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 2, 0, 5, 3, 4, 7, 8, 6, 10, 11, 9],
   [2, 0, 1, 4, 5, 3, 8, 6, 7, 11, 9, 10], [3, 4, 5, 0, 1, 2, 9, 11, 10, 6, 8, 7],
   [4, 5, 3, 2, 0, 1, 10, 9, 11, 7, 6, 8], [5, 3, 4, 1, 2, 0, 11, 10, 9, 8, 7, 6],
   [6, 8, 7, 9, 10, 11, 0, 2, 1, 3, 4, 5], [7, 6, 8, 11, 9, 10, 1, 0, 2, 4, 5, 3],
   [8, 7, 6, 10, 11, 9, 2, 1, 0, 5, 3, 4], [9, 11, 10, 6, 7, 8, 3, 4, 5, 0, 2, 1],
   [10, 9, 11, 8, 6, 7, 4, 5, 3, 1, 0, 2], [11, 10, 9, 7, 8, 6, 5, 3, 4, 2, 1, 0]]

/-- The left division table of `M(S_3, 2)`: the entry in row `a` and column `b` is `a \ b`. -/
def LD : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 0, 1, 4, 5, 3, 8, 6, 7, 11, 9, 10],
   [1, 2, 0, 5, 3, 4, 7, 8, 6, 10, 11, 9], [3, 4, 5, 0, 1, 2, 9, 11, 10, 6, 8, 7],
   [4, 5, 3, 2, 0, 1, 10, 9, 11, 7, 6, 8], [5, 3, 4, 1, 2, 0, 11, 10, 9, 8, 7, 6],
   [6, 8, 7, 9, 10, 11, 0, 2, 1, 3, 4, 5], [7, 6, 8, 11, 9, 10, 1, 0, 2, 4, 5, 3],
   [8, 7, 6, 10, 11, 9, 2, 1, 0, 5, 3, 4], [9, 11, 10, 6, 7, 8, 3, 4, 5, 0, 2, 1],
   [10, 9, 11, 8, 6, 7, 4, 5, 3, 1, 0, 2], [11, 10, 9, 7, 8, 6, 5, 3, 4, 2, 1, 0]]

/-- The right division table of `M(S_3, 2)`: the entry in row `a` and column `b` is `a / b`. -/
def RD : List (List ℕ) :=
  [[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 0, 2, 5, 3, 4, 7, 8, 6, 10, 11, 9],
   [2, 1, 0, 4, 5, 3, 8, 6, 7, 11, 9, 10], [3, 5, 4, 0, 1, 2, 9, 11, 10, 6, 8, 7],
   [4, 3, 5, 2, 0, 1, 10, 9, 11, 7, 6, 8], [5, 4, 3, 1, 2, 0, 11, 10, 9, 8, 7, 6],
   [6, 7, 8, 9, 10, 11, 0, 2, 1, 3, 4, 5], [7, 8, 6, 11, 9, 10, 1, 0, 2, 4, 5, 3],
   [8, 6, 7, 10, 11, 9, 2, 1, 0, 5, 3, 4], [9, 10, 11, 6, 7, 8, 3, 4, 5, 0, 2, 1],
   [10, 11, 9, 8, 6, 7, 4, 5, 3, 1, 0, 2], [11, 9, 10, 7, 8, 6, 5, 3, 4, 2, 1, 0]]

/-! The product and the divisions of `M(S_3, 2)` in the numbering `E`. -/

example : ∀ i j : Fin 12, (E (E.symm i * E.symm j) : ℕ) = (T.getD i []).getD j 0 := by
  decide

example : ∀ i j : Fin 12, (E (Quasigroup.ldiv (E.symm i) (E.symm j)) : ℕ) = (LD.getD i []).getD j 0 := by
  decide

example : ∀ i j : Fin 12, (E (Quasigroup.rdiv (E.symm i) (E.symm j)) : ℕ) = (RD.getD i []).getD j 0 := by
  decide

/-! The numbering lists `(g, 0)` before `(g, 1)`, and the identity is `(1, 0)` with index `0`. -/

example : E (DihedralGroup.sr 1, true) = 10 ∧ E (DihedralGroup.r 2, false) = 2 ∧ E 1 = 0 := by
  decide

/-! The loop is not associative: the elements numbered `1`, `3`, `6` give different products. -/

example : (E.symm 1 * E.symm 3) * E.symm 6 ≠ E.symm 1 * (E.symm 3 * E.symm 6) := by
  decide

/-! The algebra `R[M(S_3, 2)]`: products of basis elements follow the table `T`. -/

example (R : Type*) [CommRing R] : ∀ i j : Fin 12,
    CheinLoopAlgebras.basis (DihedralGroup 3) R e i * CheinLoopAlgebras.basis (DihedralGroup 3) R e j =
      CheinLoopAlgebras.basis (DihedralGroup 3) R e ⟨(T.getD i []).getD j 0, by revert i j; decide⟩ := by
  intro i j
  rw [CheinLoopAlgebras.basis, MagmaAlgebra.basis_mul_basis]
  congr 1
  revert i j
  decide

/-! The left and right divisions of the algebra on basis elements follow the tables `LD` and `RD`. -/

example (R : Type*) [CommRing R] : ∀ i j : Fin 12,
    cheinLoopAlgebraLeftDivision (DihedralGroup 3) R (CheinLoopAlgebras.basis (DihedralGroup 3) R e i)
      (CheinLoopAlgebras.basis (DihedralGroup 3) R e j) =
      CheinLoopAlgebras.basis (DihedralGroup 3) R e ⟨(LD.getD i []).getD j 0, by revert i j; decide⟩ := by
  intro i j
  rw [cheinLoopAlgebraLeftDivision, quasigroupLeftDivision, CheinLoopAlgebras.basis, bilinearExtension_basis]
  congr 1
  revert i j
  decide

example (R : Type*) [CommRing R] : ∀ i j : Fin 12,
    cheinLoopAlgebraRightDivision (DihedralGroup 3) R (CheinLoopAlgebras.basis (DihedralGroup 3) R e i)
      (CheinLoopAlgebras.basis (DihedralGroup 3) R e j) =
      CheinLoopAlgebras.basis (DihedralGroup 3) R e ⟨(RD.getD i []).getD j 0, by revert i j; decide⟩ := by
  intro i j
  rw [cheinLoopAlgebraRightDivision, quasigroupRightDivision, CheinLoopAlgebras.basis, bilinearExtension_basis]
  congr 1
  revert i j
  decide

/-! The commutator and the associator on basis elements: `[b_1, b_3] = b_5 - b_4` and
`(b_1, b_3, b_6) = b_11 - b_10`. -/

example (R : Type*) [CommRing R] :
    cheinLoopAlgebraCommutator (DihedralGroup 3) R (CheinLoopAlgebras.basis (DihedralGroup 3) R e 1)
      (CheinLoopAlgebras.basis (DihedralGroup 3) R e 3) =
      CheinLoopAlgebras.basis (DihedralGroup 3) R e 5 - CheinLoopAlgebras.basis (DihedralGroup 3) R e 4 := by
  rw [cheinLoopAlgebraCommutator, MagmaAlgebra.commutatorMap_apply, CheinLoopAlgebras.basis,
    MagmaAlgebra.basis_mul_basis, MagmaAlgebra.basis_mul_basis]
  congr 2

example (R : Type*) [CommRing R] :
    cheinLoopAlgebraAssociator (DihedralGroup 3) R (CheinLoopAlgebras.basis (DihedralGroup 3) R e 1)
      (CheinLoopAlgebras.basis (DihedralGroup 3) R e 3) (CheinLoopAlgebras.basis (DihedralGroup 3) R e 6) =
      CheinLoopAlgebras.basis (DihedralGroup 3) R e 11 - CheinLoopAlgebras.basis (DihedralGroup 3) R e 10 := by
  rw [cheinLoopAlgebraAssociator, MagmaAlgebra.associatorMap, Hypercomplex.associatorMap_apply,
    CheinLoopAlgebras.basis, MagmaAlgebra.basis_mul_basis, MagmaAlgebra.basis_mul_basis,
    MagmaAlgebra.basis_mul_basis, MagmaAlgebra.basis_mul_basis]
  congr 2

/-! Squaring: at the coordinate vector `(1, 2, …, 12)` over `𝔽_7`, the square has the coordinates
computed from the table `T`. -/

example : ∀ k : Fin 12, MvPolynomial.eval (fun i : Fin 12 => ((i : ℕ) + 1 : ZMod 7))
    (cheinLoopAlgebraSquaring (DihedralGroup 3) (ZMod 7) e k) =
      ((∑ i : Fin 12, ∑ j : Fin 12,
        if (T.getD i []).getD j 0 = (k : ℕ) then (((i : ℕ) + 1) * ((j : ℕ) + 1) : ZMod 7) else 0)) := by
  intro k
  rw [cheinLoopAlgebraSquaring, MagmaAlgebra.eval_squaring]
  revert k
  decide

end Catalogue.Tests.CheinLoops
