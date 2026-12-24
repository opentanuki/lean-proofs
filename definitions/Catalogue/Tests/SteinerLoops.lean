import Catalogue.SteinerLoopAlgebras
import Catalogue.SteinerQuasigroupAlgebras
import Mathlib.Data.ZMod.Basic

/-! Checks of the definitions of the Steiner loops and quasigroups and their algebras against the
records O000608, O000609, O000622, O000623, and the maps M002224 to M002226 and M002249 to M002251,
for the Fano plane on seven points and the affine plane of order three on nine points. The point `p`
has the label `p - 1`; the Fano plane has the lines `{x, y, x ⊕ y}` of nonzero three-bit numbers, and
the affine plane has the lines `{x, y, -x - y}` of `𝔽_3^2` with `(a, b)` labelled `3a + b`. The
expected tables were computed outside Lean from these blocks. -/

namespace Catalogue.Tests.SteinerLoops

open Catalogue OpenTanuki Structures

/-- The Steiner triple system of the Fano plane, as its table on the labels `0, …, 6`. -/
def fano : SteinerTable 7 where
  table := OpTable.ofFn (![![0, 2, 1, 4, 3, 6, 5], ![2, 1, 0, 5, 6, 3, 4], ![1, 0, 2, 6, 5, 4, 3], ![4, 5, 6, 3, 0, 1, 2], ![3, 6, 5, 0, 4, 2, 1], ![6, 3, 4, 1, 2, 5, 0], ![5, 4, 3, 2, 1, 0, 6]] : Fin 7 → Fin 7 → Fin 7)
  idempotent := by decide
  commutative := by decide
  cancel := by decide

/-- The Steiner triple system of the affine plane of order three, as its table on the labels `0, …, 8`. -/
def affinePlane : SteinerTable 9 where
  table := OpTable.ofFn (![![0, 2, 1, 6, 8, 7, 3, 5, 4], ![2, 1, 0, 8, 7, 6, 5, 4, 3], ![1, 0, 2, 7, 6, 8, 4, 3, 5], ![6, 8, 7, 3, 5, 4, 0, 2, 1], ![8, 7, 6, 5, 4, 3, 2, 1, 0], ![7, 6, 8, 4, 3, 5, 1, 0, 2], ![3, 5, 4, 0, 2, 1, 6, 8, 7], ![5, 4, 3, 2, 1, 0, 8, 7, 6], ![4, 3, 5, 1, 0, 2, 7, 6, 8]] : Fin 9 → Fin 9 → Fin 9)
  idempotent := by decide
  commutative := by decide
  cancel := by decide

/-- The table `T`. -/
def T : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7],
   [1, 0, 3, 2, 5, 4, 7, 6],
   [2, 3, 0, 1, 6, 7, 4, 5],
   [3, 2, 1, 0, 7, 6, 5, 4],
   [4, 5, 6, 7, 0, 1, 2, 3],
   [5, 4, 7, 6, 1, 0, 3, 2],
   [6, 7, 4, 5, 2, 3, 0, 1],
   [7, 6, 5, 4, 3, 2, 1, 0]]

/-- The table `TA`. -/
def TA : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
   [1, 0, 3, 2, 7, 9, 8, 4, 6, 5],
   [2, 3, 0, 1, 9, 8, 7, 6, 5, 4],
   [3, 2, 1, 0, 8, 7, 9, 5, 4, 6],
   [4, 7, 9, 8, 0, 6, 5, 1, 3, 2],
   [5, 9, 8, 7, 6, 0, 4, 3, 2, 1],
   [6, 8, 7, 9, 5, 4, 0, 2, 1, 3],
   [7, 4, 6, 5, 1, 3, 2, 0, 9, 8],
   [8, 6, 5, 4, 3, 2, 1, 9, 0, 7],
   [9, 5, 4, 6, 2, 1, 3, 8, 7, 0]]

/-- The table `Q`. -/
def Q : List (List ℕ) :=
  [[0, 2, 1, 4, 3, 6, 5],
   [2, 1, 0, 5, 6, 3, 4],
   [1, 0, 2, 6, 5, 4, 3],
   [4, 5, 6, 3, 0, 1, 2],
   [3, 6, 5, 0, 4, 2, 1],
   [6, 3, 4, 1, 2, 5, 0],
   [5, 4, 3, 2, 1, 0, 6]]

/-! The Steiner loop of the Fano plane is the elementary abelian group of order eight in the numbering
`e, 1, …, 7`, and the Steiner loop of the affine plane is not associative. -/

example : ∀ i j : Fin 8, (SteinerLoops.equiv fano ((SteinerLoops.equiv fano).symm i * (SteinerLoops.equiv fano).symm j) : ℕ) =
    (T.getD i []).getD j 0 := by
  decide

example : ∀ i j : Fin 10, (SteinerLoops.equiv affinePlane ((SteinerLoops.equiv affinePlane).symm i *
    (SteinerLoops.equiv affinePlane).symm j) : ℕ) = (TA.getD i []).getD j 0 := by
  decide

example : let L := (SteinerLoops.equiv affinePlane).symm
    (L 1 * L 2) * L 4 ≠ L 1 * (L 2 * L 4) := by
  decide

example : ∀ x y : SteinerLoops fano, Quasigroup.ldiv x y = x * y ∧ Quasigroup.rdiv x y = x * y := by
  decide

/-! The Steiner quasigroup of the Fano plane: idempotent, with the product of the blocks. -/

example : ∀ i j : Fin 7, ((SteinerQuasigroups.equiv fano) ((SteinerQuasigroups.equiv fano).symm i *
    (SteinerQuasigroups.equiv fano).symm j) : ℕ) = (Q.getD i []).getD j 0 := by
  decide

example : ∀ x y : SteinerQuasigroups fano, Quasigroup.ldiv x y = x * y ∧ Quasigroup.rdiv x y = x * y := by
  decide

/-! The Steiner loop algebra of the affine plane. -/

/-! Products of basis elements follow the table `TA`. -/

example (R : Type*) [CommRing R] : ∀ i j : Fin 10,
    SteinerLoopAlgebras.basis affinePlane R i * SteinerLoopAlgebras.basis affinePlane R j = SteinerLoopAlgebras.basis affinePlane R ⟨((TA.getD i []).getD j 0), by revert i j; decide⟩ := by
  intro i j
  rw [SteinerLoopAlgebras.basis, MagmaAlgebra.basis_mul_basis]
  congr 1
  revert i j
  decide

/-! The associator of the basis elements `1`, `2`, and `4` is not zero. -/

example (R : Type*) [CommRing R] :
    steinerLoopAlgebraAssociator affinePlane R (SteinerLoopAlgebras.basis affinePlane R 1) (SteinerLoopAlgebras.basis affinePlane R 2) (SteinerLoopAlgebras.basis affinePlane R 4) =
      SteinerLoopAlgebras.basis affinePlane R 8 - SteinerLoopAlgebras.basis affinePlane R 5 := by
  rw [steinerLoopAlgebraAssociator, MagmaAlgebra.associatorMap, Hypercomplex.associatorMap_apply, SteinerLoopAlgebras.basis,
    MagmaAlgebra.basis_mul_basis, MagmaAlgebra.basis_mul_basis, MagmaAlgebra.basis_mul_basis,
    MagmaAlgebra.basis_mul_basis]
  congr 2

/-! Squaring: at the coordinate vector `(1, 2, …, 10)` over `𝔽_7`, the square has the coordinates computed
from the table `TA`. -/

example : ∀ k : Fin 10, MvPolynomial.eval (fun i : Fin 10 => ((i : ℕ) + 1 : ZMod 7))
    (steinerLoopAlgebraSquaring affinePlane (ZMod 7) k) =
      ((∑ i : Fin 10, ∑ j : Fin 10,
        if ((TA.getD i []).getD j 0) = (k : ℕ) then (((i : ℕ) + 1) * ((j : ℕ) + 1) : ZMod 7) else 0)) := by
  intro k
  rw [steinerLoopAlgebraSquaring, MagmaAlgebra.eval_squaring]
  revert k
  decide

/-! The Steiner quasigroup algebra of the Fano plane. -/

/-! Products of basis elements follow the table `Q`. -/

example (R : Type*) [CommRing R] : ∀ i j : Fin 7,
    SteinerQuasigroupAlgebras.basis fano R i * SteinerQuasigroupAlgebras.basis fano R j = SteinerQuasigroupAlgebras.basis fano R ⟨((Q.getD i []).getD j 0), by revert i j; decide⟩ := by
  intro i j
  rw [SteinerQuasigroupAlgebras.basis, MagmaAlgebra.basis_mul_basis]
  congr 1
  revert i j
  decide

/-! The associator of the basis elements `0`, `0`, and `1` is not zero. -/

example (R : Type*) [CommRing R] :
    steinerQuasigroupAlgebraAssociator fano R (SteinerQuasigroupAlgebras.basis fano R 0) (SteinerQuasigroupAlgebras.basis fano R 0) (SteinerQuasigroupAlgebras.basis fano R 1) =
      SteinerQuasigroupAlgebras.basis fano R 2 - SteinerQuasigroupAlgebras.basis fano R 1 := by
  rw [steinerQuasigroupAlgebraAssociator, MagmaAlgebra.associatorMap, Hypercomplex.associatorMap_apply, SteinerQuasigroupAlgebras.basis,
    MagmaAlgebra.basis_mul_basis, MagmaAlgebra.basis_mul_basis, MagmaAlgebra.basis_mul_basis,
    MagmaAlgebra.basis_mul_basis]
  congr 2

/-! Squaring: at the coordinate vector `(1, 2, …, 7)` over `𝔽_7`, the square has the coordinates computed
from the table `Q`. -/

example : ∀ k : Fin 7, MvPolynomial.eval (fun i : Fin 7 => ((i : ℕ) + 1 : ZMod 7))
    (steinerQuasigroupAlgebraSquaring fano (ZMod 7) k) =
      ((∑ i : Fin 7, ∑ j : Fin 7,
        if ((Q.getD i []).getD j 0) = (k : ℕ) then (((i : ℕ) + 1) * ((j : ℕ) + 1) : ZMod 7) else 0)) := by
  intro k
  rw [steinerQuasigroupAlgebraSquaring, MagmaAlgebra.eval_squaring]
  revert k
  decide

end Catalogue.Tests.SteinerLoops
