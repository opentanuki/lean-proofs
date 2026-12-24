import Catalogue.AffineQuasigroupAlgebras
import Mathlib.Data.ZMod.Basic

/-! Checks of the definitions of the affine quasigroups and their algebras against the records
O000620, O000621, and the maps M002243 to M002248, for the affine quasigroup `x · y = 2x + 3y + 1`
on `ℤ/5`. The expected tables were computed outside Lean from this formula. -/

namespace Catalogue.Tests.AffineQuasigroups

open Catalogue OpenTanuki Structures

/-- The unit `2` of `ℤ/5`, with inverse `3`. -/
def a : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

/-- The unit `3` of `ℤ/5`, with inverse `2`. -/
def b : (ZMod 5)ˣ := ⟨3, 2, by decide, by decide⟩

/-- The numbering of `ℤ/5` by the residues `0, …, 4`. -/
def e : ZMod 5 ≃ Fin 5 := Equiv.refl _

/-- The product table of `Aff(ℤ/5; 2, 3, 1)`. -/
def T : List (List ℕ) :=
  [[1, 4, 2, 0, 3],
   [3, 1, 4, 2, 0],
   [0, 3, 1, 4, 2],
   [2, 0, 3, 1, 4],
   [4, 2, 0, 3, 1]]

/-- The left division table of `Aff(ℤ/5; 2, 3, 1)`. -/
def LD : List (List ℕ) :=
  [[3, 0, 2, 4, 1],
   [4, 1, 3, 0, 2],
   [0, 2, 4, 1, 3],
   [1, 3, 0, 2, 4],
   [2, 4, 1, 3, 0]]

/-- The right division table of `Aff(ℤ/5; 2, 3, 1)`. -/
def RD : List (List ℕ) :=
  [[2, 3, 4, 0, 1],
   [0, 1, 2, 3, 4],
   [3, 4, 0, 1, 2],
   [1, 2, 3, 4, 0],
   [4, 0, 1, 2, 3]]

/-! The product and the divisions of the quasigroup. -/

example : ∀ i j : Fin 5, (AffineQuasigroups.equiv a b (1 : ZMod 5) e ((AffineQuasigroups.equiv a b (1 : ZMod 5) e).symm i *
    (AffineQuasigroups.equiv a b (1 : ZMod 5) e).symm j) : ℕ) = (T.getD i []).getD j 0 := by
  decide

example : ∀ i j : Fin 5, (AffineQuasigroups.equiv a b (1 : ZMod 5) e (Quasigroup.ldiv
    ((AffineQuasigroups.equiv a b (1 : ZMod 5) e).symm i) ((AffineQuasigroups.equiv a b (1 : ZMod 5) e).symm j)) : ℕ) =
      (LD.getD i []).getD j 0 := by
  decide

example : ∀ i j : Fin 5, (AffineQuasigroups.equiv a b (1 : ZMod 5) e (Quasigroup.rdiv
    ((AffineQuasigroups.equiv a b (1 : ZMod 5) e).symm i) ((AffineQuasigroups.equiv a b (1 : ZMod 5) e).symm j)) : ℕ) =
      (RD.getD i []).getD j 0 := by
  decide

/-! The algebra of the quasigroup. -/

/-! Products of basis elements follow the table `T`. -/

example (R : Type*) [CommRing R] : ∀ i j : Fin 5,
    AffineQuasigroupAlgebras.basis (ZMod 5) a b 1 R e i * AffineQuasigroupAlgebras.basis (ZMod 5) a b 1 R e j = AffineQuasigroupAlgebras.basis (ZMod 5) a b 1 R e ⟨((T.getD i []).getD j 0), by revert i j; decide⟩ := by
  intro i j
  rw [AffineQuasigroupAlgebras.basis, MagmaAlgebra.basis_mul_basis]
  congr 1
  revert i j
  decide

/-! The left division of the algebra on basis elements follows the table `LD`. -/

example (R : Type*) [CommRing R] : ∀ i j : Fin 5,
    affineQuasigroupAlgebraLeftDivision (ZMod 5) a b 1 R (AffineQuasigroupAlgebras.basis (ZMod 5) a b 1 R e i) (AffineQuasigroupAlgebras.basis (ZMod 5) a b 1 R e j) = AffineQuasigroupAlgebras.basis (ZMod 5) a b 1 R e ⟨((LD.getD i []).getD j 0), by revert i j; decide⟩ := by
  intro i j
  rw [affineQuasigroupAlgebraLeftDivision, quasigroupLeftDivision, AffineQuasigroupAlgebras.basis, bilinearExtension_basis]
  congr 1
  revert i j
  decide

/-! The right division of the algebra on basis elements follows the table `RD`. -/

example (R : Type*) [CommRing R] : ∀ i j : Fin 5,
    affineQuasigroupAlgebraRightDivision (ZMod 5) a b 1 R (AffineQuasigroupAlgebras.basis (ZMod 5) a b 1 R e i) (AffineQuasigroupAlgebras.basis (ZMod 5) a b 1 R e j) = AffineQuasigroupAlgebras.basis (ZMod 5) a b 1 R e ⟨((RD.getD i []).getD j 0), by revert i j; decide⟩ := by
  intro i j
  rw [affineQuasigroupAlgebraRightDivision, quasigroupRightDivision, AffineQuasigroupAlgebras.basis, bilinearExtension_basis]
  congr 1
  revert i j
  decide

/-! The commutator of the basis elements `0` and `1`. -/

example (R : Type*) [CommRing R] :
    affineQuasigroupAlgebraCommutator (ZMod 5) a b 1 R (AffineQuasigroupAlgebras.basis (ZMod 5) a b 1 R e 0) (AffineQuasigroupAlgebras.basis (ZMod 5) a b 1 R e 1) = AffineQuasigroupAlgebras.basis (ZMod 5) a b 1 R e 4 - AffineQuasigroupAlgebras.basis (ZMod 5) a b 1 R e 3 := by
  rw [affineQuasigroupAlgebraCommutator, MagmaAlgebra.commutatorMap_apply, AffineQuasigroupAlgebras.basis]
  simp only [MagmaAlgebra.basis_mul_basis]
  congr 2

/-! The associator of the basis elements `0`, `0`, and `0` is not zero. -/

example (R : Type*) [CommRing R] :
    affineQuasigroupAlgebraAssociator (ZMod 5) a b 1 R (AffineQuasigroupAlgebras.basis (ZMod 5) a b 1 R e 0) (AffineQuasigroupAlgebras.basis (ZMod 5) a b 1 R e 0) (AffineQuasigroupAlgebras.basis (ZMod 5) a b 1 R e 0) =
      AffineQuasigroupAlgebras.basis (ZMod 5) a b 1 R e 3 - AffineQuasigroupAlgebras.basis (ZMod 5) a b 1 R e 4 := by
  rw [affineQuasigroupAlgebraAssociator, MagmaAlgebra.associatorMap, Hypercomplex.associatorMap_apply, AffineQuasigroupAlgebras.basis]
  simp only [MagmaAlgebra.basis_mul_basis]
  congr 2

/-! Squaring: at the coordinate vector `(1, 2, …, 5)` over `𝔽_7`, the square has the coordinates computed
from the table `T`. -/

example : ∀ k : Fin 5, MvPolynomial.eval (fun i : Fin 5 => ((i : ℕ) + 1 : ZMod 7))
    (affineQuasigroupAlgebraSquaring (ZMod 5) a b 1 (ZMod 7) e k) =
      ((∑ i : Fin 5, ∑ j : Fin 5,
        if ((T.getD i []).getD j 0) = (k : ℕ) then (((i : ℕ) + 1) * ((j : ℕ) + 1) : ZMod 7) else 0)) := by
  intro k
  rw [affineQuasigroupAlgebraSquaring, MagmaAlgebra.eval_squaring]
  revert k
  decide

end Catalogue.Tests.AffineQuasigroups
