import Catalogue.CodeLoopAlgebras
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi

/-! Checks of the definitions of the code loops and their algebras against the records O000604,
O000605, and the maps M002212 to M002217, for the doubly even simplex code of length seven and
dimension three, with the basis `1000111`, `0101011`, `0011101`, and the factor set of the record of
code loops built from this basis. The expected tables were computed outside Lean from the factor set,
and the conditions on the factor set are checked here on all codewords. -/

namespace Catalogue.Tests.CodeLoops

open Catalogue OpenTanuki Structures

/-- The eight codewords of the simplex code, numbered by their coordinates `x₁ + 2x₂ + 4x₃` in the
basis. -/
def words : List (Fin 7 → ZMod 2) :=
  [![0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 1, 1], ![0, 1, 0, 1, 0, 1, 1], ![1, 1, 0, 1, 1, 0, 0], ![0, 0, 1, 1, 1, 0, 1], ![1, 0, 1, 1, 0, 1, 0], ![0, 1, 1, 0, 1, 1, 0], ![1, 1, 1, 0, 0, 0, 1]]

/-- The basis `1000111`, `0101011`, `0011101` of the simplex code. -/
def B : Fin 3 → Fin 7 → ZMod 2 := ![![1, 0, 0, 0, 1, 1, 1], ![0, 1, 0, 1, 0, 1, 1], ![0, 0, 1, 1, 1, 0, 1]]

/-- The encoding `y ↦ Σ y_i b_i` of coordinates as codewords. -/
def enc : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 7 → ZMod 2) where
  toFun y c := ∑ i, y i * B i c
  map_add' y z := by funext c; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r y := by funext c; simp [Finset.mul_sum, mul_assoc]

/-- The simplex code, the image of the encoding. -/
def simplex : Submodule (ZMod 2) (Fin 7 → ZMod 2) := LinearMap.range enc

instance : DecidablePred (· ∈ simplex) := fun v =>
  decidable_of_iff (∃ y, enc y = v) LinearMap.mem_range.symm

/-- The codewords are the eight words of `words`. -/
example : ∀ y : Fin 3 → ZMod 2, enc y ∈ words := by
  decide +kernel

/-- The simplex code is doubly even. -/
theorem doublyEven : IsDoublyEven simplex := by
  unfold IsDoublyEven binarySupport
  decide

/-- The factor set `θ(x, y) = Σ x_i y_i + Σ_{i<j} x_i y_j + x_1 x_2 y_3 + x_1 x_3 y_2 + x_2 x_3 y_1` of
the record, in the coordinates `x_i`, the first three entries of a codeword. -/
def θ (x y : simplex) : ZMod 2 :=
  let x1 := x.val 0; let x2 := x.val 1; let x3 := x.val 2
  let y1 := y.val 0; let y2 := y.val 1; let y3 := y.val 2
  x1 * y1 + x2 * y2 + x3 * y3 + x1 * y2 + x1 * y3 + x2 * y3 + x1 * x2 * y3 + x1 * x3 * y2 + x2 * x3 * y1

/-- The factor set satisfies the square, commutator, and associator conditions. -/
def factorSet : CodeFactorSet simplex where
  value := θ
  zero_left := by decide
  zero_right := by decide
  square := by unfold binarySupport; decide
  commutator := by unfold binarySupport; decide
  associator := by unfold binarySupport; decide

/-- The numbering of the codewords by `x₁ + 2x₂ + 4x₃`. -/
def e : simplex ≃ Fin (2 ^ 3) where
  toFun x := ⟨(x.val 0).val + 2 * (x.val 1).val + 4 * (x.val 2).val, by
    have h0 := ZMod.val_lt (x.val 0); have h1 := ZMod.val_lt (x.val 1); have h2 := ZMod.val_lt (x.val 2)
    omega⟩
  invFun i := ⟨words.getD i 0, by revert i; decide⟩
  left_inv := by decide
  right_inv := by decide

/-- The product table of the code loop in the numbering `CodeLoops.equiv`. -/
def T : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
   [1, 8, 11, 2, 13, 4, 7, 14, 9, 0, 3, 10, 5, 12, 15, 6],
   [2, 3, 8, 9, 14, 15, 4, 5, 10, 11, 0, 1, 6, 7, 12, 13],
   [3, 10, 1, 8, 15, 6, 13, 4, 11, 2, 9, 0, 7, 14, 5, 12],
   [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3],
   [5, 12, 7, 14, 1, 8, 3, 10, 13, 4, 15, 6, 9, 0, 11, 2],
   [6, 15, 12, 5, 2, 11, 8, 1, 14, 7, 4, 13, 10, 3, 0, 9],
   [7, 6, 13, 12, 3, 2, 9, 8, 15, 14, 5, 4, 11, 10, 1, 0],
   [8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7],
   [9, 0, 3, 10, 5, 12, 15, 6, 1, 8, 11, 2, 13, 4, 7, 14],
   [10, 11, 0, 1, 6, 7, 12, 13, 2, 3, 8, 9, 14, 15, 4, 5],
   [11, 2, 9, 0, 7, 14, 5, 12, 3, 10, 1, 8, 15, 6, 13, 4],
   [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
   [13, 4, 15, 6, 9, 0, 11, 2, 5, 12, 7, 14, 1, 8, 3, 10],
   [14, 7, 4, 13, 10, 3, 0, 9, 6, 15, 12, 5, 2, 11, 8, 1],
   [15, 14, 5, 4, 11, 10, 1, 0, 7, 6, 13, 12, 3, 2, 9, 8]]

/-- The left division table of the code loop. -/
def LD : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
   [9, 0, 3, 10, 5, 12, 15, 6, 1, 8, 11, 2, 13, 4, 7, 14],
   [10, 11, 0, 1, 6, 7, 12, 13, 2, 3, 8, 9, 14, 15, 4, 5],
   [11, 2, 9, 0, 7, 14, 5, 12, 3, 10, 1, 8, 15, 6, 13, 4],
   [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
   [13, 4, 15, 6, 9, 0, 11, 2, 5, 12, 7, 14, 1, 8, 3, 10],
   [14, 7, 4, 13, 10, 3, 0, 9, 6, 15, 12, 5, 2, 11, 8, 1],
   [15, 14, 5, 4, 11, 10, 1, 0, 7, 6, 13, 12, 3, 2, 9, 8],
   [8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7],
   [1, 8, 11, 2, 13, 4, 7, 14, 9, 0, 3, 10, 5, 12, 15, 6],
   [2, 3, 8, 9, 14, 15, 4, 5, 10, 11, 0, 1, 6, 7, 12, 13],
   [3, 10, 1, 8, 15, 6, 13, 4, 11, 2, 9, 0, 7, 14, 5, 12],
   [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3],
   [5, 12, 7, 14, 1, 8, 3, 10, 13, 4, 15, 6, 9, 0, 11, 2],
   [6, 15, 12, 5, 2, 11, 8, 1, 14, 7, 4, 13, 10, 3, 0, 9],
   [7, 6, 13, 12, 3, 2, 9, 8, 15, 14, 5, 4, 11, 10, 1, 0]]

/-- The right division table of the code loop. -/
def RD : List (List ℕ) :=
  [[0, 9, 10, 11, 12, 13, 14, 15, 8, 1, 2, 3, 4, 5, 6, 7],
   [1, 0, 3, 10, 5, 12, 15, 6, 9, 8, 11, 2, 13, 4, 7, 14],
   [2, 11, 0, 1, 6, 7, 12, 13, 10, 3, 8, 9, 14, 15, 4, 5],
   [3, 2, 9, 0, 7, 14, 5, 12, 11, 10, 1, 8, 15, 6, 13, 4],
   [4, 13, 14, 15, 0, 1, 2, 3, 12, 5, 6, 7, 8, 9, 10, 11],
   [5, 4, 15, 6, 9, 0, 11, 2, 13, 12, 7, 14, 1, 8, 3, 10],
   [6, 7, 4, 13, 10, 3, 0, 9, 14, 15, 12, 5, 2, 11, 8, 1],
   [7, 14, 5, 4, 11, 10, 1, 0, 15, 6, 13, 12, 3, 2, 9, 8],
   [8, 1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15],
   [9, 8, 11, 2, 13, 4, 7, 14, 1, 0, 3, 10, 5, 12, 15, 6],
   [10, 3, 8, 9, 14, 15, 4, 5, 2, 11, 0, 1, 6, 7, 12, 13],
   [11, 10, 1, 8, 15, 6, 13, 4, 3, 2, 9, 0, 7, 14, 5, 12],
   [12, 5, 6, 7, 8, 9, 10, 11, 4, 13, 14, 15, 0, 1, 2, 3],
   [13, 12, 7, 14, 1, 8, 3, 10, 5, 4, 15, 6, 9, 0, 11, 2],
   [14, 15, 12, 5, 2, 11, 8, 1, 6, 7, 4, 13, 10, 3, 0, 9],
   [15, 6, 13, 12, 3, 2, 9, 8, 7, 14, 5, 4, 11, 10, 1, 0]]

/-! The product and the divisions of the code loop of order sixteen. -/

example : ∀ i j : Fin (2 ^ (3 + 1)), (CodeLoops.equiv doublyEven factorSet e ((CodeLoops.equiv doublyEven factorSet e).symm i *
    (CodeLoops.equiv doublyEven factorSet e).symm j) : ℕ) = (T.getD i []).getD j 0 := by
  decide

example : ∀ i j : Fin (2 ^ (3 + 1)), (CodeLoops.equiv doublyEven factorSet e (Quasigroup.ldiv
    ((CodeLoops.equiv doublyEven factorSet e).symm i) ((CodeLoops.equiv doublyEven factorSet e).symm j)) : ℕ) =
      (LD.getD i []).getD j 0 := by
  decide

/-! The algebra of the code loop. -/

/-! Products of basis elements follow the table `T`. -/

example (R : Type*) [CommRing R] : ∀ i j : Fin (2 ^ (3 + 1)),
    CodeLoopAlgebras.basis doublyEven factorSet R e i * CodeLoopAlgebras.basis doublyEven factorSet R e j = CodeLoopAlgebras.basis doublyEven factorSet R e ⟨((T.getD i []).getD j 0), by revert i j; decide⟩ := by
  intro i j
  rw [CodeLoopAlgebras.basis, MagmaAlgebra.basis_mul_basis]
  congr 1
  revert i j
  decide

/-! The left division of the algebra on basis elements follows the table `LD`. -/

example (R : Type*) [CommRing R] : ∀ i j : Fin (2 ^ (3 + 1)),
    codeLoopAlgebraLeftDivision doublyEven factorSet R (CodeLoopAlgebras.basis doublyEven factorSet R e i) (CodeLoopAlgebras.basis doublyEven factorSet R e j) = CodeLoopAlgebras.basis doublyEven factorSet R e ⟨((LD.getD i []).getD j 0), by revert i j; decide⟩ := by
  intro i j
  rw [codeLoopAlgebraLeftDivision, quasigroupLeftDivision, CodeLoopAlgebras.basis, bilinearExtension_basis]
  congr 1
  revert i j
  decide

/-! The right division of the algebra on basis elements follows the table `RD`. -/

example (R : Type*) [CommRing R] : ∀ i j : Fin (2 ^ (3 + 1)),
    codeLoopAlgebraRightDivision doublyEven factorSet R (CodeLoopAlgebras.basis doublyEven factorSet R e i) (CodeLoopAlgebras.basis doublyEven factorSet R e j) = CodeLoopAlgebras.basis doublyEven factorSet R e ⟨((RD.getD i []).getD j 0), by revert i j; decide⟩ := by
  intro i j
  rw [codeLoopAlgebraRightDivision, quasigroupRightDivision, CodeLoopAlgebras.basis, bilinearExtension_basis]
  congr 1
  revert i j
  decide

/-! The commutator of the basis elements `1` and `2`. -/

example (R : Type*) [CommRing R] :
    codeLoopAlgebraCommutator doublyEven factorSet R (CodeLoopAlgebras.basis doublyEven factorSet R e 1) (CodeLoopAlgebras.basis doublyEven factorSet R e 2) = CodeLoopAlgebras.basis doublyEven factorSet R e 11 - CodeLoopAlgebras.basis doublyEven factorSet R e 3 := by
  rw [codeLoopAlgebraCommutator, MagmaAlgebra.commutatorMap_apply, CodeLoopAlgebras.basis]
  simp only [MagmaAlgebra.basis_mul_basis]
  congr 2

/-! The associator of the basis elements `1`, `2`, and `4` is not zero. -/

example (R : Type*) [CommRing R] :
    codeLoopAlgebraAssociator doublyEven factorSet R (CodeLoopAlgebras.basis doublyEven factorSet R e 1) (CodeLoopAlgebras.basis doublyEven factorSet R e 2) (CodeLoopAlgebras.basis doublyEven factorSet R e 4) =
      CodeLoopAlgebras.basis doublyEven factorSet R e 7 - CodeLoopAlgebras.basis doublyEven factorSet R e 15 := by
  rw [codeLoopAlgebraAssociator, MagmaAlgebra.associatorMap, Hypercomplex.associatorMap_apply, CodeLoopAlgebras.basis]
  simp only [MagmaAlgebra.basis_mul_basis]
  congr 2

/-! Squaring: at the coordinate vector `(1, 2, …, 16)` over `𝔽_7`, the square has the coordinates computed
from the table `T`. -/

example : ∀ k : Fin (2 ^ (3 + 1)), MvPolynomial.eval (fun i : Fin (2 ^ (3 + 1)) => ((i : ℕ) + 1 : ZMod 7))
    (codeLoopAlgebraSquaring doublyEven factorSet (ZMod 7) e k) =
      ((∑ i : Fin (2 ^ (3 + 1)), ∑ j : Fin (2 ^ (3 + 1)),
        if ((T.getD i []).getD j 0) = (k : ℕ) then (((i : ℕ) + 1) * ((j : ℕ) + 1) : ZMod 7) else 0)) := by
  intro k
  rw [codeLoopAlgebraSquaring, MagmaAlgebra.eval_squaring]
  revert k
  decide

end Catalogue.Tests.CodeLoops
