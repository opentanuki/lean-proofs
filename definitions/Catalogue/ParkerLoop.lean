import Catalogue.CodeLoops
import Catalogue.Support.CodeLoops
import Mathlib.Algebra.BigOperators.Fin

/-! The Parker loop: O000606 (Parker loop).

The extended binary Golay code is the span `golayCode` of the twelve rows `b_1, …, b_12` of the
generator matrix `(I_12 | A)` of the record, `golayMatrix`, whose rows are numbered from `0`. The
Parker loop is the code loop of this code with the factor set of the record of code loops built
from these rows (`codeFactorSetOfRows`), whose conditions follow from three checks on the matrix:
its first twelve columns form the identity, its rows have weights divisible by four, and its rows
meet one another in even numbers of coordinates. The numbering `ParkerLoop.equiv` gives `(s, x)`,
with `x = Σ_i x_i b_i`, the index `4096 s + Σ_i x_i 2^i`. -/

namespace Catalogue

open OpenTanuki Structures

namespace ParkerLoop

/-- The generator matrix `(I_12 | A)` of the extended binary Golay code of the record: row `i + 1` of
`A`, for `0 ≤ i ≤ 10`, is `1` followed by the indicator vector of `{j : j - i mod 11 ∈ {0, 1, 3, 4, 5, 9}}`,
and the first row of `A` is `(0, 1, …, 1)`. -/
def golayMatrix : Fin 12 → Fin 24 → ZMod 2 :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1]]

/-- The first twelve columns of the generator matrix form the identity matrix. -/
theorem golayMatrix_systematic : ∀ i j : Fin 12,
    golayMatrix j (Fin.castLE (by norm_num) i) = if j = i then 1 else 0 := by
  decide

/-- Every row of the generator matrix has weight divisible by four. -/
theorem golayMatrix_rows : ∀ i, 4 ∣ (binarySupport (golayMatrix i)).card := by
  decide

/-- Every two rows of the generator matrix meet in an even number of coordinates. -/
theorem golayMatrix_even : ∀ i l, tripleForm (golayMatrix i) (golayMatrix i) (golayMatrix l) = 0 := by
  decide

/-- The extended binary Golay code, the span of the rows of `golayMatrix`. -/
abbrev golayCode : Submodule (ZMod 2) (Fin 24 → ZMod 2) := codeOfBasis golayMatrix

/-- The extended binary Golay code is doubly even. -/
theorem golayCode_doublyEven : IsDoublyEven golayCode :=
  isDoublyEven_codeOfBasis fun y =>
    (basisFactor_square_of_rows golayMatrix_rows golayMatrix_even y).1

/-- The factor set of the record of code loops built from the rows of `golayMatrix`. -/
def factorSet : CodeFactorSet golayCode :=
  codeFactorSetOfRows (by norm_num) golayMatrix_systematic golayMatrix_rows golayMatrix_even

/-- The numbering of the codewords `x = Σ_i x_i b_i` by `Σ_i x_i 2^i`. -/
def codewordEquiv : golayCode ≃ Fin (2 ^ 12) where
  toFun X := finFunctionFinEquiv (codeDecode (by norm_num) X.val : Fin 12 → Fin 2)
  invFun t := ⟨codeEncode golayMatrix (finFunctionFinEquiv.symm t : Fin 12 → ZMod 2), ⟨_, rfl⟩⟩
  left_inv X := by
    apply Subtype.ext
    have h : (finFunctionFinEquiv.symm (finFunctionFinEquiv (codeDecode (by norm_num) X.val : Fin 12 → Fin 2)) :
        Fin 12 → ZMod 2) = codeDecode (by norm_num) X.val := finFunctionFinEquiv.symm_apply_apply _
    exact (congrArg (codeEncode golayMatrix) h).trans
      (encode_codeDecode (by norm_num) golayMatrix_systematic X)
  right_inv t :=
    (congrArg finFunctionFinEquiv (codeDecode_encode (by norm_num) golayMatrix_systematic
      (finFunctionFinEquiv.symm t : Fin 12 → ZMod 2))).trans (finFunctionFinEquiv.apply_symm_apply t)

end ParkerLoop

/-- The Parker loop: the code loop of the extended binary Golay code, the set `𝔽₂ × 𝒢₂₄` of order
8192 with the product `(s, x)(t, y) := (s + t + θ(x, y), x + y)` for the factor set `θ` of the rows
of the generator matrix. -/
abbrev ParkerLoop : Type := CodeLoops ParkerLoop.golayCode_doublyEven ParkerLoop.factorSet

/-- The numbering of the Parker loop: `(s, x)` has the index `4096 s + Σ_i x_i 2^i`. -/
def ParkerLoop.equiv : ParkerLoop ≃ Fin (2 ^ (12 + 1)) :=
  CodeLoops.equiv ParkerLoop.golayCode_doublyEven ParkerLoop.factorSet ParkerLoop.codewordEquiv

end Catalogue
