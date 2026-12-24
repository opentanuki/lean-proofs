import Catalogue.ParkerLoopAlgebra

/-! Checks of the definitions of the Parker loop and its algebra against the records O000606 and
O000607, with values computed outside Lean from the generator matrix of the record: the rows `b_1`
and `b_2` (numbered `0` and `1` here) have weights `12` and `8` and meet in `6` coordinates, so the
element over `b_1` squares to `-1`, and the elements over `b_1` and `b_2` do not commute. -/

namespace Catalogue.Tests.ParkerLoop

open Catalogue OpenTanuki Structures ParkerLoop

/-! The weights of the first two rows and of their intersection. -/

example : (binarySupport (golayMatrix 0)).card = 12 ∧ (binarySupport (golayMatrix 1)).card = 8 ∧
    (binarySupport (golayMatrix 0) ∩ binarySupport (golayMatrix 1)).card = 6 := by
  decide

/-- The codeword `b_1`, the first row, numbered `1`. -/
def X0 : golayCode := codewordEquiv.symm 1

/-- The codeword `b_2`, the second row, numbered `2`. -/
def X1 : golayCode := codewordEquiv.symm 2

/-- The codeword numbered `1` is the first row and the codeword numbered `2` the second. -/
example : X0.val = golayMatrix 0 ∧ X1.val = golayMatrix 1 := by
  decide

/-! The element `(0, b_1)` squares to `-1 = (1, 0)`, since `|b_1| / 4 = 3` is odd. -/

example : ParkerLoop.factorSet.value X0 X0 = 1 := by
  rw [ParkerLoop.factorSet.square]
  decide

/-! The elements over `b_1` and `b_2` do not commute, since `|b_1 ∩ b_2| / 2 = 3` is odd. -/

example : ParkerLoop.factorSet.value X0 X1 + ParkerLoop.factorSet.value X1 X0 = 1 := by
  rw [ParkerLoop.factorSet.commutator]
  decide

/-! The numbering of the Parker loop: `(s, x)` has the index `4096 s + Σ_i x_i 2^i`. -/

example : (ParkerLoop.equiv ((1 : ZMod 2), X1) : ℕ) = 4098 := by
  decide

end Catalogue.Tests.ParkerLoop
