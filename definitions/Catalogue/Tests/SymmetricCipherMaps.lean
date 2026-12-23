import Catalogue.Maps.KeccakTheta
import Catalogue.Maps.KeccakChi
import Catalogue.Maps.PresentSBox
import Catalogue.Maps.VectorialBooleanFunction
import Catalogue.Maps.BinaryLinearLayer

/-! Checks of the maps of symmetric ciphers against the records M001397 (Vectorial Boolean
function), M001398 (PRESENT S-box), M001399 (Keccak chi), M001400 (Binary linear layer), and M001402
(Keccak theta). The values were computed outside Lean. For theta, a Keccak-f[1600] permutation
written from FIPS 202 was checked against the SHA3-256 of Python's `hashlib` on the message `abc`,
and theta was applied to the first absorbed block of that message, the state with the bytes
`61 62 63 06 00 ⋯ 00 80` followed by zeros, read with bit `z` of lane `5y + x` at position
`64(5y + x) + z` of the state, given below by its `25` lanes; a second state, with the single bit
`A[4, 0, 63]`, makes theta wrap from `x = 0` to `x = 4` and from `z = 0` to `z = 63`. The chi table
is the
record's formula on the `32` rows, the PRESENT S-box agrees with the table of its specification on
all `16` nibbles, the algebraic normal
form of a vectorial Boolean function computes the function itself (checked on the PRESENT S-box),
and the coordinates of the PRESENT S-box have algebraic degrees `2, 3, 3, 3`, as the record
states. -/

namespace Catalogue.Tests.SymmetricCipherMaps

open Catalogue

/-- The bits of a natural number. -/
def bits {n : ℕ} (N : ℕ) : Fin n → ZMod 2 := fun i => if N.testBit i then 1 else 0

/-- The bits of a Keccak state given by its `25` lanes of `64` bits, lane `5y + x` holding the
bits `A[x, y, z]`, `z < 64`. -/
def stateBits (lanes : List ℕ) : Fin 1600 → ZMod 2 :=
  fun i => if (lanes.getD (i / 64) 0).testBit (i % 64) then 1 else 0

/-- The lanes of the state before theta. -/
def thetaIn : List ℕ :=
  [0x6636261, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
   0x8000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

/-- The lanes of the state after theta. -/
def thetaOut : List ℕ :=
  [0x6636260, 0x6636261, 0x8000000000000000, 0x0, 0xcc6c4c2, 0x1, 0x6636261, 0x8000000000000000,
   0x0, 0xcc6c4c2, 0x1, 0x6636261, 0x8000000000000000, 0x0, 0xcc6c4c2, 0x1, 0x8000000006636261,
   0x8000000000000000, 0x0, 0xcc6c4c2, 0x1, 0x6636261, 0x8000000000000000, 0x0, 0xcc6c4c2]

example : keccakTheta (stateBits thetaIn) = stateBits thetaOut := by
  decide +kernel

/-- A state with the single bit `A[4, 0, 63]`, where theta wraps in both `x` and `z`: the column
parity `C[4]` enters `D[0]` through `x - 1` and, rotated, `D[3]` at `z = 0`. -/
def thetaWrapIn : List ℕ :=
  [0x0, 0x0, 0x0, 0x0, 0x8000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
   0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

def thetaWrapOut : List ℕ :=
  [0x8000000000000000, 0x0, 0x0, 0x1, 0x8000000000000000, 0x8000000000000000, 0x0, 0x0, 0x1, 0x0,
   0x8000000000000000, 0x0, 0x0, 0x1, 0x0, 0x8000000000000000, 0x0, 0x0, 0x1, 0x0,
   0x8000000000000000, 0x0, 0x0, 0x1, 0x0]

example : keccakTheta (stateBits thetaWrapIn) = stateBits thetaWrapOut := by
  decide +kernel

/-- The values of chi on the rows `a = a_0 + 2a_1 + ⋯ + 16a_4`. -/
def chiTable : List ℕ :=
  [0, 9, 18, 11, 5, 12, 22, 15, 10, 3, 24, 1, 13, 4, 30, 7, 20, 21, 6, 23, 17, 16, 2, 19, 26, 27,
    8, 25, 29, 28, 14, 31]

example : ∀ a : Fin 32, keccakChi (bits a) = bits (chiTable.getD a 0) := by
  decide +kernel

/-- The PRESENT S-box of the PRESENT specification (Bogdanov et al., CHES 2007), in hexadecimal. -/
def presentSpec : List ℕ :=
  [0xC, 0x5, 0x6, 0xB, 0x9, 0x0, 0xA, 0xD, 0x3, 0xE, 0xF, 0x8, 0x4, 0x7, 0x1, 0x2]

example : ∀ x : Fin 16, presentSBox (bits x) = bits (presentSpec.getD x 0) := by
  decide +kernel

/-- The algebraic normal form computes the function, here for the PRESENT S-box. -/
example : vectorialBooleanFunction 4 4 presentSBox = presentSBox := by
  funext x
  revert x
  decide +kernel

/-- The algebraic degree of coordinate `j`: the largest weight of a monomial with a nonzero
coefficient in its algebraic normal form. -/
def anfDegree (S : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2)) (j : Fin 4) : ℕ :=
  (Finset.univ.filter fun u : Fin 4 → ZMod 2 => anfCoeff S j u ≠ 0).sup
    fun u => ∑ i, (u i).val

example : (anfDegree presentSBox 0, anfDegree presentSBox 1, anfDegree presentSBox 2,
    anfDegree presentSBox 3) = (2, 3, 3, 3) := by
  decide +kernel

/-- A binary linear layer: the matrix `((1, 1, 0), (0, 1, 1))` takes `(1, 1, 1)` to `(0, 0)` and
`(1, 0, 1)` to `(1, 1)`. -/
example : binaryLinearLayer 3 2 !![1, 1, 0; 0, 1, 1] ![1, 1, 1] = ![0, 0] ∧
    binaryLinearLayer 3 2 !![1, 1, 0; 0, 1, 1] ![1, 0, 1] = ![1, 1] := by
  decide +kernel

end Catalogue.Tests.SymmetricCipherMaps
