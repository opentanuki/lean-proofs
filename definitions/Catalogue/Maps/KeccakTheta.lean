import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Pi

/-! Keccak theta: M001402 (Keccak theta). -/

namespace Catalogue

/-- The position `64(5y + x) + z` of the bit `A[x, y, z]` of the Keccak state, for `x, y < 5` and
`z < 64`. -/
def keccakPosition (x y : Fin 5) (z : Fin 64) : Fin 1600 :=
  ⟨64 * (5 * y + x) + z, by omega⟩

/-- Keccak theta on the state of `1600` bits, the linear map over the field with two elements with
`A'[x, y, z] := A[x, y, z] + C[x - 1, z] + C[x + 1, z - 1]`, where `C[x, z] := ∑ y < 5, A[x, y, z]`
and `x, y` are taken modulo `5` and `z` modulo `64`; the bit `A[x, y, z]` is at position
`64(5y + x) + z`. -/
def keccakTheta : (Fin 1600 → ZMod 2) →ₗ[ZMod 2] (Fin 1600 → ZMod 2) where
  toFun A o :=
    let x : Fin 5 := ⟨o / 64 % 5, by omega⟩
    let y : Fin 5 := ⟨o / 320, by omega⟩
    let z : Fin 64 := ⟨o % 64, by omega⟩
    A (keccakPosition x y z) + ∑ y' : Fin 5, A (keccakPosition (x - 1) y' z) +
      ∑ y' : Fin 5, A (keccakPosition (x + 1) y' (z - 1))
  map_add' A B := by
    funext o
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c A := by
    funext o
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]

end Catalogue
