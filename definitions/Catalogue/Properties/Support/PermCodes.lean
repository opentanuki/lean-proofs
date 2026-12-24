import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Basic

/-! Permutations of `Fin n` stored as one natural number, eight bits per point, so that the kernel
evaluates a point's image with a shift and a remainder instead of walking a list of length `n`.
This makes computations with permutations of a few hundred points feasible under the memory cap. -/

namespace Catalogue.Properties.PermCodes

/-- The image of the point `i` in the permutation with code `c`: the byte `i` of `c`. -/
def decode (c i : ℕ) : ℕ := (c >>> (8 * i)) % 256

/-- The permutation of `Fin n` with code `c` and inverse code `d`, given the checks that the decoded
values are points and that the two decoded maps are mutually inverse. -/
def ofCode (n c d : ℕ) (hc : ∀ i : Fin n, decode c i < n) (hd : ∀ i : Fin n, decode d i < n)
    (hl : ∀ i : Fin n, decode d (decode c i) = i) (hr : ∀ i : Fin n, decode c (decode d i) = i) :
    Equiv.Perm (Fin n) where
  toFun i := ⟨decode c i, hc i⟩
  invFun i := ⟨decode d i, hd i⟩
  left_inv i := Fin.ext (hl i)
  right_inv i := Fin.ext (hr i)

end Catalogue.Properties.PermCodes
