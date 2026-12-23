import Catalogue.Basic
import Mathlib.Data.ZMod.Defs

/-! The binary linear layer: M001400 (Binary linear layer). -/

namespace Catalogue

/-- The binary linear layer of the fixed `m × n` matrix `A` over the field with two elements, the
linear map `x ↦ y` with `y_i := ∑ j, A_{ij} x_j`. The record asks for `n, m ≥ 1`; the definition
also accepts `0`. -/
def binaryLinearLayer (n m : ℕ) (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
  A.mulVecLin

end Catalogue
