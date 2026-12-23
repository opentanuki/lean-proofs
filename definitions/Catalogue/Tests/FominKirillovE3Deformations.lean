import Catalogue.FominKirillovE3Deformations
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-! Checks of the definitions of the PBW deformations `D_3(α_1, α_2)` against the records O000274,
M000524, M000835, and M000836, over `ZMod 7` at `(α_1, α_2) = (2, 3)` and at `(0, 0)`, where the
algebra is `E_3`. In the basis `(a - b)^{n_1} a^{n_2} c^{n_3}` (index `4 n_1 + 2 n_2 + n_3`), with
`a`, `c`, and `a - b` the basis elements of indices `2`, `1`, and `4`, the generators satisfy the
defining relations `a^2 = b^2 = c^2 = α_1` and `ca + bc + ab = cb + ba + ac = α_2`, and every basis
element is the product `(a - b)^{n_1} a^{n_2} c^{n_3}`, bracketed from the left. With the
associativity checked at the same values in `Tests.FominKirillovE3DeformationsAssociativity` and the
dimension `12` stated in the record, this identifies the table at these values with the presented
algebra. The commutator `[c, a]` is checked against `α_2 - bc - ab - ac` (from the relation
`ca + bc + ab = α_2`), and the square of `a + b + c` against `3 α_1 + 2 α_2`, which follows from the
relations. -/

namespace Catalogue.Tests.FominKirillovE3Deformations

open Catalogue OpenTanuki MvPolynomial Module HopfQuiverLocal

private instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

section Values

variable (α₁ α₂ : ZMod 7)

/-- The basis vector with index `i`. -/
private def v (i : Fin 12) : FominKirillovE3Deformations (ZMod 7) α₁ α₂ := fun k => if i = k then 1 else 0

/-- The generator `b = a - (a - b)`. -/
private def b : FominKirillovE3Deformations (ZMod 7) α₁ α₂ := fun k => v α₁ α₂ 2 k - v α₁ α₂ 4 k

/-- The coordinates of an element. -/
private def coords (x : FominKirillovE3Deformations (ZMod 7) α₁ α₂) : Fin 12 → ZMod 7 := x

/-- The identity `1` times a scalar. -/
private def scalar (t : ZMod 7) : Fin 12 → ZMod 7 := fun k => if k = 0 then t else 0

end Values

/-! The relations at `(α_1, α_2) = (2, 3)`. -/

example : ∀ k, coords 2 3 (v 2 3 2 * v 2 3 2) k = scalar 2 k ∧ coords 2 3 (b 2 3 * b 2 3) k = scalar 2 k ∧
    coords 2 3 (v 2 3 1 * v 2 3 1) k = scalar 2 k := by
  decide +kernel

example : ∀ k, coords 2 3 (v 2 3 1 * v 2 3 2) k + coords 2 3 (b 2 3 * v 2 3 1) k + coords 2 3 (v 2 3 2 * b 2 3) k =
    scalar 3 k := by
  decide +kernel

example : ∀ k, coords 2 3 (v 2 3 1 * b 2 3) k + coords 2 3 (b 2 3 * v 2 3 2) k + coords 2 3 (v 2 3 2 * v 2 3 1) k =
    scalar 3 k := by
  decide +kernel

/-! The basis elements are the products `(a - b)^{n_1} a^{n_2} c^{n_3}` at `(α_1, α_2) = (2, 3)`. -/

example : ∀ k, coords 2 3 (v 2 3 2 * v 2 3 1) k = coords 2 3 (v 2 3 3) k ∧
    coords 2 3 (v 2 3 4 * v 2 3 1) k = coords 2 3 (v 2 3 5) k ∧
    coords 2 3 (v 2 3 4 * v 2 3 2) k = coords 2 3 (v 2 3 6) k ∧
    coords 2 3 (v 2 3 6 * v 2 3 1) k = coords 2 3 (v 2 3 7) k := by
  decide +kernel

example : ∀ k, coords 2 3 (v 2 3 4 * v 2 3 4) k = coords 2 3 (v 2 3 8) k ∧
    coords 2 3 (v 2 3 8 * v 2 3 1) k = coords 2 3 (v 2 3 9) k ∧
    coords 2 3 (v 2 3 8 * v 2 3 2) k = coords 2 3 (v 2 3 10) k ∧
    coords 2 3 (v 2 3 10 * v 2 3 1) k = coords 2 3 (v 2 3 11) k := by
  decide +kernel

/-! The relations of `E_3` at `(α_1, α_2) = (0, 0)`. -/

example : ∀ k, coords 0 0 (v 0 0 2 * v 0 0 2) k = 0 ∧ coords 0 0 (b 0 0 * b 0 0) k = 0 ∧
    coords 0 0 (v 0 0 1 * v 0 0 1) k = 0 ∧
    coords 0 0 (v 0 0 1 * v 0 0 2) k + coords 0 0 (b 0 0 * v 0 0 1) k + coords 0 0 (v 0 0 2 * b 0 0) k = 0 ∧
    coords 0 0 (v 0 0 1 * b 0 0) k + coords 0 0 (b 0 0 * v 0 0 2) k + coords 0 0 (v 0 0 2 * v 0 0 1) k = 0 := by
  decide +kernel

/-! The commutator `[c, a] = ca - ac = α_2 - bc - ab - ac` at `(α_1, α_2) = (2, 3)`. -/

example : ∀ k, coords 2 3 (fominKirillovE3DeformationCommutator (ZMod 7) 2 3 (v 2 3 1) (v 2 3 2)) k =
    scalar 3 k - coords 2 3 (b 2 3 * v 2 3 1) k - coords 2 3 (v 2 3 2 * b 2 3) k -
      coords 2 3 (v 2 3 2 * v 2 3 1) k := by
  intro k
  rw [fominKirillovE3DeformationCommutator, LinearMap.sub_apply, LinearMap.sub_apply,
    LinearMap.mul_apply', LinearMap.flip_apply, LinearMap.mul_apply']
  revert k
  decide +kernel

/-! Squaring at `(α_1, α_2) = (2, 3)`: `(a + b + c)^2 = 3 α_1 + 2 α_2 = 5` over `ZMod 7`, evaluating the
squaring polynomials at the coordinates `(0, 1, 2, 0, 6, 0, …)` of `a + b + c = 2a + c - (a - b)`. -/

example : ∀ o, MvPolynomial.eval (![0, 1, 2, 0, 6, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ZMod 7)
    (fominKirillovE3DeformationSquaring (ZMod 7) 2 3 o) = scalar 5 o := by
  intro o
  rw [fominKirillovE3DeformationSquaring, FominKirillovE3Deformations.basis,
    eval_diagonalPolynomial_structAlg (T := FominKirillovE3Deformations.tensor (ZMod 7) 2 3)
      (![0, 1, 2, 0, 6, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ZMod 7)]
  revert o
  decide +kernel

end Catalogue.Tests.FominKirillovE3Deformations
