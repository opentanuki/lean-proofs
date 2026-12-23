import Catalogue.Support.JordanNonassociative

/-! The Jordan superalgebras of nondegenerate superforms and their multiplication: O000238 (Jordan
superalgebras of nondegenerate superforms) and M000488 (Multiplication of the Jordan superalgebras
of superforms).

The superalgebra `J(V, f) := F e ⊕ V` with `V := V_0 ⊕ V_1`, `V_0 := F^m`, and `V_1 := F^(2n)` is
given by its structure constants in the basis `e, v_1, …, v_m, y_1, …, y_{2n}`, where `v_i` is the
standard basis of `V_0` and `y_i` that of `V_1`, with the indices `0`, `1, …, m`, and
`m + 1, …, m + 2n`. The even part is spanned by `e` and `V_0` and the odd part by `V_1`. The record
assumes that the characteristic of the field `F` is not `2`; the definitions, whose structure
constants are integers, are stated over every field. -/

namespace Catalogue

open OpenTanuki Module

namespace JordanSuperalgebrasOfSuperforms

/-- The grading of the basis `e, v_1, …, v_m, y_1, …, y_{2n}` of `J(V, f)`: `e` and the `v_i` are
even (`0`), and the `y_i` are odd (`1`). -/
def parity (m n : ℕ) (a : Fin (1 + m + 2 * n)) : ZMod 2 :=
  if (a : ℕ) ≤ m then 0 else 1

/-- The superform `f` on the basis of `V`, for the indices `a, b ≥ 1` of two basis vectors: the dot
product `f(v_i, v_j) := δ_ij` on `V_0`, the symplectic form `f(y_i, y_{n+i}) := 1` and
`f(y_{n+i}, y_i) := -1` (and `0` on other pairs) on `V_1`, and `0` between `V_0` and `V_1`. -/
def form (m n : ℕ) (F : Type*) [Field F] (a b : ℕ) : F :=
  if 1 ≤ a ∧ a ≤ m ∧ 1 ≤ b ∧ b ≤ m then (if a = b then 1 else 0)
  else if m < a ∧ m < b then
    (if b - m = a - m + n ∧ a - m ≤ n then 1 else if a - m = b - m + n ∧ b - m ≤ n then -1 else 0)
  else 0

/-- The structure constants of `J(V, f)` in the basis `e, v_1, …, v_m, y_1, …, y_{2n}`, from the
product `(α e + v)(β e + w) := (αβ + f(v, w)) e + α w + β v`: `e` is the identity, and the product
of two basis vectors `a` and `b` of `V` is `f(a, b) e`. -/
def tensor (m n : ℕ) (F : Type*) [Field F] :
    Tensor (1 + m + 2 * n) (1 + m + 2 * n) (1 + m + 2 * n) F :=
  fun a b c =>
    if (a : ℕ) = 0 then (if c = b then 1 else 0)
    else if (b : ℕ) = 0 then (if c = a then 1 else 0)
    else if (c : ℕ) = 0 then form m n F a b
    else 0

end JordanSuperalgebrasOfSuperforms

/-- The Jordan superalgebra `J(V, f) := F e ⊕ V` of the nondegenerate superform `f` on
`V := F^m ⊕ F^(2n)` over a field `F`, with even part `F e ⊕ F^m`, odd part `F^(2n)`, and the
product `(α e + v)(β e + w) := (αβ + f(v, w)) e + α w + β v`, where `f` is the dot product on `F^m`,
the standard symplectic form on `F^(2n)`, and `0` between them. -/
abbrev JordanSuperalgebrasOfSuperforms (m n : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (JordanSuperalgebrasOfSuperforms.tensor m n F)

/-- The basis `e, v_1, …, v_m, y_1, …, y_{2n}` of `J(V, f)`. -/
noncomputable def JordanSuperalgebrasOfSuperforms.basis (m n : ℕ) (F : Type*) [Field F] :
    Basis (Fin (1 + m + 2 * n)) F (JordanSuperalgebrasOfSuperforms m n F) :=
  StructAlg.basis

/-- The multiplication of `J(V, f)`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def superformJordanSuperalgebraMultiplication (m n : ℕ) (F : Type*) [Field F] :
    JordanSuperalgebrasOfSuperforms m n F →ₗ[F] JordanSuperalgebrasOfSuperforms m n F →ₗ[F]
      JordanSuperalgebrasOfSuperforms m n F :=
  LinearMap.mul F (JordanSuperalgebrasOfSuperforms m n F)

end Catalogue
