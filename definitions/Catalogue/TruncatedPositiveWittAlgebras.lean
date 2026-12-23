import Catalogue.Support.LeibnizNilpotent

/-! The truncated positive Witt algebras and their bracket: O000211 (Truncated positive Witt
algebras) and M000461 (Bracket of the truncated positive Witt algebras).

The Lie algebra `V_n` is given by its structure constants in the basis `e_1, …, e_n`, where `e_i`
is the class of `x^{i+1} d/dx` and has index `i - 1`, and its product is its bracket. The bracket
is graded by `i`, which reduces the Jacobi identity to an identity of the coefficients `j - i`. -/

namespace Catalogue

open OpenTanuki Module

/-- The structure constants of `V_n`: with `e_i` at index `i - 1`, `[e_i, e_j] := (j - i) e_{i+j}`
when `i + j ≤ n`, and zero otherwise. -/
def TruncatedPositiveWittAlgebras.tensor (n : ℕ) (R : Type*) [CommRing R] : Tensor n n n R :=
  fun a b c =>
    let i := (a : ℕ) + 1
    let j := (b : ℕ) + 1
    if (c : ℕ) + 1 = i + j then ((j : ℕ) : R) - ((i : ℕ) : R) else 0

/-- The truncated positive Witt algebra `V_n` over a field `F`: the Lie algebra with basis
`e_1, …, e_n`, where `e_i` is the class of `x^{i+1} d/dx`, and bracket
`[e_i, e_j] := (j - i) e_{i+j}` when `i + j ≤ n` and zero otherwise, the product of this type. -/
abbrev TruncatedPositiveWittAlgebras (n : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (TruncatedPositiveWittAlgebras.tensor n F)

/-- The basis `e_1, …, e_n` of `V_n`. -/
noncomputable def TruncatedPositiveWittAlgebras.basis (n : ℕ) (F : Type*) [Field F] :
    Basis (Fin n) F (TruncatedPositiveWittAlgebras n F) :=
  StructAlg.basis

namespace TruncatedPositiveWittAlgebras

/-- The weight `j - i` of the bracket of the basis elements at the indices `a = i - 1` and
`b = j - 1`. -/
def weight (R : Type*) [CommRing R] (a b : ℕ) : R := ((b + 1 : ℕ) : R) - ((a + 1 : ℕ) : R)

/-- The structure constants in graded form: the bracket of the basis elements at the indices `a`
and `b` is a multiple of the basis element at the index `a + b + 1`. -/
theorem tensor_eq (n : ℕ) (R : Type*) [CommRing R] (a b c : Fin n) :
    tensor n R a b c = if (c : ℕ) = a + b + 1 then weight R a b else 0 := by
  simp only [tensor, weight]
  congr 1
  exact propext ⟨fun h => by omega, fun h => by omega⟩

/-- The bracket of `V_n` is alternating. -/
theorem mul_self (n : ℕ) (F : Type*) [Field F] (x : TruncatedPositiveWittAlgebras n F) :
    x * x = 0 :=
  StructAlg.mul_self_of_tensor
    (fun a b c => by
      rw [tensor_eq, tensor_eq, show (a : ℕ) + b + 1 = b + a + 1 by omega]
      split_ifs <;> simp only [weight, neg_sub, neg_zero])
    (fun a c => by rw [tensor_eq]; simp [weight]) x

/-- The bracket of `V_n` satisfies the Jacobi identity in Leibniz form. -/
theorem leibniz (n : ℕ) (F : Type*) [Field F] (x y z : TruncatedPositiveWittAlgebras n F) :
    x * (y * z) = x * y * z + y * (x * z) :=
  StructAlg.leibniz_of_additive (weight F) (tensor_eq n F)
    (fun i j k _ => by simp only [weight]; push_cast; ring) x y z

end TruncatedPositiveWittAlgebras

/-- `V_n` is a Lie ring whose bracket is its product. -/
instance TruncatedPositiveWittAlgebras.instLieRing (n : ℕ) (F : Type*) [Field F] :
    LieRing (TruncatedPositiveWittAlgebras n F) :=
  StructAlg.lieRing (TruncatedPositiveWittAlgebras.mul_self n F)
    (TruncatedPositiveWittAlgebras.leibniz n F)

/-- `V_n` is a Lie algebra over `F`. -/
instance TruncatedPositiveWittAlgebras.instLieAlgebra (n : ℕ) (F : Type*) [Field F] :
    LieAlgebra F (TruncatedPositiveWittAlgebras n F) :=
  StructAlg.lieAlgebra (TruncatedPositiveWittAlgebras.mul_self n F)
    (TruncatedPositiveWittAlgebras.leibniz n F)

/-- The bracket of `V_n`, the bilinear map `(x, y) ↦ [x, y]`. -/
noncomputable def truncatedPositiveWittBracket (n : ℕ) (F : Type*) [Field F] :
    TruncatedPositiveWittAlgebras n F →ₗ[F] TruncatedPositiveWittAlgebras n F →ₗ[F]
      TruncatedPositiveWittAlgebras n F :=
  LinearMap.mul F (TruncatedPositiveWittAlgebras n F)

/-- The bracket map of `V_n` is the Lie bracket. -/
theorem truncatedPositiveWittBracket_apply (n : ℕ) (F : Type*) [Field F]
    (x y : TruncatedPositiveWittAlgebras n F) : truncatedPositiveWittBracket n F x y = ⁅x, y⁆ :=
  rfl

end Catalogue
