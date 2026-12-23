import Catalogue.Support.PolynomialCrypto
import Mathlib.Algebra.Field.ZMod

/-! The finite semifields of small order and their maps: O000221 (Nonfield finite semifields of
small order), M000471 (Multiplication of the finite semifields), M000703 (Finite semifield
squaring), M000704 (Finite semifield commutator), and M000705 (Finite semifield associator).

The record's algebra is a semifield representative, with basis the standard basis of `F^N` over
the field `F := ZMod p` of a prime `p`, of the isotopy class (for order `81`, the Knuth orbit) with
a given label in Table 1 of Dumas, Lia, and Sheekey. The tables that give a representative for each
label are not available here, so the algebra takes as its parameter the structure tensor `T` of
the chosen representative, `(x ⋆ y) k = ∑ i j, T i j k * x i * y j`, together with a proof that `T`
is the product of a semifield (`IsSemifieldTensor`), and it is `StructAlg (ZMod p) T`. The record's
constraint that the order `p^N` is `16`, `32`, `81`, or `243` and that the class is not the field's
is not imposed. Since the product need not be associative, the algebra has no `Ring` instance. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The structure tensor `T` over `ZMod p` is the product of a semifield: the product
`(x ⋆ y) k = ∑ i j, T i j k * x i * y j` on `(ZMod p)^N` has a two-sided identity and
`x ⋆ y = 0` only when `x = 0` or `y = 0`. -/
def IsSemifieldTensor (p N : ℕ) (T : Tensor N N N (ZMod p)) : Prop :=
  (∃ e : Fin N → ZMod p, ∀ x : Fin N → ZMod p, T.eval e x = x ∧ T.eval x e = x) ∧
    ∀ x y : Fin N → ZMod p, T.eval x y = 0 → x = 0 ∨ y = 0

/-- The finite semifield of order `p^N`, for a prime `p`, with structure tensor `T` over the field
`ZMod p`: the space `(ZMod p)^N` with the bilinear product
`(x ⋆ y) k := ∑ i j, T i j k * x i * y j`, where `T` is the product of a semifield. For the
record, `T` is the structure tensor of the semifield representative of the class with the given
label. -/
abbrev FiniteSemifields (p N : ℕ) [Fact p.Prime] (T : Tensor N N N (ZMod p))
    (_hT : IsSemifieldTensor p N T) : Type :=
  StructAlg (ZMod p) T

/-- The standard basis `e_0, …, e_{N-1}` of the finite semifield with structure tensor `T`. -/
noncomputable def FiniteSemifields.basis (p N : ℕ) [Fact p.Prime] (T : Tensor N N N (ZMod p))
    (hT : IsSemifieldTensor p N T) : Basis (Fin N) (ZMod p) (FiniteSemifields p N T hT) :=
  StructAlg.basis

/-- Multiplication of the finite semifield with structure tensor `T`, the bilinear map
`(x, y) ↦ xy`. -/
noncomputable def finiteSemifieldMultiplication (p N : ℕ) [Fact p.Prime]
    (T : Tensor N N N (ZMod p)) (hT : IsSemifieldTensor p N T) :
    FiniteSemifields p N T hT →ₗ[ZMod p] FiniteSemifields p N T hT →ₗ[ZMod p]
      FiniteSemifields p N T hT :=
  LinearMap.mul (ZMod p) (FiniteSemifields p N T hT)

/-- Squaring `x ↦ x^2 := xx` in the finite semifield with structure tensor `T`: the coordinates
of `x^2` as polynomials in the coordinates of `x`. -/
noncomputable def finiteSemifieldSquaring (p N : ℕ) [Fact p.Prime] (T : Tensor N N N (ZMod p))
    (hT : IsSemifieldTensor p N T) : Fin N → MvPolynomial (Fin N) (ZMod p) :=
  diagonalPolynomial (FiniteSemifields.basis p N T hT) (FiniteSemifields.basis p N T hT)
    (LinearMap.mul (ZMod p) (FiniteSemifields p N T hT))

/-- The commutator `[x, y] := xy - yx` in the finite semifield with structure tensor `T`. -/
noncomputable def finiteSemifieldCommutator (p N : ℕ) [Fact p.Prime] (T : Tensor N N N (ZMod p))
    (hT : IsSemifieldTensor p N T) :
    FiniteSemifields p N T hT →ₗ[ZMod p] FiniteSemifields p N T hT →ₗ[ZMod p]
      FiniteSemifields p N T hT :=
  LinearMap.mul (ZMod p) (FiniteSemifields p N T hT) -
    (LinearMap.mul (ZMod p) (FiniteSemifields p N T hT)).flip

/-- The associator `(x, y, z) := (xy)z - x(yz)` in the finite semifield with structure tensor
`T`. -/
noncomputable def finiteSemifieldAssociator (p N : ℕ) [Fact p.Prime] (T : Tensor N N N (ZMod p))
    (hT : IsSemifieldTensor p N T) :
    FiniteSemifields p N T hT →ₗ[ZMod p] FiniteSemifields p N T hT →ₗ[ZMod p]
      FiniteSemifields p N T hT →ₗ[ZMod p] FiniteSemifields p N T hT :=
  associatorMap (ZMod p) (FiniteSemifields p N T hT)

end Catalogue
