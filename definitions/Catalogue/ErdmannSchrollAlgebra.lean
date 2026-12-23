import Catalogue.Support.HopfQuiverLocal

/-! The basic algebra of the Hecke algebra of `S_4` at `q = -1` and its maps: O000270 (Basic algebra
of the Hecke algebra of S_4 at q = -1), M000520 (Multiplication of the basic algebra of the Hecke
algebra H_4(-1)), M000826 (Erdmann-Schroll algebra squaring), and M000827 (Erdmann-Schroll algebra
commutator).

The quiver has the vertices `1` and `2`, a loop `ε : 1 → 1`, and arrows `α : 1 → 2` and
`β : 2 → 1`, with paths read from left to right, and the algebra is its path algebra modulo
`εα`, `βε`, and `(αβ)^2 - ε^2`. Its basis is `e_1, e_2, α, β, ε, αβ, βα, αβα, βαβ, (αβ)^2,
(βα)^2`, with the indices `0, …, 10` in this order. The product of two basis paths is again a
basis path or zero: their concatenation when the first ends where the second starts, rewritten
with `εα = 0`, `βε = 0`, `ε^2 = (αβ)^2`, and the consequences `(αβ)^2 α = 0` and
`β(αβ)^2 = 0`. The table `ErdmannSchrollAlgebra.product` lists these products. The partial
product is associative and `e_1 + e_2` is the identity, so the algebra is an associative unital
`F`-algebra. Erdmann and Schroll state that it is the basic algebra of the Hecke algebra
`H_q(S_4)` at `q = -1` when the characteristic of `F` is not two; this is not used here. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module HopfQuiverLocal

/-- The product of the basis paths `e_1, e_2, α, β, ε, αβ, βα, αβα, βαβ, (αβ)^2, (βα)^2`
(indices `0, …, 10`): `product i j = some k` when the product of the `i`-th and `j`-th paths is
the `k`-th, and `none` when it is zero. For instance `ε ε = (αβ)^2` (`product 4 4 = some 9`),
`εα = 0`, and `α · βαβ = (αβ)^2` (`product 2 8 = some 9`). -/
def ErdmannSchrollAlgebra.product : Fin 11 → Fin 11 → Option (Fin 11) :=
  ![![some 0, none, some 2, none, some 4, some 5, none, some 7, none, some 9, none], ![none, some 1, none, some 3, none, none, some 6, none, some 8, none, some 10], ![none, some 2, none, some 5, none, none, some 7, none, some 9, none, none], ![some 3, none, some 6, none, none, some 8, none, some 10, none, none, none], ![some 4, none, none, none, some 9, none, none, none, none, none, none], ![some 5, none, some 7, none, none, some 9, none, none, none, none, none], ![none, some 6, none, some 8, none, none, some 10, none, none, none, none], ![none, some 7, none, some 9, none, none, none, none, none, none, none], ![some 8, none, some 10, none, none, none, none, none, none, none, none], ![some 9, none, none, none, none, none, none, none, none, none, none], ![none, some 10, none, none, none, none, none, none, none, none, none]]

/-- The structure constants of the Erdmann-Schroll algebra in the basis
`e_1, e_2, α, β, ε, αβ, βα, αβα, βαβ, (αβ)^2, (βα)^2`: the product of two basis paths is the
basis path given by `ErdmannSchrollAlgebra.product`, or zero. -/
def ErdmannSchrollAlgebra.tensor (F : Type*) [Field F] : Tensor 11 11 11 F :=
  relTensor (fun i j k => ErdmannSchrollAlgebra.product i j = some k) fun _ _ => 1

/-- The Erdmann-Schroll algebra over a field `F`: the path algebra of the quiver with a loop
`ε` at `1` and arrows `α : 1 → 2`, `β : 2 → 1` modulo `εα`, `βε`, and `(αβ)^2 - ε^2`. Erdmann and
Schroll state that it is the basic algebra of the Hecke algebra `H_q(S_4)` at `q = -1` when the
characteristic of `F` is not two. -/
abbrev ErdmannSchrollAlgebra (F : Type*) [Field F] : Type _ :=
  StructAlg F (ErdmannSchrollAlgebra.tensor F)

/-- The basis `e_1, e_2, α, β, ε, αβ, βα, αβα, βαβ, (αβ)^2, (βα)^2` of the Erdmann-Schroll
algebra, with the indices `0, …, 10`. -/
noncomputable def ErdmannSchrollAlgebra.basis (F : Type*) [Field F] :
    Basis (Fin 11) F (ErdmannSchrollAlgebra F) :=
  StructAlg.basis

namespace ErdmannSchrollAlgebra

variable {F : Type*} [Field F]

/-- The structure constants satisfy the associativity equations. -/
theorem tensor_assoc : IsAssoc (tensor F) :=
  optionTensor_assoc _ _ (by decide) (fun _ _ _ _ _ _ _ => rfl)

/-- The coordinates of the identity `e_1 + e_2`. -/
def one (F : Type*) [Field F] : Fin 11 → F :=
  fun i => if i = 0 ∨ i = 1 then 1 else 0

/-- The element `e_1 + e_2` is a left identity. -/
theorem one_isLeftUnit : IsLeftUnit (tensor F) (one F) :=
  relTensor_isLeftUnit _ (fun i => i = 0 ∨ i = 1) (by decide)

/-- The element `e_1 + e_2` is a right identity. -/
theorem one_isRightUnit : IsRightUnit (tensor F) (one F) :=
  relTensor_isRightUnit _ (fun i => i = 0 ∨ i = 1) (by decide)

end ErdmannSchrollAlgebra

/-- The Erdmann-Schroll algebra is an associative ring with identity `e_1 + e_2`. -/
noncomputable instance ErdmannSchrollAlgebra.instRing (F : Type*) [Field F] :
    Ring (ErdmannSchrollAlgebra F) :=
  StructAlg.ring (show StructAlg _ _ from ErdmannSchrollAlgebra.one F)
    (StructAlg.mul_of_isLeftUnit ErdmannSchrollAlgebra.one_isLeftUnit)
    (StructAlg.mul_of_isRightUnit ErdmannSchrollAlgebra.one_isRightUnit)
    (StructAlg.mul_assoc_of_isAssoc ErdmannSchrollAlgebra.tensor_assoc)

/-- The Erdmann-Schroll algebra is an associative unital `F`-algebra. -/
noncomputable instance ErdmannSchrollAlgebra.instAlgebra (F : Type*) [Field F] :
    Algebra F (ErdmannSchrollAlgebra F) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- The multiplication `(x, y) ↦ xy` of the Erdmann-Schroll algebra. -/
noncomputable def erdmannSchrollMultiplication (F : Type*) [Field F] :
    ErdmannSchrollAlgebra F →ₗ[F] ErdmannSchrollAlgebra F →ₗ[F] ErdmannSchrollAlgebra F :=
  LinearMap.mul F (ErdmannSchrollAlgebra F)

/-- Squaring `x ↦ xx` in the Erdmann-Schroll algebra: the coordinates of the square in the basis
of paths, as polynomials in the coordinates of `x`. -/
noncomputable def erdmannSchrollSquaring (F : Type*) [Field F] : Fin 11 → MvPolynomial (Fin 11) F :=
  diagonalPolynomial (ErdmannSchrollAlgebra.basis F) (ErdmannSchrollAlgebra.basis F)
    (LinearMap.mul F (ErdmannSchrollAlgebra F))

/-- The commutator `(x, y) ↦ xy - yx` of the Erdmann-Schroll algebra. -/
noncomputable def erdmannSchrollCommutator (F : Type*) [Field F] :
    ErdmannSchrollAlgebra F →ₗ[F] ErdmannSchrollAlgebra F →ₗ[F] ErdmannSchrollAlgebra F :=
  LinearMap.mul F (ErdmannSchrollAlgebra F) - (LinearMap.mul F (ErdmannSchrollAlgebra F)).flip

end Catalogue
