import Catalogue.Support.LeibnizNilpotent

/-! The two-step nilpotent algebras with one-dimensional square and their maps: O000256 (Two-step
nilpotent algebras with one-dimensional square), M000506 (Multiplication of the two-step nilpotent
algebras with one-dimensional square), M000781 (Two-step nilpotent algebra N(B) squaring), and
M000782 (Two-step nilpotent algebra N(B) commutator).

For a bilinear form `B` on `V := F^{d-1}`, given by its Gram matrix, the algebra
`N(B) := V ⊕ F z` is given by its structure constants in the basis `v_1, …, v_{d-1}, z`, at the
indices `0, …, d - 1`, and its squaring map takes as variables the coordinates of its input in this
basis. Every product of three elements vanishes, so the product is associative. The definitions
make sense for every `d` and every `B`, and the record takes `d ≥ 2` and `B ≠ 0`. -/

namespace Catalogue

open OpenTanuki Module

/-- The structure constants of `N(B)`: in the basis `v_1, …, v_{d-1}, z`, at the indices
`0, …, d - 1`, `v_i v_j := B(v_i, v_j) z`, the entry `B i j` of the Gram matrix, and every
product with `z` is zero. -/
def TwoStepNilpotentAlgebrasOneDimensionalSquare.tensor (d : ℕ) {R : Type*} [CommRing R]
    (B : Matrix (Fin (d - 1)) (Fin (d - 1)) R) : Tensor d d d R :=
  fun a b c =>
    if h : (a : ℕ) < d - 1 ∧ (b : ℕ) < d - 1 ∧ (c : ℕ) = d - 1 then B ⟨a, h.1⟩ ⟨b, h.2.1⟩ else 0

/-- The two-step nilpotent algebra `N(B) := V ⊕ F z` of a bilinear form `B` on `V := F^{d-1}`
with Gram matrix `B`, over a field `F`: the algebra with basis `v_1, …, v_{d-1}, z` whose products
are `u v := B(u, v) z` for `u, v ∈ V` and `z a = a z := 0` for every element `a`. -/
abbrev TwoStepNilpotentAlgebrasOneDimensionalSquare (d : ℕ) (F : Type*) [Field F]
    (B : Matrix (Fin (d - 1)) (Fin (d - 1)) F) : Type _ :=
  StructAlg F (TwoStepNilpotentAlgebrasOneDimensionalSquare.tensor d B)

/-- The basis `v_1, …, v_{d-1}, z` of `N(B)`. -/
noncomputable def TwoStepNilpotentAlgebrasOneDimensionalSquare.basis (d : ℕ) (F : Type*) [Field F]
    (B : Matrix (Fin (d - 1)) (Fin (d - 1)) F) :
    Basis (Fin d) F (TwoStepNilpotentAlgebrasOneDimensionalSquare d F B) :=
  StructAlg.basis

namespace TwoStepNilpotentAlgebrasOneDimensionalSquare

/-- A product of basis elements is a multiple of `z`, whose products with every basis element
vanish. -/
theorem tensor_central (d : ℕ) {R : Type*} [CommRing R] (B : Matrix (Fin (d - 1)) (Fin (d - 1)) R)
    (a b c : Fin d) (h : tensor d B a b c ≠ 0) (k l : Fin d) :
    tensor d B c k l = 0 ∧ tensor d B k c l = 0 := by
  have hc : (c : ℕ) = d - 1 := by
    by_contra hc
    apply h
    simp only [tensor]
    split_ifs with h'
    · exact absurd h'.2.2 hc
    · rfl
  constructor <;> simp only [tensor] <;> split_ifs <;> first | rfl | omega

/-- Every product of three elements of `N(B)` vanishes, so the product is associative. -/
theorem mul_assoc (d : ℕ) (F : Type*) [Field F] (B : Matrix (Fin (d - 1)) (Fin (d - 1)) F)
    (x y z : TwoStepNilpotentAlgebrasOneDimensionalSquare d F B) : x * y * z = x * (y * z) := by
  rw [StructAlg.mul_mul_eq_zero (fun a b c h k l => (tensor_central d B a b c h k l).1),
    StructAlg.mul_mul_eq_zero' (fun b c a h i l => (tensor_central d B b c a h i l).2)]

end TwoStepNilpotentAlgebrasOneDimensionalSquare

/-- `N(B)` is a nonunital associative ring. -/
instance TwoStepNilpotentAlgebrasOneDimensionalSquare.instNonUnitalRing (d : ℕ) (F : Type*)
    [Field F] (B : Matrix (Fin (d - 1)) (Fin (d - 1)) F) :
    NonUnitalRing (TwoStepNilpotentAlgebrasOneDimensionalSquare d F B) :=
  StructAlg.nonUnitalRing (TwoStepNilpotentAlgebrasOneDimensionalSquare.mul_assoc d F B)

/-- The multiplication of `N(B)`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def twoStepNilpotentMultiplication (d : ℕ) (F : Type*) [Field F]
    (B : Matrix (Fin (d - 1)) (Fin (d - 1)) F) :
    TwoStepNilpotentAlgebrasOneDimensionalSquare d F B →ₗ[F]
      TwoStepNilpotentAlgebrasOneDimensionalSquare d F B →ₗ[F]
        TwoStepNilpotentAlgebrasOneDimensionalSquare d F B :=
  LinearMap.mul F (TwoStepNilpotentAlgebrasOneDimensionalSquare d F B)

/-- Squaring in `N(B)`, `x ↦ x^2 := xx`, which is `B(u, u) z` for `x = u + az`: the coordinates of
`x^2` in the basis `v_1, …, v_{d-1}, z` as polynomials in the coordinates of `x`. -/
noncomputable def twoStepNilpotentSquaring (d : ℕ) (F : Type*) [Field F]
    (B : Matrix (Fin (d - 1)) (Fin (d - 1)) F) : Fin d → MvPolynomial (Fin d) F :=
  diagonalPolynomial (TwoStepNilpotentAlgebrasOneDimensionalSquare.basis d F B)
    (TwoStepNilpotentAlgebrasOneDimensionalSquare.basis d F B)
    (LinearMap.mul F (TwoStepNilpotentAlgebrasOneDimensionalSquare d F B))

/-- The commutator of `N(B)`, the bilinear map `(x, y) ↦ [x, y] := xy - yx`, which is
`(B(u, v) - B(v, u)) z` for `x = u + az` and `y = v + bz`. -/
noncomputable def twoStepNilpotentCommutator (d : ℕ) (F : Type*) [Field F]
    (B : Matrix (Fin (d - 1)) (Fin (d - 1)) F) :
    TwoStepNilpotentAlgebrasOneDimensionalSquare d F B →ₗ[F]
      TwoStepNilpotentAlgebrasOneDimensionalSquare d F B →ₗ[F]
        TwoStepNilpotentAlgebrasOneDimensionalSquare d F B :=
  commutatorMap F (TwoStepNilpotentAlgebrasOneDimensionalSquare d F B)

end Catalogue
