import Catalogue.Support.LeibnizNilpotent

/-! The filiform Lie algebras `𝔪_2(n)` and their bracket: O000209 (Filiform Lie algebras m2(n))
and M000459 (Bracket of the filiform Lie algebras m2(n)).

The Lie algebra `𝔪_2(n)` is given by its structure constants in the basis `e_1, …, e_n`, where
`e_i` has index `i - 1`, and its product is its bracket. The bracket of `e_i` and `e_j` is a
multiple of `e_{i+j}`, which reduces the Jacobi identity to an identity of the coefficients. The
definitions make sense for every `n`, and the record takes `n ≥ 5`. -/

namespace Catalogue

open OpenTanuki Module

namespace FiliformLieAlgebrasM2

/-- The listed brackets of `𝔪_2(n)` before antisymmetry, with `e_i` at index `i - 1`:
`[e_1, e_i] := e_{i+1}` for `2 ≤ i ≤ n - 1` and `[e_2, e_j] := e_{j+2}` for `3 ≤ j ≤ n - 2`. -/
def listed (n : ℕ) (R : Type*) [CommRing R] (a b c : ℕ) : R :=
  (if a + 1 = 1 ∧ 2 ≤ b + 1 ∧ b + 1 ≤ n - 1 ∧ c + 1 = b + 1 + 1 then 1 else 0) +
    (if a + 1 = 2 ∧ 3 ≤ b + 1 ∧ b + 1 ≤ n - 2 ∧ c + 1 = b + 1 + 2 then 1 else 0)

/-- The structure constants of `𝔪_2(n)`: the listed brackets `[e_1, e_i] := e_{i+1}` for
`2 ≤ i ≤ n - 1` and `[e_2, e_j] := e_{j+2}` for `3 ≤ j ≤ n - 2`, extended by antisymmetry. -/
def tensor (n : ℕ) (R : Type*) [CommRing R] : Tensor n n n R :=
  fun a b c => listed n R a b c - listed n R b a c

end FiliformLieAlgebrasM2

/-- The filiform Lie algebra `𝔪_2(n)` over a field `F`: the Lie algebra with basis `e_1, …, e_n`
whose nonzero brackets of basis elements are, up to antisymmetry, `[e_1, e_i] := e_{i+1}` for
`2 ≤ i ≤ n - 1` and `[e_2, e_j] := e_{j+2}` for `3 ≤ j ≤ n - 2`, the product of this type. -/
abbrev FiliformLieAlgebrasM2 (n : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (FiliformLieAlgebrasM2.tensor n F)

/-- The basis `e_1, …, e_n` of `𝔪_2(n)`. -/
noncomputable def FiliformLieAlgebrasM2.basis (n : ℕ) (F : Type*) [Field F] :
    Basis (Fin n) F (FiliformLieAlgebrasM2 n F) :=
  StructAlg.basis

namespace FiliformLieAlgebrasM2

/-- The coefficient of `e_{a+b+2}` in the bracket of the basis elements at the indices `a` and `b`,
without the upper bounds, which hold whenever `e_{a+b+2}` exists. -/
def weight (R : Type*) [CommRing R] (a b : ℕ) : R :=
  (if a = 0 ∧ 1 ≤ b then 1 else 0) + (if a = 1 ∧ 2 ≤ b then 1 else 0) -
    ((if b = 0 ∧ 1 ≤ a then 1 else 0) + (if b = 1 ∧ 2 ≤ a then 1 else 0))

/-- The structure constants in graded form: the bracket of the basis elements at the indices `a`
and `b` is a multiple of the basis element at the index `a + b + 1`. -/
theorem tensor_eq (n : ℕ) (R : Type*) [CommRing R] (a b c : Fin n) :
    tensor n R a b c = if (c : ℕ) = a + b + 1 then weight R a b else 0 := by
  have hc := c.2
  simp only [tensor, listed, weight]
  split_ifs <;> first | (exfalso; omega) | ring

/-- The bracket of `𝔪_2(n)` is alternating. -/
theorem mul_self (n : ℕ) (F : Type*) [Field F] (x : FiliformLieAlgebrasM2 n F) : x * x = 0 :=
  StructAlg.mul_self_of_tensor (fun a b c => by simp only [tensor]; ring)
    (fun a c => by simp only [tensor, sub_self]) x

/-- The bracket of `𝔪_2(n)` satisfies the Jacobi identity in Leibniz form. -/
theorem leibniz (n : ℕ) (F : Type*) [Field F] (x y z : FiliformLieAlgebrasM2 n F) :
    x * (y * z) = x * y * z + y * (x * z) :=
  StructAlg.leibniz_of_additive (weight F) (tensor_eq n F)
    (fun i j k _ => by
      rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> rcases k with _ | _ | k <;>
        simp [weight]) x y z

end FiliformLieAlgebrasM2

/-- `𝔪_2(n)` is a Lie ring whose bracket is its product. -/
instance FiliformLieAlgebrasM2.instLieRing (n : ℕ) (F : Type*) [Field F] :
    LieRing (FiliformLieAlgebrasM2 n F) :=
  StructAlg.lieRing (FiliformLieAlgebrasM2.mul_self n F) (FiliformLieAlgebrasM2.leibniz n F)

/-- `𝔪_2(n)` is a Lie algebra over `F`. -/
instance FiliformLieAlgebrasM2.instLieAlgebra (n : ℕ) (F : Type*) [Field F] :
    LieAlgebra F (FiliformLieAlgebrasM2 n F) :=
  StructAlg.lieAlgebra (FiliformLieAlgebrasM2.mul_self n F) (FiliformLieAlgebrasM2.leibniz n F)

/-- The bracket of `𝔪_2(n)`, the bilinear map `(x, y) ↦ [x, y]`. -/
noncomputable def filiformLieBracketM2 (n : ℕ) (F : Type*) [Field F] :
    FiliformLieAlgebrasM2 n F →ₗ[F] FiliformLieAlgebrasM2 n F →ₗ[F] FiliformLieAlgebrasM2 n F :=
  LinearMap.mul F (FiliformLieAlgebrasM2 n F)

/-- The bracket map of `𝔪_2(n)` is the Lie bracket. -/
theorem filiformLieBracketM2_apply (n : ℕ) (F : Type*) [Field F] (x y : FiliformLieAlgebrasM2 n F) :
    filiformLieBracketM2 n F x y = ⁅x, y⁆ :=
  rfl

end Catalogue
