import Catalogue.Support.LeibnizNilpotent
import OpenTanuki.Catalogue.Hessian

/-! The Heisenberg Lie algebras and their bracket: O000204 (Heisenberg Lie algebras) and M000454
(Heisenberg Lie bracket).

The Lie algebra `𝔥_{2m+1}(F)` is given by its structure constants in the basis
`x_1, …, x_m, y_1, …, y_m, z`, at the indices `0, …, 2m` in this order, and its product is its
bracket. The constants agree with the library's tensor `Tensor.heisenberg`. Every product of
three elements vanishes, which makes the bracket a Lie bracket and the product associative. The
definitions make sense for every `m`, and the record takes `m ≥ 1`. -/

namespace Catalogue

open OpenTanuki Module

/-- The structure constants of `𝔥_{2m+1}`: in the basis `x_1, …, x_m, y_1, …, y_m, z`, at the
indices `0, …, 2m`, the only nonzero brackets of basis elements are `[x_i, y_i] := z` and
`[y_i, x_i] := -z`. -/
def HeisenbergLieAlgebras.tensor (m : ℕ) (R : Type*) [CommRing R] :
    Tensor (2 * m + 1) (2 * m + 1) (2 * m + 1) R :=
  fun a b c =>
    if (c : ℕ) = 2 * m ∧ (a : ℕ) < m ∧ (b : ℕ) = a + m then 1
    else if (c : ℕ) = 2 * m ∧ (b : ℕ) < m ∧ (a : ℕ) = b + m then -1
    else 0

/-- The Heisenberg Lie algebra `𝔥_{2m+1}(F)` over a field `F`: the vector space with basis
`x_1, …, x_m, y_1, …, y_m, z` whose only nonzero brackets of basis elements are `[x_i, y_i] := z`
and `[y_i, x_i] := -z`, the product of this type. -/
abbrev HeisenbergLieAlgebras (m : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (HeisenbergLieAlgebras.tensor m F)

/-- The basis `x_1, …, x_m, y_1, …, y_m, z` of `𝔥_{2m+1}(F)`. -/
noncomputable def HeisenbergLieAlgebras.basis (m : ℕ) (F : Type*) [Field F] :
    Basis (Fin (2 * m + 1)) F (HeisenbergLieAlgebras m F) :=
  StructAlg.basis

namespace HeisenbergLieAlgebras

/-- The structure constants are the library's Heisenberg tensor. -/
theorem tensor_eq_heisenberg (m : ℕ) (R : Type*) [CommRing R] :
    tensor m R = Tensor.heisenberg R m := by
  funext a b c
  simp only [tensor, Tensor.heisenberg]
  split_ifs <;> first | rfl | omega

/-- The structure constants are alternating. -/
theorem tensor_swap (m : ℕ) (R : Type*) [CommRing R] (a b c : Fin (2 * m + 1)) :
    tensor m R b a c = -tensor m R a b c := by
  simp only [tensor]
  split_ifs <;> first | simp | omega

/-- The bracket of a basis element with itself is zero. -/
theorem tensor_self (m : ℕ) (R : Type*) [CommRing R] (a c : Fin (2 * m + 1)) :
    tensor m R a a c = 0 := by
  simp only [tensor]
  split_ifs <;> first | rfl | omega

/-- A product of basis elements is a multiple of `z`, which brackets to zero with every basis
element. -/
theorem tensor_central (m : ℕ) (R : Type*) [CommRing R] (a b c : Fin (2 * m + 1))
    (h : tensor m R a b c ≠ 0) (k l : Fin (2 * m + 1)) :
    tensor m R c k l = 0 ∧ tensor m R k c l = 0 := by
  simp only [tensor] at h ⊢
  split_ifs at h ⊢ <;> first | exact ⟨rfl, rfl⟩ | omega | simp_all

/-- The bracket of `𝔥_{2m+1}(F)` is alternating. -/
theorem mul_self (m : ℕ) (F : Type*) [Field F] (x : HeisenbergLieAlgebras m F) : x * x = 0 :=
  StructAlg.mul_self_of_tensor (tensor_swap m F) (tensor_self m F) x

/-- Every product `(xy)z` in `𝔥_{2m+1}(F)` vanishes. -/
theorem mul_mul (m : ℕ) (F : Type*) [Field F] (x y z : HeisenbergLieAlgebras m F) :
    x * y * z = 0 :=
  StructAlg.mul_mul_eq_zero (fun a b c h k l => (tensor_central m F a b c h k l).1) x y z

/-- Every product `x(yz)` in `𝔥_{2m+1}(F)` vanishes. -/
theorem mul_mul' (m : ℕ) (F : Type*) [Field F] (x y z : HeisenbergLieAlgebras m F) :
    x * (y * z) = 0 :=
  StructAlg.mul_mul_eq_zero' (fun b c a h i l => (tensor_central m F b c a h i l).2) x y z

/-- The bracket of `𝔥_{2m+1}(F)` satisfies the Jacobi identity in Leibniz form. -/
theorem leibniz (m : ℕ) (F : Type*) [Field F] (x y z : HeisenbergLieAlgebras m F) :
    x * (y * z) = x * y * z + y * (x * z) := by
  rw [mul_mul', mul_mul', mul_mul, add_zero]

end HeisenbergLieAlgebras

/-- `𝔥_{2m+1}(F)` is a Lie ring whose bracket is its product. -/
instance HeisenbergLieAlgebras.instLieRing (m : ℕ) (F : Type*) [Field F] :
    LieRing (HeisenbergLieAlgebras m F) :=
  StructAlg.lieRing (HeisenbergLieAlgebras.mul_self m F) (HeisenbergLieAlgebras.leibniz m F)

/-- `𝔥_{2m+1}(F)` is a Lie algebra over `F`. -/
instance HeisenbergLieAlgebras.instLieAlgebra (m : ℕ) (F : Type*) [Field F] :
    LieAlgebra F (HeisenbergLieAlgebras m F) :=
  StructAlg.lieAlgebra (HeisenbergLieAlgebras.mul_self m F) (HeisenbergLieAlgebras.leibniz m F)

/-- The bracket of `𝔥_{2m+1}(F)`, the bilinear map `(x, y) ↦ [x, y]`. -/
noncomputable def heisenbergLieBracket (m : ℕ) (F : Type*) [Field F] :
    HeisenbergLieAlgebras m F →ₗ[F] HeisenbergLieAlgebras m F →ₗ[F] HeisenbergLieAlgebras m F :=
  LinearMap.mul F (HeisenbergLieAlgebras m F)

/-- The bracket map of `𝔥_{2m+1}(F)` is the Lie bracket. -/
theorem heisenbergLieBracket_apply (m : ℕ) (F : Type*) [Field F] (x y : HeisenbergLieAlgebras m F) :
    heisenbergLieBracket m F x y = ⁅x, y⁆ :=
  rfl

end Catalogue
