import Catalogue.So3LieAlgebra
import Catalogue.Support.CliffordLie

/-! The Lie algebra `se(3)` of twists and its bracket: O000324 (Lie algebra se(3)) and M001115 (Lie
bracket of se(3)).

The Lie algebra `se(3)_R` is given by its structure constants in the basis
`J_1, J_2, J_3, P_1, P_2, P_3` of the rotations followed by the translations:
`[J_a, J_b] = ∑ c, ε_abc J_c`, `[J_a, P_b] = ∑ c, ε_abc P_c`,
`[P_a, J_b] = -[J_b, P_a] = ∑ c, ε_abc P_c`, and `[P_a, P_b] = 0`. In the coordinates `(ω, v)` of a
twist the bracket is `[(ω_1, v_1), (ω_2, v_2)] = (ω_1 × ω_2, ω_1 × v_2 - ω_2 × v_1)`. The structure
constants are integers; they are alternating and satisfy the Jacobi equations, which is checked over
`ℤ` and carried to every commutative ring by the cast, so that the product is a Lie bracket. -/

namespace Catalogue

open OpenTanuki Module

/-- The component `a mod 3` of a basis index: the index in `{1, 2, 3}` (from `0`) of the rotation
`J_a` or translation `P_a` that it stands for. -/
def Se3LieAlgebra.component (a : Fin 6) : Fin 3 :=
  ⟨a % 3, Nat.mod_lt _ (by decide)⟩

/-- The structure constants of `se(3)_R`, in the basis `J_1, J_2, J_3, P_1, P_2, P_3`, where `ε_abc`
is the Levi-Civita symbol `So3LieAlgebra.tensor`: `[J_a, J_b] := ∑ c, ε_abc J_c`,
`[J_a, P_b] := ∑ c, ε_abc P_c`, `[P_a, J_b] := ∑ c, ε_abc P_c`, and `[P_a, P_b] := 0`, the indices
`0, 1, 2` standing for `J_1, J_2, J_3` and `3, 4, 5` for `P_1, P_2, P_3`. -/
def Se3LieAlgebra.tensor (R : Type*) [CommRing R] : Tensor 6 6 6 R :=
  fun a b c =>
    let ε := So3LieAlgebra.tensor R (Se3LieAlgebra.component a) (Se3LieAlgebra.component b)
      (Se3LieAlgebra.component c)
    if (a : ℕ) < 3 ∧ (b : ℕ) < 3 ∧ (c : ℕ) < 3 then ε
    else if (a : ℕ) < 3 ∧ 3 ≤ (b : ℕ) ∧ 3 ≤ (c : ℕ) then ε
    else if 3 ≤ (a : ℕ) ∧ (b : ℕ) < 3 ∧ 3 ≤ (c : ℕ) then ε
    else 0

/-- The Lie algebra `se(3)_R` of twists over a commutative ring `R`: the free `R`-module with basis
`J_1, J_2, J_3, P_1, P_2, P_3` and the bracket `[J_a, J_b] := ∑ c, ε_abc J_c`,
`[J_a, P_b] := ∑ c, ε_abc P_c`, `[P_a, P_b] := 0`, the product of this type. -/
abbrev Se3LieAlgebra (R : Type*) [CommRing R] : Type _ :=
  StructAlg R (Se3LieAlgebra.tensor R)

/-- The basis `J_1, J_2, J_3, P_1, P_2, P_3` of the algebra. -/
noncomputable def Se3LieAlgebra.basis (R : Type*) [CommRing R] :
    Basis (Fin 6) R (Se3LieAlgebra R) :=
  StructAlg.basis

namespace Se3LieAlgebra

/-- The structure constants are the images of the integer ones. -/
theorem tensor_cast {R : Type*} [CommRing R] (a b c : Fin 6) :
    tensor R a b c = 1 * (Int.castRingHom R) (tensor ℤ a b c) := by
  simp only [tensor, So3LieAlgebra.tensor, one_mul]
  split_ifs <;> simp

/-- Over `ℤ` the structure constants vanish on the diagonal. -/
theorem tensor_diag : ∀ a c : Fin 6, tensor ℤ a a c = 0 := by
  decide

/-- Over `ℤ` the structure constants are antisymmetric. -/
theorem tensor_anti : ∀ a b c : Fin 6, tensor ℤ a b c = -tensor ℤ b a c := by
  decide

/-- Over `ℤ` the structure constants satisfy the Jacobi equations. -/
theorem tensor_jacobi : ∀ a b c e : Fin 6, ∑ m, tensor ℤ b c m * tensor ℤ a m e =
    ∑ m, tensor ℤ a b m * tensor ℤ m c e + ∑ m, tensor ℤ a c m * tensor ℤ b m e := by
  decide +kernel

/-- The structure constants over `R` are alternating and satisfy the Jacobi equations. -/
theorem tensor_lie (R : Type*) [CommRing R] :
    (∀ a c, tensor R a a c = 0) ∧ (∀ a b c, tensor R a b c = -tensor R b a c) ∧
      (∀ a b c e, ∑ m, tensor R b c m * tensor R a m e =
        ∑ m, tensor R a b m * tensor R m c e + ∑ m, tensor R a c m * tensor R b m e) :=
  StructAlg.lie_tensor_of_map (Int.castRingHom R) 1 tensor_cast tensor_diag tensor_anti
    tensor_jacobi

end Se3LieAlgebra

/-- The algebra is a Lie ring whose bracket is its product. -/
instance Se3LieAlgebra.instLieRing (R : Type*) [CommRing R] : LieRing (Se3LieAlgebra R) :=
  StructAlg.lieRing
    (StructAlg.mul_self_of_tensor (fun i j k => (Se3LieAlgebra.tensor_lie R).2.1 j i k)
      (Se3LieAlgebra.tensor_lie R).1)
    (StructAlg.leibniz_of_tensor (Se3LieAlgebra.tensor_lie R).2.2)

/-- The algebra is a Lie algebra over `R`. -/
instance Se3LieAlgebra.instLieAlgebra (R : Type*) [CommRing R] :
    LieAlgebra R (Se3LieAlgebra R) :=
  StructAlg.lieAlgebra
    (StructAlg.mul_self_of_tensor (fun i j k => (Se3LieAlgebra.tensor_lie R).2.1 j i k)
      (Se3LieAlgebra.tensor_lie R).1)
    (StructAlg.leibniz_of_tensor (Se3LieAlgebra.tensor_lie R).2.2)

/-- The bracket of `se(3)_R`, the bilinear map whose value on twists `(ω_1, v_1)` and `(ω_2, v_2)`,
given by their coordinates in `J_1, J_2, J_3` and `P_1, P_2, P_3`, is
`(ω_1 × ω_2, ω_1 × v_2 - ω_2 × v_1)`. -/
noncomputable def se3LieBracket (R : Type*) [CommRing R] :
    Se3LieAlgebra R →ₗ[R] Se3LieAlgebra R →ₗ[R] Se3LieAlgebra R :=
  LinearMap.mul R (Se3LieAlgebra R)

/-- The bracket map is the Lie bracket. -/
theorem se3LieBracket_apply {R : Type*} [CommRing R] (x y : Se3LieAlgebra R) :
    se3LieBracket R x y = ⁅x, y⁆ :=
  rfl

end Catalogue
