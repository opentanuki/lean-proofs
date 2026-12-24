import Catalogue.So3LieAlgebra
import Catalogue.Support.CliffordLie

/-! The Lorentz Lie algebra `so(1,3)` and its bracket: O000325 (Lorentz Lie algebra) and M001116
(Lie bracket of the Lorentz algebra).

The Lorentz algebra `so(1,3)_R` is given by its structure constants in the basis
`J_1, J_2, J_3, K_1, K_2, K_3` of the rotations followed by the boosts:
`[J_a, J_b] = ∑ c, ε_abc J_c`, `[J_a, K_b] = ∑ c, ε_abc K_c`,
`[K_a, J_b] = -[J_b, K_a] = ∑ c, ε_abc K_c`, and `[K_a, K_b] = -∑ c, ε_abc J_c`, as in the record.
That these are the commutators of the record's matrices `J_1 = E_32 - E_23`, `J_2 = E_13 - E_31`,
`J_3 = E_21 - E_12`, and `K_a = E_0a + E_a0` is checked outside Lean, not in Lean. The structure
constants are integers; they are alternating and satisfy the Jacobi equations, which is checked over
`ℤ` and carried to every commutative ring by the cast, so that the product is a Lie bracket. -/

namespace Catalogue

open OpenTanuki Module

/-- The component `a mod 3` of a basis index: the index in `{1, 2, 3}` (from `0`) of the rotation
`J_a` or boost `K_a` that it stands for. -/
def LorentzLieAlgebra.component (a : Fin 6) : Fin 3 :=
  ⟨a % 3, Nat.mod_lt _ (by decide)⟩

/-- The structure constants of the Lorentz algebra `so(1,3)_R`, in the basis
`J_1, J_2, J_3, K_1, K_2, K_3`, where `ε_abc` is the Levi-Civita symbol `So3LieAlgebra.tensor`:
`[J_a, J_b] := ∑ c, ε_abc J_c`, `[J_a, K_b] := ∑ c, ε_abc K_c`, `[K_a, J_b] := ∑ c, ε_abc K_c`, and
`[K_a, K_b] := -∑ c, ε_abc J_c`, the indices `0, 1, 2` standing for `J_1, J_2, J_3` and `3, 4, 5`
for `K_1, K_2, K_3`. -/
def LorentzLieAlgebra.tensor (R : Type*) [CommRing R] : Tensor 6 6 6 R :=
  fun a b c =>
    let ε := So3LieAlgebra.tensor R (LorentzLieAlgebra.component a) (LorentzLieAlgebra.component b)
      (LorentzLieAlgebra.component c)
    if (a : ℕ) < 3 ∧ (b : ℕ) < 3 ∧ (c : ℕ) < 3 then ε
    else if (a : ℕ) < 3 ∧ 3 ≤ (b : ℕ) ∧ 3 ≤ (c : ℕ) then ε
    else if 3 ≤ (a : ℕ) ∧ (b : ℕ) < 3 ∧ 3 ≤ (c : ℕ) then ε
    else if 3 ≤ (a : ℕ) ∧ 3 ≤ (b : ℕ) ∧ (c : ℕ) < 3 then -ε else 0

/-- The Lorentz algebra `so(1,3)_R` over a commutative ring `R`: the free `R`-module with basis
`J_1, J_2, J_3, K_1, K_2, K_3` and the bracket `[J_a, J_b] := ∑ c, ε_abc J_c`,
`[J_a, K_b] := ∑ c, ε_abc K_c`, `[K_a, K_b] := -∑ c, ε_abc J_c`, the product of this type. -/
abbrev LorentzLieAlgebra (R : Type*) [CommRing R] : Type _ :=
  StructAlg R (LorentzLieAlgebra.tensor R)

/-- The basis `J_1, J_2, J_3, K_1, K_2, K_3` of the algebra. -/
noncomputable def LorentzLieAlgebra.basis (R : Type*) [CommRing R] :
    Basis (Fin 6) R (LorentzLieAlgebra R) :=
  StructAlg.basis

namespace LorentzLieAlgebra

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

end LorentzLieAlgebra

/-- The algebra is a Lie ring whose bracket is its product. -/
instance LorentzLieAlgebra.instLieRing (R : Type*) [CommRing R] : LieRing (LorentzLieAlgebra R) :=
  StructAlg.lieRing
    (StructAlg.mul_self_of_tensor (fun i j k => (LorentzLieAlgebra.tensor_lie R).2.1 j i k)
      (LorentzLieAlgebra.tensor_lie R).1)
    (StructAlg.leibniz_of_tensor (LorentzLieAlgebra.tensor_lie R).2.2)

/-- The algebra is a Lie algebra over `R`. -/
instance LorentzLieAlgebra.instLieAlgebra (R : Type*) [CommRing R] :
    LieAlgebra R (LorentzLieAlgebra R) :=
  StructAlg.lieAlgebra
    (StructAlg.mul_self_of_tensor (fun i j k => (LorentzLieAlgebra.tensor_lie R).2.1 j i k)
      (LorentzLieAlgebra.tensor_lie R).1)
    (StructAlg.leibniz_of_tensor (LorentzLieAlgebra.tensor_lie R).2.2)

/-- The bracket of `so(1,3)_R`, the bilinear map whose value on elements `(a_1, b_1)` and
`(a_2, b_2)`, given by their coordinates in `J_1, J_2, J_3` and `K_1, K_2, K_3`, is
`(a_1 × a_2 - b_1 × b_2, a_1 × b_2 - a_2 × b_1)`. -/
noncomputable def lorentzLieBracket (R : Type*) [CommRing R] :
    LorentzLieAlgebra R →ₗ[R] LorentzLieAlgebra R →ₗ[R] LorentzLieAlgebra R :=
  LinearMap.mul R (LorentzLieAlgebra R)

/-- The bracket map is the Lie bracket. -/
theorem lorentzLieBracket_apply {R : Type*} [CommRing R] (x y : LorentzLieAlgebra R) :
    lorentzLieBracket R x y = ⁅x, y⁆ :=
  rfl

end Catalogue
