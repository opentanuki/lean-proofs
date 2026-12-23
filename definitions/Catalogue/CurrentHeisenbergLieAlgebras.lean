import Catalogue.HeisenbergLieAlgebras

/-! The current Heisenberg Lie algebras over the dual numbers and their bracket: O000205 (Current
Heisenberg Lie algebras over the dual numbers) and M000455 (Current Heisenberg Lie bracket).

The Lie algebra `𝔥_{2m+1}(F) ⊗ F[t]/(t^2)` is given by its structure constants in the basis
`x_1, …, x_m, y_1, …, y_m, z, x_1 t, …, x_m t, y_1 t, …, y_m t, z t`, at the indices
`0, …, 4m + 1` in this order, and its product is its bracket. The basis element `a t^s` has the
index `s (2m + 1) + i` when `a` has the index `i` in the basis of `𝔥_{2m+1}(F)`. Every bracket
lies in the span of `z` and `z t`, which brackets to zero with everything, so the bracket is a Lie
bracket. The definitions make sense for every `m`, and the record takes `m ≥ 1`. -/

namespace Catalogue

open OpenTanuki Module

/-- The structure constants of `𝔥_{2m+1} ⊗ F[t]/(t^2)`: `[a t^s, b t^u] := [a, b] t^{s+u}` for
basis elements `a, b` of `𝔥_{2m+1}` and `s, u ∈ {0, 1}`, which is zero when `s + u = 2`. The
element `a t^s` has the index `s (2m + 1) + i` for the index `i` of `a`. -/
def CurrentHeisenbergLieAlgebras.tensor (m : ℕ) (R : Type*) [CommRing R] :
    Tensor (4 * m + 2) (4 * m + 2) (4 * m + 2) R :=
  fun a b c =>
    if (a : ℕ) / (2 * m + 1) + (b : ℕ) / (2 * m + 1) = (c : ℕ) / (2 * m + 1) then
      HeisenbergLieAlgebras.tensor m R ⟨a % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
        ⟨b % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ ⟨c % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
    else 0

/-- The current Heisenberg Lie algebra `𝔥_{2m+1}(F) ⊗ F[t]/(t^2)` over a field `F`: the Lie
algebra with basis `x_1, …, x_m, y_1, …, y_m, z, x_1 t, …, y_m t, z t` and bracket
`[a ⊗ f, b ⊗ g] := [a, b] ⊗ fg`, whose nonzero brackets are, up to antisymmetry,
`[x_i, y_i] = z`, `[x_i, y_i t] = z t`, and `[x_i t, y_i] = z t`. -/
abbrev CurrentHeisenbergLieAlgebras (m : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (CurrentHeisenbergLieAlgebras.tensor m F)

/-- The basis `x_1, …, x_m, y_1, …, y_m, z, x_1 t, …, x_m t, y_1 t, …, y_m t, z t` of
`𝔥_{2m+1}(F) ⊗ F[t]/(t^2)`. -/
noncomputable def CurrentHeisenbergLieAlgebras.basis (m : ℕ) (F : Type*) [Field F] :
    Basis (Fin (4 * m + 2)) F (CurrentHeisenbergLieAlgebras m F) :=
  StructAlg.basis

namespace CurrentHeisenbergLieAlgebras

/-- The structure constants are alternating. -/
theorem tensor_swap (m : ℕ) (R : Type*) [CommRing R] (a b c : Fin (4 * m + 2)) :
    tensor m R b a c = -tensor m R a b c := by
  simp only [tensor, add_comm ((b : ℕ) / (2 * m + 1))]
  split_ifs
  · exact HeisenbergLieAlgebras.tensor_swap m R _ _ _
  · simp

/-- The bracket of a basis element with itself is zero. -/
theorem tensor_self (m : ℕ) (R : Type*) [CommRing R] (a c : Fin (4 * m + 2)) :
    tensor m R a a c = 0 := by
  simp only [tensor]
  split_ifs
  · exact HeisenbergLieAlgebras.tensor_self m R _ _
  · rfl

/-- A product of basis elements is a combination of `z` and `z t`, which bracket to zero with
every basis element. -/
theorem tensor_central (m : ℕ) (R : Type*) [CommRing R] (a b c : Fin (4 * m + 2))
    (h : tensor m R a b c ≠ 0) (k l : Fin (4 * m + 2)) :
    tensor m R c k l = 0 ∧ tensor m R k c l = 0 := by
  simp only [tensor] at h ⊢
  split_ifs at h with h1
  · have hz := HeisenbergLieAlgebras.tensor_central m R _ _ _ h
    constructor
    · split_ifs
      · exact (hz _ _).1
      · rfl
    · split_ifs
      · exact (hz _ _).2
      · rfl
  · exact absurd rfl h

/-- The bracket of `𝔥_{2m+1}(F) ⊗ F[t]/(t^2)` is alternating. -/
theorem mul_self (m : ℕ) (F : Type*) [Field F] (x : CurrentHeisenbergLieAlgebras m F) :
    x * x = 0 :=
  StructAlg.mul_self_of_tensor (tensor_swap m F) (tensor_self m F) x

/-- The bracket of `𝔥_{2m+1}(F) ⊗ F[t]/(t^2)` satisfies the Jacobi identity in Leibniz form,
since every product of three elements vanishes. -/
theorem leibniz (m : ℕ) (F : Type*) [Field F] (x y z : CurrentHeisenbergLieAlgebras m F) :
    x * (y * z) = x * y * z + y * (x * z) := by
  have h1 := StructAlg.mul_mul_eq_zero (fun a b c h k l => (tensor_central m F a b c h k l).1)
  have h2 := StructAlg.mul_mul_eq_zero' (fun b c a h i l => (tensor_central m F b c a h i l).2)
  rw [h2, h2, h1, add_zero]

end CurrentHeisenbergLieAlgebras

/-- `𝔥_{2m+1}(F) ⊗ F[t]/(t^2)` is a Lie ring whose bracket is its product. -/
instance CurrentHeisenbergLieAlgebras.instLieRing (m : ℕ) (F : Type*) [Field F] :
    LieRing (CurrentHeisenbergLieAlgebras m F) :=
  StructAlg.lieRing (CurrentHeisenbergLieAlgebras.mul_self m F)
    (CurrentHeisenbergLieAlgebras.leibniz m F)

/-- `𝔥_{2m+1}(F) ⊗ F[t]/(t^2)` is a Lie algebra over `F`. -/
instance CurrentHeisenbergLieAlgebras.instLieAlgebra (m : ℕ) (F : Type*) [Field F] :
    LieAlgebra F (CurrentHeisenbergLieAlgebras m F) :=
  StructAlg.lieAlgebra (CurrentHeisenbergLieAlgebras.mul_self m F)
    (CurrentHeisenbergLieAlgebras.leibniz m F)

/-- The bracket of `𝔥_{2m+1}(F) ⊗ F[t]/(t^2)`, the bilinear map `(x, y) ↦ [x, y]`. -/
noncomputable def currentHeisenbergLieBracket (m : ℕ) (F : Type*) [Field F] :
    CurrentHeisenbergLieAlgebras m F →ₗ[F] CurrentHeisenbergLieAlgebras m F →ₗ[F]
      CurrentHeisenbergLieAlgebras m F :=
  LinearMap.mul F (CurrentHeisenbergLieAlgebras m F)

/-- The bracket map of `𝔥_{2m+1}(F) ⊗ F[t]/(t^2)` is the Lie bracket. -/
theorem currentHeisenbergLieBracket_apply (m : ℕ) (F : Type*) [Field F]
    (x y : CurrentHeisenbergLieAlgebras m F) : currentHeisenbergLieBracket m F x y = ⁅x, y⁆ :=
  rfl

end Catalogue
