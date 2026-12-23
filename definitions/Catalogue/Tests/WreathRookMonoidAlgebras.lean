import Catalogue.WreathRookMonoidAlgebras
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! Checks of the wreath rook monoid algebra definitions against the records O000292, M000542,
M000883, M000884, and M000916, for the groups `ℤ/2` (written `Multiplicative (Fin 2)`, enumerated by
`Multiplicative.ofAdd`) and `S₃` (Mathlib's dihedral group of order `6`, enumerated as `r 0, r 1, r
2, sr 0, sr 1, sr 2`). The elements, their order, the products, and the inverses were computed
outside Lean from the records' text: all pairs of a partial bijection and labels in `G` on its
domain, written as words of pairs with `(0, 0)` outside the domain and the labels as their positions
in the enumeration, sorted lexicographically, multiplied by `(σ, g)(τ, h) = (στ, x ↦ g(τ(x)) h(x))`,
and inverted by `(σ, g)⁻¹ = (σ⁻¹, y ↦ g(σ⁻¹(y))⁻¹)`, with the group `S₃` multiplied as Mathlib's
`DihedralGroup 3`. -/

namespace Catalogue.Tests.WreathRookMonoidAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The group `ℤ/2`, enumerated as `0, 1`. -/
abbrev eG : Fin 2 ≃ Multiplicative (Fin 2) := Multiplicative.ofAdd

/-- The group `S₃`, Mathlib's dihedral group of order `6`, enumerated as `r 0, r 1, r 2, sr 0, sr 1, sr 2`. -/
def eS : Fin 6 ≃ DihedralGroup 3 where
  toFun k := if (k : ℕ) < 3 then DihedralGroup.r (k : ℕ) else DihedralGroup.sr ((k : ℕ) - 3 : ℕ)
  invFun
    | .r i => ⟨i.val, by have := ZMod.val_lt i; omega⟩
    | .sr i => ⟨i.val + 3, by have := ZMod.val_lt i; omega⟩
  left_inv k := by fin_cases k <;> rfl
  right_inv g := by
    cases g with
    | r i => fin_cases i <;> rfl
    | sr i => fin_cases i <;> rfl

/-! ### The group `G = ℤ/2` -/

/-! The number of elements is `∑_k C(n, k)^2 k! |G|^k`, which is `3, 17` for `n = 1, 2` and `|G| = 2`. -/

example : (WreathRookMonoidAlgebras.monoid 1 eG).elems.length = 3 := by decide

example : (WreathRookMonoidAlgebras.monoid 2 eG).elems.length = 17 := by decide

/-! The elements for `n = 1`, in the order of the basis. -/

example : (WreathRookMonoidAlgebras.monoid 1 eG).elems.map (fun w => w.map fun p => (p.1, ((Multiplicative.toAdd p.2 : Fin 2) : ℕ))) =
    [[(0, 0)], [(1, 0)], [(1, 1)]] := by
  decide

/-! Products of basis elements for `n = 2`. -/

-- [(0, 0), (2, 1)] * [(0, 0), (1, 1)] = [(0, 0), (0, 0)]
example (F : Type*) [Field F] :
    WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 4) * WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 2) =
      WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [(1, 1), (0, 0)] * [(0, 0), (2, 0)] = [(0, 0), (0, 0)]
example (F : Type*) [Field F] :
    WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 8) * WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 3) =
      WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [(2, 1), (1, 0)] * [(2, 1), (0, 0)] = [(1, 1), (0, 0)]
example (F : Type*) [Field F] :
    WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 15) * WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 14) =
      WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 8) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [(2, 1), (1, 0)] * [(2, 0), (1, 0)] = [(1, 0), (2, 1)]
example (F : Type*) [Field F] :
    WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 15) * WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 12) =
      WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 7) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [(1, 0), (2, 0)] * [(0, 0), (2, 0)] = [(0, 0), (2, 0)]
example (F : Type*) [Field F] :
    WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 6) * WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 3) =
      WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 3) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [(2, 1), (1, 0)] * [(0, 0), (0, 0)] = [(0, 0), (0, 0)]
example (F : Type*) [Field F] :
    WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 15) * WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 0) =
      WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [(2, 0), (1, 0)] * [(2, 0), (1, 1)] = [(1, 0), (2, 1)]
example (F : Type*) [Field F] :
    WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 12) * WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 13) =
      WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 7) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [(0, 0), (0, 0)] * [(2, 1), (0, 0)] = [(0, 0), (0, 0)]
example (F : Type*) [Field F] :
    WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 0) * WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 14) =
      WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [(1, 1), (0, 0)] * [(1, 0), (2, 1)] = [(1, 1), (0, 0)]
example (F : Type*) [Field F] :
    WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 8) * WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 7) =
      WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 8) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [(0, 0), (2, 0)] * [(1, 1), (2, 1)] = [(0, 0), (2, 1)]
example (F : Type*) [Field F] :
    WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 3) * WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 10) =
      WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 4) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [(0, 0), (0, 0)] * [(0, 0), (0, 0)] = [(0, 0), (0, 0)]
example (F : Type*) [Field F] :
    WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 0) * WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 0) =
      WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

example (F : Type*) [Field F] : (1 : WreathRookMonoidAlgebras 2 eG F) = WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 6) :=
  ListMonoid.one_eq_basis _ F (by decide)

example (F : Type*) [Field F] :
    wreathRookMonoidMultiplication 2 eG F (WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 4)) (WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 2)) =
      WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 0) := by
  rw [wreathRookMonoidMultiplication, LinearMap.mul_apply']
  exact ListMonoid.basis_mul_basis _ F (by decide)

/-! A commutator for `n = 2`: [(0, 0), (1, 0)] and [(0, 0), (2, 0)] do not commute. -/

example (F : Type*) [Field F] :
    wreathRookMonoidCommutator 2 eG F (WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 1)) (WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 3)) =
      WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 1) - WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 0) := by
  have h₁ : WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 1) * WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 3) = WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 1) :=
    ListMonoid.basis_mul_basis _ F (by decide)
  have h₂ : WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 3) * WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 1) = WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 0) :=
    ListMonoid.basis_mul_basis _ F (by decide)
  simp [wreathRookMonoidCommutator, h₁, h₂]

/-! Squaring for `n = 1`, from the products of the 3 basis elements. -/

example (F : Type*) [Field F] :
    wreathRookMonoidSquaring 1 eG F ((WreathRookMonoidAlgebras.monoid 1 eG).index 0) =
      X ((WreathRookMonoidAlgebras.monoid 1 eG).index 0) ^ 2 + 2 * X ((WreathRookMonoidAlgebras.monoid 1 eG).index 0) * X ((WreathRookMonoidAlgebras.monoid 1 eG).index 1) + 2 * X ((WreathRookMonoidAlgebras.monoid 1 eG).index 0) * X ((WreathRookMonoidAlgebras.monoid 1 eG).index 2) := by
  simp only [wreathRookMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    WreathRookMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (WreathRookMonoidAlgebras.monoid 1 eG).elems.length = 3 by decide), Fin.sum_univ_three]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

example (F : Type*) [Field F] :
    wreathRookMonoidSquaring 1 eG F ((WreathRookMonoidAlgebras.monoid 1 eG).index 1) =
      X ((WreathRookMonoidAlgebras.monoid 1 eG).index 1) ^ 2 + X ((WreathRookMonoidAlgebras.monoid 1 eG).index 2) ^ 2 := by
  simp only [wreathRookMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    WreathRookMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (WreathRookMonoidAlgebras.monoid 1 eG).elems.length = 3 by decide), Fin.sum_univ_three]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

example (F : Type*) [Field F] :
    wreathRookMonoidSquaring 1 eG F ((WreathRookMonoidAlgebras.monoid 1 eG).index 2) =
      2 * X ((WreathRookMonoidAlgebras.monoid 1 eG).index 1) * X ((WreathRookMonoidAlgebras.monoid 1 eG).index 2) := by
  simp only [wreathRookMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    WreathRookMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (WreathRookMonoidAlgebras.monoid 1 eG).elems.length = 3 by decide), Fin.sum_univ_three]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

/-! The anti-involution `e_σ ↦ e_{σ⁻¹}` for `n = 2`, on every basis element. -/

-- [(0, 0), (0, 0)]⁻¹ = [(0, 0), (0, 0)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 2 eG F (WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 0)) = WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 0) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(0, 0), (1, 0)]⁻¹ = [(2, 0), (0, 0)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 2 eG F (WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 1)) = WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 11) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(0, 0), (1, 1)]⁻¹ = [(2, 1), (0, 0)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 2 eG F (WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 2)) = WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 14) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(0, 0), (2, 0)]⁻¹ = [(0, 0), (2, 0)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 2 eG F (WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 3)) = WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 3) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(0, 0), (2, 1)]⁻¹ = [(0, 0), (2, 1)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 2 eG F (WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 4)) = WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 4) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(1, 0), (0, 0)]⁻¹ = [(1, 0), (0, 0)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 2 eG F (WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 5)) = WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 5) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(1, 0), (2, 0)]⁻¹ = [(1, 0), (2, 0)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 2 eG F (WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 6)) = WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 6) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(1, 0), (2, 1)]⁻¹ = [(1, 0), (2, 1)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 2 eG F (WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 7)) = WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 7) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(1, 1), (0, 0)]⁻¹ = [(1, 1), (0, 0)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 2 eG F (WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 8)) = WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 8) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(1, 1), (2, 0)]⁻¹ = [(1, 1), (2, 0)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 2 eG F (WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 9)) = WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 9) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(1, 1), (2, 1)]⁻¹ = [(1, 1), (2, 1)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 2 eG F (WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 10)) = WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 10) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(2, 0), (0, 0)]⁻¹ = [(0, 0), (1, 0)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 2 eG F (WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 11)) = WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 1) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(2, 0), (1, 0)]⁻¹ = [(2, 0), (1, 0)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 2 eG F (WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 12)) = WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 12) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(2, 0), (1, 1)]⁻¹ = [(2, 1), (1, 0)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 2 eG F (WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 13)) = WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 15) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(2, 1), (0, 0)]⁻¹ = [(0, 0), (1, 1)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 2 eG F (WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 14)) = WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 2) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(2, 1), (1, 0)]⁻¹ = [(2, 0), (1, 1)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 2 eG F (WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 15)) = WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 13) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(2, 1), (1, 1)]⁻¹ = [(2, 1), (1, 1)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 2 eG F (WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 16)) = WreathRookMonoidAlgebras.basis 2 eG F ((WreathRookMonoidAlgebras.monoid 2 eG).index 16) :=
  basisRelabel_basis _ _ (by decide) (by decide)


/-! ### The group `G = S₃` -/

/-! The number of elements is `∑_k C(n, k)^2 k! |G|^k`, which is `7, 97` for `n = 1, 2` and `|G| = 6`. -/

example : (WreathRookMonoidAlgebras.monoid 1 eS).elems.length = 7 := by decide

example : (WreathRookMonoidAlgebras.monoid 2 eS).elems.length = 97 := by decide

/-! The elements for `n = 1`, in the order of the basis. -/

example : (WreathRookMonoidAlgebras.monoid 1 eS).elems.map (fun w => w.map fun p => (p.1, ((eS.symm p.2 : Fin 6) : ℕ))) =
    [[(0, 0)], [(1, 0)], [(1, 1)], [(1, 2)], [(1, 3)], [(1, 4)], [(1, 5)]] := by
  decide

/-! Products of basis elements for `n = 2`. -/

-- [(1, 4), (0, 0)] * [(1, 0), (2, 5)] = [(1, 4), (0, 0)]
example (F : Type*) [Field F] :
    WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 41) * WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 19) =
      WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 41) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [(1, 5), (2, 1)] * [(2, 4), (0, 0)] = [(2, 3), (0, 0)]
example (F : Type*) [Field F] :
    WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 50) * WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 83) =
      WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 76) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [(0, 0), (1, 5)] * [(0, 0), (2, 2)] = [(0, 0), (1, 4)]
example (F : Type*) [Field F] :
    WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 6) * WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 9) =
      WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 5) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [(2, 1), (1, 5)] * [(0, 0), (2, 5)] = [(0, 0), (1, 0)]
example (F : Type*) [Field F] :
    WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 68) * WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 12) =
      WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 1) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [(1, 4), (2, 4)] * [(2, 2), (1, 4)] = [(2, 3), (1, 0)]
example (F : Type*) [Field F] :
    WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 46) * WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 74) =
      WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 77) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [(0, 0), (2, 0)] * [(2, 1), (1, 1)] = [(2, 1), (0, 0)]
example (F : Type*) [Field F] :
    WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 7) * WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 64) =
      WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 62) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [(1, 2), (0, 0)] * [(0, 0), (1, 3)] = [(0, 0), (1, 4)]
example (F : Type*) [Field F] :
    WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 27) * WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 4) =
      WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 5) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [(0, 0), (2, 4)] * [(2, 0), (0, 0)] = [(2, 4), (0, 0)]
example (F : Type*) [Field F] :
    WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 11) * WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 55) =
      WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 83) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [(1, 5), (2, 4)] * [(0, 0), (2, 1)] = [(0, 0), (2, 5)]
example (F : Type*) [Field F] :
    WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 53) * WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 8) =
      WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 12) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [(1, 2), (2, 2)] * [(0, 0), (2, 4)] = [(0, 0), (2, 5)]
example (F : Type*) [Field F] :
    WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 30) * WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 11) =
      WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 12) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [(2, 2), (1, 0)] * [(1, 5), (2, 5)] = [(2, 3), (1, 5)]
example (F : Type*) [Field F] :
    WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 70) * WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 54) =
      WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 82) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [(0, 0), (2, 0)] * [(2, 2), (1, 2)] = [(2, 2), (0, 0)]
example (F : Type*) [Field F] :
    WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 7) * WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 72) =
      WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 69) :=
  ListMonoid.basis_mul_basis _ F (by decide)

example (F : Type*) [Field F] : (1 : WreathRookMonoidAlgebras 2 eS F) = WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 14) :=
  ListMonoid.one_eq_basis _ F (by decide)

example (F : Type*) [Field F] :
    wreathRookMonoidMultiplication 2 eS F (WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 41)) (WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 19)) =
      WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 41) := by
  rw [wreathRookMonoidMultiplication, LinearMap.mul_apply']
  exact ListMonoid.basis_mul_basis _ F (by decide)

/-! A commutator for `n = 1`: [(1, 1)] and [(1, 3)] do not commute. -/

example (F : Type*) [Field F] :
    wreathRookMonoidCommutator 1 eS F (WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 2)) (WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 4)) =
      WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 6) - WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 5) := by
  have h₁ : WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 2) * WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 4) = WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 6) :=
    ListMonoid.basis_mul_basis _ F (by decide)
  have h₂ : WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 4) * WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 2) = WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 5) :=
    ListMonoid.basis_mul_basis _ F (by decide)
  simp [wreathRookMonoidCommutator, h₁, h₂]

/-! Squaring for `n = 1`, from the products of the 7 basis elements, in a noncommutative case. -/

example (F : Type*) [Field F] :
    wreathRookMonoidSquaring 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 2) =
      2 * X ((WreathRookMonoidAlgebras.monoid 1 eS).index 1) * X ((WreathRookMonoidAlgebras.monoid 1 eS).index 2) + X ((WreathRookMonoidAlgebras.monoid 1 eS).index 3) ^ 2 + X ((WreathRookMonoidAlgebras.monoid 1 eS).index 4) * X ((WreathRookMonoidAlgebras.monoid 1 eS).index 5) + X ((WreathRookMonoidAlgebras.monoid 1 eS).index 4) * X ((WreathRookMonoidAlgebras.monoid 1 eS).index 6) + X ((WreathRookMonoidAlgebras.monoid 1 eS).index 5) * X ((WreathRookMonoidAlgebras.monoid 1 eS).index 6) := by
  simp only [wreathRookMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    WreathRookMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (WreathRookMonoidAlgebras.monoid 1 eS).elems.length = 7 by decide), Fin.sum_univ_seven]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

example (F : Type*) [Field F] :
    wreathRookMonoidSquaring 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 3) =
      2 * X ((WreathRookMonoidAlgebras.monoid 1 eS).index 1) * X ((WreathRookMonoidAlgebras.monoid 1 eS).index 3) + X ((WreathRookMonoidAlgebras.monoid 1 eS).index 2) ^ 2 + X ((WreathRookMonoidAlgebras.monoid 1 eS).index 4) * X ((WreathRookMonoidAlgebras.monoid 1 eS).index 5) + X ((WreathRookMonoidAlgebras.monoid 1 eS).index 4) * X ((WreathRookMonoidAlgebras.monoid 1 eS).index 6) + X ((WreathRookMonoidAlgebras.monoid 1 eS).index 5) * X ((WreathRookMonoidAlgebras.monoid 1 eS).index 6) := by
  simp only [wreathRookMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    WreathRookMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (WreathRookMonoidAlgebras.monoid 1 eS).elems.length = 7 by decide), Fin.sum_univ_seven]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

/-! The anti-involution `e_σ ↦ e_{σ⁻¹}` for `n = 1`, on every basis element. -/

-- [(0, 0)]⁻¹ = [(0, 0)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 1 eS F (WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 0)) = WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 0) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(1, 0)]⁻¹ = [(1, 0)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 1 eS F (WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 1)) = WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 1) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(1, 1)]⁻¹ = [(1, 2)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 1 eS F (WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 2)) = WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 3) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(1, 2)]⁻¹ = [(1, 1)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 1 eS F (WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 3)) = WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 2) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(1, 3)]⁻¹ = [(1, 3)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 1 eS F (WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 4)) = WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 4) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(1, 4)]⁻¹ = [(1, 4)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 1 eS F (WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 5)) = WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 5) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(1, 5)]⁻¹ = [(1, 5)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 1 eS F (WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 6)) = WreathRookMonoidAlgebras.basis 1 eS F ((WreathRookMonoidAlgebras.monoid 1 eS).index 6) :=
  basisRelabel_basis _ _ (by decide) (by decide)

/-! The anti-involution `e_σ ↦ e_{σ⁻¹}` for `n = 2`, on selected basis elements. -/

-- [(1, 4), (2, 1)]⁻¹ = [(1, 4), (2, 2)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 2 eS F (WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 43)) = WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 44) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(2, 2), (1, 5)]⁻¹ = [(2, 5), (1, 1)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 2 eS F (WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 75)) = WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 92) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [(0, 0), (1, 1)]⁻¹ = [(2, 2), (0, 0)]
example (F : Type*) [Field F] :
    wreathRookMonoidAntiInvolution 2 eS F (WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 2)) = WreathRookMonoidAlgebras.basis 2 eS F ((WreathRookMonoidAlgebras.monoid 2 eS).index 69) :=
  basisRelabel_basis _ _ (by decide) (by decide)

end Catalogue.Tests.WreathRookMonoidAlgebras
