import Catalogue.BrauerAlgebras

/-! Checks of the Brauer algebra definitions against the records O000259, M000509, M000804, M000805,
and M000902. The diagrams, their order, the products, and the mirror images were computed outside
Lean from the records' text: all perfect matchings of the points `1, …, n, 1', …, n'`, ordered
lexicographically by their lists of partners, stacked with a union-find structure on the three rows
of points that counts the components lying in the middle row, and reflected by exchanging `i` and
`i'`. For `n = 2` the basis is `e_1, 1, s_1`, where `e_1` matches `1` with `2` and `1'` with `2'`,
and `s_1` is the crossing. -/

namespace Catalogue.Tests.BrauerAlgebras

open Catalogue OpenTanuki MvPolynomial Module BrauerAlgebras Nat

example : (diagrams 1).length = 1 := by decide

example : (diagrams 2).length = 3 := by decide

example : (diagrams 3).length = 15 := by decide

set_option maxRecDepth 100000 in
example : (diagrams 4).length = 105 := by decide

/-! The diagrams for `n = 2`, in the order of the basis. -/

example : diagrams 2 =
    [[1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]] := by
  decide

/-! The diagrams for `n = 3`, in the order of the basis. -/

example : diagrams 3 =
    [[1, 0, 3, 2, 5, 4], [1, 0, 4, 5, 2, 3], [1, 0, 5, 4, 3, 2], [2, 3, 0, 1, 5, 4], [2, 4, 0, 5, 1, 3], [2, 5, 0, 4, 3, 1], [3, 2, 1, 0, 5, 4], [3, 4, 5, 0, 1, 2], [3, 5, 4, 0, 2, 1], [4, 2, 1, 5, 0, 3], [4, 3, 5, 1, 0, 2], [4, 5, 3, 2, 0, 1], [5, 2, 1, 4, 3, 0], [5, 3, 4, 1, 2, 0], [5, 4, 3, 2, 1, 0]] := by
  decide

/-! Products of basis diagrams for `n = 3`. -/

example (F : Type*) [Field F] (δ : F) :
    BrauerAlgebras.basis 3 F δ (index 3 9) * BrauerAlgebras.basis 3 F δ (index 3 4) =
      δ ^ 1 • BrauerAlgebras.basis 3 F δ (index 3 9) :=
  basis_mul_basis δ (n := 3) (a := 9) (b := 4) (c := 9) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    BrauerAlgebras.basis 3 F δ (index 3 11) * BrauerAlgebras.basis 3 F δ (index 3 5) =
      δ ^ 0 • BrauerAlgebras.basis 3 F δ (index 3 12) :=
  basis_mul_basis δ (n := 3) (a := 11) (b := 5) (c := 12) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    BrauerAlgebras.basis 3 F δ (index 3 12) * BrauerAlgebras.basis 3 F δ (index 3 11) =
      δ ^ 0 • BrauerAlgebras.basis 3 F δ (index 3 6) :=
  basis_mul_basis δ (n := 3) (a := 12) (b := 11) (c := 6) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    BrauerAlgebras.basis 3 F δ (index 3 13) * BrauerAlgebras.basis 3 F δ (index 3 11) =
      δ ^ 0 • BrauerAlgebras.basis 3 F δ (index 3 7) :=
  basis_mul_basis δ (n := 3) (a := 13) (b := 11) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    BrauerAlgebras.basis 3 F δ (index 3 10) * BrauerAlgebras.basis 3 F δ (index 3 14) =
      δ ^ 0 • BrauerAlgebras.basis 3 F δ (index 3 11) :=
  basis_mul_basis δ (n := 3) (a := 10) (b := 14) (c := 11) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    BrauerAlgebras.basis 3 F δ (index 3 8) * BrauerAlgebras.basis 3 F δ (index 3 0) =
      δ ^ 0 • BrauerAlgebras.basis 3 F δ (index 3 3) :=
  basis_mul_basis δ (n := 3) (a := 8) (b := 0) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    BrauerAlgebras.basis 3 F δ (index 3 13) * BrauerAlgebras.basis 3 F δ (index 3 7) =
      δ ^ 0 • BrauerAlgebras.basis 3 F δ (index 3 13) :=
  basis_mul_basis δ (n := 3) (a := 13) (b := 7) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    BrauerAlgebras.basis 3 F δ (index 3 12) * BrauerAlgebras.basis 3 F δ (index 3 3) =
      δ ^ 0 • BrauerAlgebras.basis 3 F δ (index 3 6) :=
  basis_mul_basis δ (n := 3) (a := 12) (b := 3) (c := 6) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    BrauerAlgebras.basis 3 F δ (index 3 10) * BrauerAlgebras.basis 3 F δ (index 3 0) =
      δ ^ 0 • BrauerAlgebras.basis 3 F δ (index 3 0) :=
  basis_mul_basis δ (n := 3) (a := 10) (b := 0) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    BrauerAlgebras.basis 3 F δ (index 3 14) * BrauerAlgebras.basis 3 F δ (index 3 2) =
      δ ^ 0 • BrauerAlgebras.basis 3 F δ (index 3 12) :=
  basis_mul_basis δ (n := 3) (a := 14) (b := 2) (c := 12) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    BrauerAlgebras.basis 3 F δ (index 3 1) * BrauerAlgebras.basis 3 F δ (index 3 5) =
      δ ^ 1 • BrauerAlgebras.basis 3 F δ (index 3 2) :=
  basis_mul_basis δ (n := 3) (a := 1) (b := 5) (c := 2) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    BrauerAlgebras.basis 3 F δ (index 3 7) * BrauerAlgebras.basis 3 F δ (index 3 13) =
      δ ^ 0 • BrauerAlgebras.basis 3 F δ (index 3 13) :=
  basis_mul_basis δ (n := 3) (a := 7) (b := 13) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    BrauerAlgebras.basis 3 F δ (index 3 3) * BrauerAlgebras.basis 3 F δ (index 3 6) =
      δ ^ 1 • BrauerAlgebras.basis 3 F δ (index 3 3) :=
  basis_mul_basis δ (n := 3) (a := 3) (b := 6) (c := 3) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    BrauerAlgebras.basis 3 F δ (index 3 8) * BrauerAlgebras.basis 3 F δ (index 3 1) =
      δ ^ 0 • BrauerAlgebras.basis 3 F δ (index 3 4) :=
  basis_mul_basis δ (n := 3) (a := 8) (b := 1) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    BrauerAlgebras.basis 3 F δ (index 3 0) * BrauerAlgebras.basis 3 F δ (index 3 9) =
      δ ^ 1 • BrauerAlgebras.basis 3 F δ (index 3 1) :=
  basis_mul_basis δ (n := 3) (a := 0) (b := 9) (c := 1) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    BrauerAlgebras.basis 3 F δ (index 3 0) * BrauerAlgebras.basis 3 F δ (index 3 12) =
      δ ^ 1 • BrauerAlgebras.basis 3 F δ (index 3 2) :=
  basis_mul_basis δ (n := 3) (a := 0) (b := 12) (c := 2) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    BrauerAlgebras.basis 3 F δ (index 3 1) * BrauerAlgebras.basis 3 F δ (index 3 3) =
      δ ^ 1 • BrauerAlgebras.basis 3 F δ (index 3 0) :=
  basis_mul_basis δ (n := 3) (a := 1) (b := 3) (c := 0) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-! A product with `δ^2` for `n = 4`. -/

set_option maxRecDepth 100000 in
example (F : Type*) [Field F] (δ : F) :
    BrauerAlgebras.basis 4 F δ (index 4 0) * BrauerAlgebras.basis 4 F δ (index 4 0) =
      δ ^ 2 • BrauerAlgebras.basis 4 F δ (index 4 0) :=
  basis_mul_basis δ (n := 4) (a := 0) (b := 0) (c := 0) (κ := 2) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-! A product with `δ^1` for `n = 4`. -/

set_option maxRecDepth 100000 in
example (F : Type*) [Field F] (δ : F) :
    BrauerAlgebras.basis 4 F δ (index 4 16) * BrauerAlgebras.basis 4 F δ (index 4 32) =
      δ ^ 1 • BrauerAlgebras.basis 4 F δ (index 4 17) :=
  basis_mul_basis δ (n := 4) (a := 16) (b := 32) (c := 17) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-! A commutator for `n = 3`. -/

example (F : Type*) [Field F] (δ : F) :
    brauerCommutator 3 F δ (BrauerAlgebras.basis 3 F δ (index 3 0)) (BrauerAlgebras.basis 3 F δ (index 3 2)) =
      δ ^ 0 • BrauerAlgebras.basis 3 F δ (index 3 2) - δ ^ 1 • BrauerAlgebras.basis 3 F δ (index 3 0) := by
  have h₁ := basis_mul_basis δ (n := 3) (a := 0) (b := 2) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₂ := basis_mul_basis δ (n := 3) (a := 2) (b := 0) (c := 0) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [brauerCommutator, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.flip_apply,
    LinearMap.mul_apply', LinearMap.mul_apply', h₁, h₂]

/-! Squaring for `n = 2`, from the products of the 3 basis diagrams. -/

example (F : Type*) [Field F] (δ : F) :
    brauerSquaring 2 F δ (index 2 0) =
      C δ * X (index 2 0) * X (index 2 0) +
        X (index 2 0) * X (index 2 1) +
        X (index 2 0) * X (index 2 2) +
        X (index 2 1) * X (index 2 0) +
        X (index 2 2) * X (index 2 0) := by
  have hsum : ∀ f : Fin ((2 * 2 - 1)‼) → MvPolynomial (Fin ((2 * 2 - 1)‼)) F,
      ∑ i, f i = f (index 2 0) + f (index 2 1) + f (index 2 2) := fun f => by
    rw [sum_fin_of_eq (show (2 * 2 - 1)‼ = 3 by rfl)]
    simp only [Fin.sum_univ_three]
    rfl
  have h0_0 := basis_mul_basis δ (n := 2) (a := 0) (b := 0) (c := 0) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_1 := basis_mul_basis δ (n := 2) (a := 0) (b := 1) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_2 := basis_mul_basis δ (n := 2) (a := 0) (b := 2) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_0 := basis_mul_basis δ (n := 2) (a := 1) (b := 0) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_1 := basis_mul_basis δ (n := 2) (a := 1) (b := 1) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_2 := basis_mul_basis δ (n := 2) (a := 1) (b := 2) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_0 := basis_mul_basis δ (n := 2) (a := 2) (b := 0) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_1 := basis_mul_basis δ (n := 2) (a := 2) (b := 1) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_2 := basis_mul_basis δ (n := 2) (a := 2) (b := 2) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [brauerSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply', hsum,
    h0_0, h0_1, h0_2, h1_0, h1_1, h1_2, h2_0, h2_1, h2_2, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp (config := { decide := true }) [-Nat.doubleFactorial]

example (F : Type*) [Field F] (δ : F) :
    brauerSquaring 2 F δ (index 2 1) =
      X (index 2 1) * X (index 2 1) +
        X (index 2 2) * X (index 2 2) := by
  have hsum : ∀ f : Fin ((2 * 2 - 1)‼) → MvPolynomial (Fin ((2 * 2 - 1)‼)) F,
      ∑ i, f i = f (index 2 0) + f (index 2 1) + f (index 2 2) := fun f => by
    rw [sum_fin_of_eq (show (2 * 2 - 1)‼ = 3 by rfl)]
    simp only [Fin.sum_univ_three]
    rfl
  have h0_0 := basis_mul_basis δ (n := 2) (a := 0) (b := 0) (c := 0) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_1 := basis_mul_basis δ (n := 2) (a := 0) (b := 1) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_2 := basis_mul_basis δ (n := 2) (a := 0) (b := 2) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_0 := basis_mul_basis δ (n := 2) (a := 1) (b := 0) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_1 := basis_mul_basis δ (n := 2) (a := 1) (b := 1) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_2 := basis_mul_basis δ (n := 2) (a := 1) (b := 2) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_0 := basis_mul_basis δ (n := 2) (a := 2) (b := 0) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_1 := basis_mul_basis δ (n := 2) (a := 2) (b := 1) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_2 := basis_mul_basis δ (n := 2) (a := 2) (b := 2) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [brauerSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply', hsum,
    h0_0, h0_1, h0_2, h1_0, h1_1, h1_2, h2_0, h2_1, h2_2, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp (config := { decide := true }) [-Nat.doubleFactorial]

example (F : Type*) [Field F] (δ : F) :
    brauerSquaring 2 F δ (index 2 2) =
      X (index 2 1) * X (index 2 2) +
        X (index 2 2) * X (index 2 1) := by
  have hsum : ∀ f : Fin ((2 * 2 - 1)‼) → MvPolynomial (Fin ((2 * 2 - 1)‼)) F,
      ∑ i, f i = f (index 2 0) + f (index 2 1) + f (index 2 2) := fun f => by
    rw [sum_fin_of_eq (show (2 * 2 - 1)‼ = 3 by rfl)]
    simp only [Fin.sum_univ_three]
    rfl
  have h0_0 := basis_mul_basis δ (n := 2) (a := 0) (b := 0) (c := 0) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_1 := basis_mul_basis δ (n := 2) (a := 0) (b := 1) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_2 := basis_mul_basis δ (n := 2) (a := 0) (b := 2) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_0 := basis_mul_basis δ (n := 2) (a := 1) (b := 0) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_1 := basis_mul_basis δ (n := 2) (a := 1) (b := 1) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_2 := basis_mul_basis δ (n := 2) (a := 1) (b := 2) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_0 := basis_mul_basis δ (n := 2) (a := 2) (b := 0) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_1 := basis_mul_basis δ (n := 2) (a := 2) (b := 1) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_2 := basis_mul_basis δ (n := 2) (a := 2) (b := 2) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [brauerSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply', hsum,
    h0_0, h0_1, h0_2, h1_0, h1_1, h1_2, h2_0, h2_1, h2_2, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp (config := { decide := true }) [-Nat.doubleFactorial]

/-! The anti-involution on every basis diagram for `n = 3`. -/

example (F : Type*) [Field F] (δ : F) :
    brauerAntiInvolution 3 F δ (BrauerAlgebras.basis 3 F δ (index 3 0)) =
      BrauerAlgebras.basis 3 F δ (index 3 12) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    brauerAntiInvolution 3 F δ (BrauerAlgebras.basis 3 F δ (index 3 1)) =
      BrauerAlgebras.basis 3 F δ (index 3 5) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    brauerAntiInvolution 3 F δ (BrauerAlgebras.basis 3 F δ (index 3 2)) =
      BrauerAlgebras.basis 3 F δ (index 3 2) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    brauerAntiInvolution 3 F δ (BrauerAlgebras.basis 3 F δ (index 3 3)) =
      BrauerAlgebras.basis 3 F δ (index 3 9) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    brauerAntiInvolution 3 F δ (BrauerAlgebras.basis 3 F δ (index 3 4)) =
      BrauerAlgebras.basis 3 F δ (index 3 4) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    brauerAntiInvolution 3 F δ (BrauerAlgebras.basis 3 F δ (index 3 5)) =
      BrauerAlgebras.basis 3 F δ (index 3 1) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    brauerAntiInvolution 3 F δ (BrauerAlgebras.basis 3 F δ (index 3 6)) =
      BrauerAlgebras.basis 3 F δ (index 3 6) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    brauerAntiInvolution 3 F δ (BrauerAlgebras.basis 3 F δ (index 3 7)) =
      BrauerAlgebras.basis 3 F δ (index 3 7) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    brauerAntiInvolution 3 F δ (BrauerAlgebras.basis 3 F δ (index 3 8)) =
      BrauerAlgebras.basis 3 F δ (index 3 8) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    brauerAntiInvolution 3 F δ (BrauerAlgebras.basis 3 F δ (index 3 9)) =
      BrauerAlgebras.basis 3 F δ (index 3 3) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    brauerAntiInvolution 3 F δ (BrauerAlgebras.basis 3 F δ (index 3 10)) =
      BrauerAlgebras.basis 3 F δ (index 3 10) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    brauerAntiInvolution 3 F δ (BrauerAlgebras.basis 3 F δ (index 3 11)) =
      BrauerAlgebras.basis 3 F δ (index 3 13) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    brauerAntiInvolution 3 F δ (BrauerAlgebras.basis 3 F δ (index 3 12)) =
      BrauerAlgebras.basis 3 F δ (index 3 0) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    brauerAntiInvolution 3 F δ (BrauerAlgebras.basis 3 F δ (index 3 13)) =
      BrauerAlgebras.basis 3 F δ (index 3 11) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    brauerAntiInvolution 3 F δ (BrauerAlgebras.basis 3 F δ (index 3 14)) =
      BrauerAlgebras.basis 3 F δ (index 3 14) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

end Catalogue.Tests.BrauerAlgebras
