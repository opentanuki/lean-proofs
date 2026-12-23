import Catalogue.PartitionAlgebras

/-! Checks of the partition algebra definitions against the records O000260, M000510, M000806,
M000807, and M000903. The diagrams, their order, the products, and the mirror images were computed
outside Lean from the records' text: all set partitions of the points `1, …, n, 1', …, n'`, ordered
lexicographically by their restricted growth strings, stacked with a union-find structure on the
three rows of points that counts the components lying in the middle row, and reflected by exchanging
`i` and `i'`. The counts are the Bell numbers `B(2) = 2`, `B(4) = 15`, `B(6) = 203`. -/

namespace Catalogue.Tests.PartitionAlgebras

open Catalogue OpenTanuki MvPolynomial Module PartitionAlgebras

example : (diagrams 1).length = 2 := by decide

example : (diagrams 2).length = 15 := by decide

set_option maxRecDepth 100000 in
example : (diagrams 3).length = 203 := by decide

/-! The diagrams for `n = 1`, in the order of the basis. -/

example : diagrams 1 =
    [[0, 0], [0, 1]] := by
  decide

/-! The diagrams for `n = 2`, in the order of the basis. -/

example : diagrams 2 =
    [[0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 0, 1, 1], [0, 0, 1, 2], [0, 1, 0, 0], [0, 1, 0, 1], [0, 1, 0, 2], [0, 1, 1, 0], [0, 1, 1, 1], [0, 1, 1, 2], [0, 1, 2, 0], [0, 1, 2, 1], [0, 1, 2, 2], [0, 1, 2, 3]] := by
  decide

/-! Products of basis diagrams for `n = 2`. -/

example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 2 F δ (index 2 7) * PartitionAlgebras.basis 2 F δ (index 2 13) =
      δ ^ 1 • PartitionAlgebras.basis 2 F δ (index 2 13) :=
  basis_mul_basis δ (n := 2) (a := 7) (b := 13) (c := 13) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 2 F δ (index 2 8) * PartitionAlgebras.basis 2 F δ (index 2 13) =
      δ ^ 0 • PartitionAlgebras.basis 2 F δ (index 2 13) :=
  basis_mul_basis δ (n := 2) (a := 8) (b := 13) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 2 F δ (index 2 14) * PartitionAlgebras.basis 2 F δ (index 2 12) =
      δ ^ 1 • PartitionAlgebras.basis 2 F δ (index 2 14) :=
  basis_mul_basis δ (n := 2) (a := 14) (b := 12) (c := 14) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 2 F δ (index 2 7) * PartitionAlgebras.basis 2 F δ (index 2 7) =
      δ ^ 1 • PartitionAlgebras.basis 2 F δ (index 2 7) :=
  basis_mul_basis δ (n := 2) (a := 7) (b := 7) (c := 7) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 2 F δ (index 2 8) * PartitionAlgebras.basis 2 F δ (index 2 13) =
      δ ^ 0 • PartitionAlgebras.basis 2 F δ (index 2 13) :=
  basis_mul_basis δ (n := 2) (a := 8) (b := 13) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 2 F δ (index 2 9) * PartitionAlgebras.basis 2 F δ (index 2 3) =
      δ ^ 0 • PartitionAlgebras.basis 2 F δ (index 2 13) :=
  basis_mul_basis δ (n := 2) (a := 9) (b := 3) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 2 F δ (index 2 2) * PartitionAlgebras.basis 2 F δ (index 2 12) =
      δ ^ 1 • PartitionAlgebras.basis 2 F δ (index 2 2) :=
  basis_mul_basis δ (n := 2) (a := 2) (b := 12) (c := 2) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 2 F δ (index 2 8) * PartitionAlgebras.basis 2 F δ (index 2 7) =
      δ ^ 0 • PartitionAlgebras.basis 2 F δ (index 2 10) :=
  basis_mul_basis δ (n := 2) (a := 8) (b := 7) (c := 10) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 2 F δ (index 2 10) * PartitionAlgebras.basis 2 F δ (index 2 9) =
      δ ^ 0 • PartitionAlgebras.basis 2 F δ (index 2 13) :=
  basis_mul_basis δ (n := 2) (a := 10) (b := 9) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 2 F δ (index 2 12) * PartitionAlgebras.basis 2 F δ (index 2 2) =
      δ ^ 0 • PartitionAlgebras.basis 2 F δ (index 2 12) :=
  basis_mul_basis δ (n := 2) (a := 12) (b := 2) (c := 12) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 2 F δ (index 2 1) * PartitionAlgebras.basis 2 F δ (index 2 7) =
      δ ^ 1 • PartitionAlgebras.basis 2 F δ (index 2 1) :=
  basis_mul_basis δ (n := 2) (a := 1) (b := 7) (c := 1) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 2 F δ (index 2 4) * PartitionAlgebras.basis 2 F δ (index 2 2) =
      δ ^ 0 • PartitionAlgebras.basis 2 F δ (index 2 4) :=
  basis_mul_basis δ (n := 2) (a := 4) (b := 2) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 2 F δ (index 2 1) * PartitionAlgebras.basis 2 F δ (index 2 8) =
      δ ^ 0 • PartitionAlgebras.basis 2 F δ (index 2 2) :=
  basis_mul_basis δ (n := 2) (a := 1) (b := 8) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 2 F δ (index 2 12) * PartitionAlgebras.basis 2 F δ (index 2 14) =
      δ ^ 1 • PartitionAlgebras.basis 2 F δ (index 2 14) :=
  basis_mul_basis δ (n := 2) (a := 12) (b := 14) (c := 14) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 2 F δ (index 2 1) * PartitionAlgebras.basis 2 F δ (index 2 11) =
      δ ^ 1 • PartitionAlgebras.basis 2 F δ (index 2 2) :=
  basis_mul_basis δ (n := 2) (a := 1) (b := 11) (c := 2) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 2 F δ (index 2 2) * PartitionAlgebras.basis 2 F δ (index 2 13) =
      δ ^ 1 • PartitionAlgebras.basis 2 F δ (index 2 3) :=
  basis_mul_basis δ (n := 2) (a := 2) (b := 13) (c := 3) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 2 F δ (index 2 2) * PartitionAlgebras.basis 2 F δ (index 2 14) =
      δ ^ 1 • PartitionAlgebras.basis 2 F δ (index 2 4) :=
  basis_mul_basis δ (n := 2) (a := 2) (b := 14) (c := 4) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-! Products of basis diagrams for `n = 3`. -/

set_option maxRecDepth 100000 in
example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 3 F δ (index 3 60) * PartitionAlgebras.basis 3 F δ (index 3 77) =
      δ ^ 0 • PartitionAlgebras.basis 3 F δ (index 3 72) :=
  basis_mul_basis δ (n := 3) (a := 60) (b := 77) (c := 72) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 3 F δ (index 3 26) * PartitionAlgebras.basis 3 F δ (index 3 184) =
      δ ^ 0 • PartitionAlgebras.basis 3 F δ (index 3 36) :=
  basis_mul_basis δ (n := 3) (a := 26) (b := 184) (c := 36) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 3 F δ (index 3 1) * PartitionAlgebras.basis 3 F δ (index 3 17) =
      δ ^ 1 • PartitionAlgebras.basis 3 F δ (index 3 1) :=
  basis_mul_basis δ (n := 3) (a := 1) (b := 17) (c := 1) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 3 F δ (index 3 1) * PartitionAlgebras.basis 3 F δ (index 3 21) =
      δ ^ 1 • PartitionAlgebras.basis 3 F δ (index 3 2) :=
  basis_mul_basis δ (n := 3) (a := 1) (b := 21) (c := 2) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 3 F δ (index 3 1) * PartitionAlgebras.basis 3 F δ (index 3 38) =
      δ ^ 1 • PartitionAlgebras.basis 3 F δ (index 3 7) :=
  basis_mul_basis δ (n := 3) (a := 1) (b := 38) (c := 7) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-! A product with `δ^2` for `n = 2`. -/

example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 2 F δ (index 2 14) * PartitionAlgebras.basis 2 F δ (index 2 14) =
      δ ^ 2 • PartitionAlgebras.basis 2 F δ (index 2 14) :=
  basis_mul_basis δ (n := 2) (a := 14) (b := 14) (c := 14) (κ := 2) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-! A product with `δ^1` for `n = 2`. -/

example (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras.basis 2 F δ (index 2 13) * PartitionAlgebras.basis 2 F δ (index 2 14) =
      δ ^ 1 • PartitionAlgebras.basis 2 F δ (index 2 14) :=
  basis_mul_basis δ (n := 2) (a := 13) (b := 14) (c := 14) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-! A commutator for `n = 2`. -/

example (F : Type*) [Field F] (δ : F) :
    partitionAlgebraCommutator 2 F δ (PartitionAlgebras.basis 2 F δ (index 2 1)) (PartitionAlgebras.basis 2 F δ (index 2 5)) =
      δ ^ 1 • PartitionAlgebras.basis 2 F δ (index 2 0) - δ ^ 0 • PartitionAlgebras.basis 2 F δ (index 2 7) := by
  have h₁ := basis_mul_basis δ (n := 2) (a := 1) (b := 5) (c := 0) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₂ := basis_mul_basis δ (n := 2) (a := 5) (b := 1) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [partitionAlgebraCommutator, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.flip_apply,
    LinearMap.mul_apply', LinearMap.mul_apply', h₁, h₂]

/-! Squaring for `n = 1`, from the products of the 2 basis diagrams. -/

example (F : Type*) [Field F] (δ : F) :
    partitionAlgebraSquaring 1 F δ (index 1 0) =
      X (index 1 0) * X (index 1 0) := by
  have hsum : ∀ f : Fin ((diagrams 1).length) → MvPolynomial (Fin ((diagrams 1).length)) F,
      ∑ i, f i = f (index 1 0) + f (index 1 1) := fun f => by
    rw [sum_fin_of_eq (show (diagrams 1).length = 2 by decide)]
    simp only [Fin.sum_univ_two]
    rfl
  have h0_0 := basis_mul_basis δ (n := 1) (a := 0) (b := 0) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_1 := basis_mul_basis δ (n := 1) (a := 0) (b := 1) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_0 := basis_mul_basis δ (n := 1) (a := 1) (b := 0) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_1 := basis_mul_basis δ (n := 1) (a := 1) (b := 1) (c := 1) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [partitionAlgebraSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply', hsum,
    h0_0, h0_1, h1_0, h1_1, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp (config := { decide := true })

example (F : Type*) [Field F] (δ : F) :
    partitionAlgebraSquaring 1 F δ (index 1 1) =
      X (index 1 0) * X (index 1 1) +
        X (index 1 1) * X (index 1 0) +
        C δ * X (index 1 1) * X (index 1 1) := by
  have hsum : ∀ f : Fin ((diagrams 1).length) → MvPolynomial (Fin ((diagrams 1).length)) F,
      ∑ i, f i = f (index 1 0) + f (index 1 1) := fun f => by
    rw [sum_fin_of_eq (show (diagrams 1).length = 2 by decide)]
    simp only [Fin.sum_univ_two]
    rfl
  have h0_0 := basis_mul_basis δ (n := 1) (a := 0) (b := 0) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_1 := basis_mul_basis δ (n := 1) (a := 0) (b := 1) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_0 := basis_mul_basis δ (n := 1) (a := 1) (b := 0) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_1 := basis_mul_basis δ (n := 1) (a := 1) (b := 1) (c := 1) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [partitionAlgebraSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply', hsum,
    h0_0, h0_1, h1_0, h1_1, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp (config := { decide := true })
  ring

/-! Squaring for `n = 2`, from the products of the 15 basis diagrams. -/

set_option maxHeartbeats 4000000 in
example (F : Type*) [Field F] (δ : F) :
    partitionAlgebraSquaring 2 F δ (index 2 14) =
      X (index 2 5) * X (index 2 4) +
        X (index 2 5) * X (index 2 14) +
        X (index 2 6) * X (index 2 14) +
        X (index 2 7) * X (index 2 4) +
        X (index 2 7) * X (index 2 10) +
        X (index 2 7) * X (index 2 12) +
        C δ * X (index 2 7) * X (index 2 14) +
        X (index 2 8) * X (index 2 14) +
        X (index 2 9) * X (index 2 4) +
        X (index 2 9) * X (index 2 14) +
        X (index 2 10) * X (index 2 4) +
        X (index 2 10) * X (index 2 10) +
        X (index 2 10) * X (index 2 12) +
        C δ * X (index 2 10) * X (index 2 14) +
        X (index 2 11) * X (index 2 4) +
        X (index 2 11) * X (index 2 7) +
        X (index 2 11) * X (index 2 11) +
        C δ * X (index 2 11) * X (index 2 14) +
        X (index 2 12) * X (index 2 4) +
        X (index 2 12) * X (index 2 7) +
        X (index 2 12) * X (index 2 11) +
        C δ * X (index 2 12) * X (index 2 14) +
        X (index 2 13) * X (index 2 1) +
        X (index 2 13) * X (index 2 2) +
        C δ * X (index 2 13) * X (index 2 4) +
        X (index 2 13) * X (index 2 7) +
        X (index 2 13) * X (index 2 10) +
        X (index 2 13) * X (index 2 11) +
        X (index 2 13) * X (index 2 12) +
        C δ * X (index 2 13) * X (index 2 14) +
        X (index 2 14) * X (index 2 1) +
        X (index 2 14) * X (index 2 2) +
        C δ * X (index 2 14) * X (index 2 4) +
        X (index 2 14) * X (index 2 6) +
        C δ * X (index 2 14) * X (index 2 7) +
        X (index 2 14) * X (index 2 8) +
        C δ * X (index 2 14) * X (index 2 10) +
        C δ * X (index 2 14) * X (index 2 11) +
        C δ * X (index 2 14) * X (index 2 12) +
        C δ ^ 2 * X (index 2 14) * X (index 2 14) := by
  have hsum : ∀ f : Fin ((diagrams 2).length) → MvPolynomial (Fin ((diagrams 2).length)) F,
      ∑ i, f i = f (index 2 0) + f (index 2 1) + f (index 2 2) + f (index 2 3) + f (index 2 4) + f (index 2 5) + f (index 2 6) + f (index 2 7) + f (index 2 8) + f (index 2 9) + f (index 2 10) + f (index 2 11) + f (index 2 12) + f (index 2 13) + f (index 2 14) := fun f => by
    rw [sum_fin_of_eq (show (diagrams 2).length = 15 by decide)]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
    rfl
  have h0_0 := basis_mul_basis δ (n := 2) (a := 0) (b := 0) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_1 := basis_mul_basis δ (n := 2) (a := 0) (b := 1) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_2 := basis_mul_basis δ (n := 2) (a := 0) (b := 2) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_3 := basis_mul_basis δ (n := 2) (a := 0) (b := 3) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_4 := basis_mul_basis δ (n := 2) (a := 0) (b := 4) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_5 := basis_mul_basis δ (n := 2) (a := 0) (b := 5) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_6 := basis_mul_basis δ (n := 2) (a := 0) (b := 6) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_7 := basis_mul_basis δ (n := 2) (a := 0) (b := 7) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_8 := basis_mul_basis δ (n := 2) (a := 0) (b := 8) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_9 := basis_mul_basis δ (n := 2) (a := 0) (b := 9) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_10 := basis_mul_basis δ (n := 2) (a := 0) (b := 10) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_11 := basis_mul_basis δ (n := 2) (a := 0) (b := 11) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_12 := basis_mul_basis δ (n := 2) (a := 0) (b := 12) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_13 := basis_mul_basis δ (n := 2) (a := 0) (b := 13) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_14 := basis_mul_basis δ (n := 2) (a := 0) (b := 14) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_0 := basis_mul_basis δ (n := 2) (a := 1) (b := 0) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_1 := basis_mul_basis δ (n := 2) (a := 1) (b := 1) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_2 := basis_mul_basis δ (n := 2) (a := 1) (b := 2) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_3 := basis_mul_basis δ (n := 2) (a := 1) (b := 3) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_4 := basis_mul_basis δ (n := 2) (a := 1) (b := 4) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_5 := basis_mul_basis δ (n := 2) (a := 1) (b := 5) (c := 0) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_6 := basis_mul_basis δ (n := 2) (a := 1) (b := 6) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_7 := basis_mul_basis δ (n := 2) (a := 1) (b := 7) (c := 1) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_8 := basis_mul_basis δ (n := 2) (a := 1) (b := 8) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_9 := basis_mul_basis δ (n := 2) (a := 1) (b := 9) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_10 := basis_mul_basis δ (n := 2) (a := 1) (b := 10) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_11 := basis_mul_basis δ (n := 2) (a := 1) (b := 11) (c := 2) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_12 := basis_mul_basis δ (n := 2) (a := 1) (b := 12) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_13 := basis_mul_basis δ (n := 2) (a := 1) (b := 13) (c := 3) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_14 := basis_mul_basis δ (n := 2) (a := 1) (b := 14) (c := 4) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_0 := basis_mul_basis δ (n := 2) (a := 2) (b := 0) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_1 := basis_mul_basis δ (n := 2) (a := 2) (b := 1) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_2 := basis_mul_basis δ (n := 2) (a := 2) (b := 2) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_3 := basis_mul_basis δ (n := 2) (a := 2) (b := 3) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_4 := basis_mul_basis δ (n := 2) (a := 2) (b := 4) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_5 := basis_mul_basis δ (n := 2) (a := 2) (b := 5) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_6 := basis_mul_basis δ (n := 2) (a := 2) (b := 6) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_7 := basis_mul_basis δ (n := 2) (a := 2) (b := 7) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_8 := basis_mul_basis δ (n := 2) (a := 2) (b := 8) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_9 := basis_mul_basis δ (n := 2) (a := 2) (b := 9) (c := 0) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_10 := basis_mul_basis δ (n := 2) (a := 2) (b := 10) (c := 1) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_11 := basis_mul_basis δ (n := 2) (a := 2) (b := 11) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_12 := basis_mul_basis δ (n := 2) (a := 2) (b := 12) (c := 2) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_13 := basis_mul_basis δ (n := 2) (a := 2) (b := 13) (c := 3) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_14 := basis_mul_basis δ (n := 2) (a := 2) (b := 14) (c := 4) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_0 := basis_mul_basis δ (n := 2) (a := 3) (b := 0) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_1 := basis_mul_basis δ (n := 2) (a := 3) (b := 1) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_2 := basis_mul_basis δ (n := 2) (a := 3) (b := 2) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_3 := basis_mul_basis δ (n := 2) (a := 3) (b := 3) (c := 3) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_4 := basis_mul_basis δ (n := 2) (a := 3) (b := 4) (c := 4) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_5 := basis_mul_basis δ (n := 2) (a := 3) (b := 5) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_6 := basis_mul_basis δ (n := 2) (a := 3) (b := 6) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_7 := basis_mul_basis δ (n := 2) (a := 3) (b := 7) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_8 := basis_mul_basis δ (n := 2) (a := 3) (b := 8) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_9 := basis_mul_basis δ (n := 2) (a := 3) (b := 9) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_10 := basis_mul_basis δ (n := 2) (a := 3) (b := 10) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_11 := basis_mul_basis δ (n := 2) (a := 3) (b := 11) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_12 := basis_mul_basis δ (n := 2) (a := 3) (b := 12) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_13 := basis_mul_basis δ (n := 2) (a := 3) (b := 13) (c := 3) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_14 := basis_mul_basis δ (n := 2) (a := 3) (b := 14) (c := 4) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_0 := basis_mul_basis δ (n := 2) (a := 4) (b := 0) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_1 := basis_mul_basis δ (n := 2) (a := 4) (b := 1) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_2 := basis_mul_basis δ (n := 2) (a := 4) (b := 2) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_3 := basis_mul_basis δ (n := 2) (a := 4) (b := 3) (c := 3) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_4 := basis_mul_basis δ (n := 2) (a := 4) (b := 4) (c := 4) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_5 := basis_mul_basis δ (n := 2) (a := 4) (b := 5) (c := 3) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_6 := basis_mul_basis δ (n := 2) (a := 4) (b := 6) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_7 := basis_mul_basis δ (n := 2) (a := 4) (b := 7) (c := 4) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_8 := basis_mul_basis δ (n := 2) (a := 4) (b := 8) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_9 := basis_mul_basis δ (n := 2) (a := 4) (b := 9) (c := 3) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_10 := basis_mul_basis δ (n := 2) (a := 4) (b := 10) (c := 4) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_11 := basis_mul_basis δ (n := 2) (a := 4) (b := 11) (c := 4) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_12 := basis_mul_basis δ (n := 2) (a := 4) (b := 12) (c := 4) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_13 := basis_mul_basis δ (n := 2) (a := 4) (b := 13) (c := 3) (κ := 2) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_14 := basis_mul_basis δ (n := 2) (a := 4) (b := 14) (c := 4) (κ := 2) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_0 := basis_mul_basis δ (n := 2) (a := 5) (b := 0) (c := 5) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_1 := basis_mul_basis δ (n := 2) (a := 5) (b := 1) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_2 := basis_mul_basis δ (n := 2) (a := 5) (b := 2) (c := 11) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_3 := basis_mul_basis δ (n := 2) (a := 5) (b := 3) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_4 := basis_mul_basis δ (n := 2) (a := 5) (b := 4) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_5 := basis_mul_basis δ (n := 2) (a := 5) (b := 5) (c := 5) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_6 := basis_mul_basis δ (n := 2) (a := 5) (b := 6) (c := 5) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_7 := basis_mul_basis δ (n := 2) (a := 5) (b := 7) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_8 := basis_mul_basis δ (n := 2) (a := 5) (b := 8) (c := 5) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_9 := basis_mul_basis δ (n := 2) (a := 5) (b := 9) (c := 5) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_10 := basis_mul_basis δ (n := 2) (a := 5) (b := 10) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_11 := basis_mul_basis δ (n := 2) (a := 5) (b := 11) (c := 11) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_12 := basis_mul_basis δ (n := 2) (a := 5) (b := 12) (c := 11) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_13 := basis_mul_basis δ (n := 2) (a := 5) (b := 13) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_14 := basis_mul_basis δ (n := 2) (a := 5) (b := 14) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_0 := basis_mul_basis δ (n := 2) (a := 6) (b := 0) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_1 := basis_mul_basis δ (n := 2) (a := 6) (b := 1) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_2 := basis_mul_basis δ (n := 2) (a := 6) (b := 2) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_3 := basis_mul_basis δ (n := 2) (a := 6) (b := 3) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_4 := basis_mul_basis δ (n := 2) (a := 6) (b := 4) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_5 := basis_mul_basis δ (n := 2) (a := 6) (b := 5) (c := 5) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_6 := basis_mul_basis δ (n := 2) (a := 6) (b := 6) (c := 6) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_7 := basis_mul_basis δ (n := 2) (a := 6) (b := 7) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_8 := basis_mul_basis δ (n := 2) (a := 6) (b := 8) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_9 := basis_mul_basis δ (n := 2) (a := 6) (b := 9) (c := 9) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_10 := basis_mul_basis δ (n := 2) (a := 6) (b := 10) (c := 10) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_11 := basis_mul_basis δ (n := 2) (a := 6) (b := 11) (c := 11) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_12 := basis_mul_basis δ (n := 2) (a := 6) (b := 12) (c := 12) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_13 := basis_mul_basis δ (n := 2) (a := 6) (b := 13) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_14 := basis_mul_basis δ (n := 2) (a := 6) (b := 14) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_0 := basis_mul_basis δ (n := 2) (a := 7) (b := 0) (c := 5) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_1 := basis_mul_basis δ (n := 2) (a := 7) (b := 1) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_2 := basis_mul_basis δ (n := 2) (a := 7) (b := 2) (c := 11) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_3 := basis_mul_basis δ (n := 2) (a := 7) (b := 3) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_4 := basis_mul_basis δ (n := 2) (a := 7) (b := 4) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_5 := basis_mul_basis δ (n := 2) (a := 7) (b := 5) (c := 5) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_6 := basis_mul_basis δ (n := 2) (a := 7) (b := 6) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_7 := basis_mul_basis δ (n := 2) (a := 7) (b := 7) (c := 7) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_8 := basis_mul_basis δ (n := 2) (a := 7) (b := 8) (c := 11) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_9 := basis_mul_basis δ (n := 2) (a := 7) (b := 9) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_10 := basis_mul_basis δ (n := 2) (a := 7) (b := 10) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_11 := basis_mul_basis δ (n := 2) (a := 7) (b := 11) (c := 11) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_12 := basis_mul_basis δ (n := 2) (a := 7) (b := 12) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_13 := basis_mul_basis δ (n := 2) (a := 7) (b := 13) (c := 13) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_14 := basis_mul_basis δ (n := 2) (a := 7) (b := 14) (c := 14) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_0 := basis_mul_basis δ (n := 2) (a := 8) (b := 0) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_1 := basis_mul_basis δ (n := 2) (a := 8) (b := 1) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_2 := basis_mul_basis δ (n := 2) (a := 8) (b := 2) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_3 := basis_mul_basis δ (n := 2) (a := 8) (b := 3) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_4 := basis_mul_basis δ (n := 2) (a := 8) (b := 4) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_5 := basis_mul_basis δ (n := 2) (a := 8) (b := 5) (c := 9) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_6 := basis_mul_basis δ (n := 2) (a := 8) (b := 6) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_7 := basis_mul_basis δ (n := 2) (a := 8) (b := 7) (c := 10) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_8 := basis_mul_basis δ (n := 2) (a := 8) (b := 8) (c := 6) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_9 := basis_mul_basis δ (n := 2) (a := 8) (b := 9) (c := 5) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_10 := basis_mul_basis δ (n := 2) (a := 8) (b := 10) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_11 := basis_mul_basis δ (n := 2) (a := 8) (b := 11) (c := 12) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_12 := basis_mul_basis δ (n := 2) (a := 8) (b := 12) (c := 11) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_13 := basis_mul_basis δ (n := 2) (a := 8) (b := 13) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_14 := basis_mul_basis δ (n := 2) (a := 8) (b := 14) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9_0 := basis_mul_basis δ (n := 2) (a := 9) (b := 0) (c := 9) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9_1 := basis_mul_basis δ (n := 2) (a := 9) (b := 1) (c := 10) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9_2 := basis_mul_basis δ (n := 2) (a := 9) (b := 2) (c := 12) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9_3 := basis_mul_basis δ (n := 2) (a := 9) (b := 3) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9_4 := basis_mul_basis δ (n := 2) (a := 9) (b := 4) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9_5 := basis_mul_basis δ (n := 2) (a := 9) (b := 5) (c := 9) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9_6 := basis_mul_basis δ (n := 2) (a := 9) (b := 6) (c := 9) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9_7 := basis_mul_basis δ (n := 2) (a := 9) (b := 7) (c := 10) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9_8 := basis_mul_basis δ (n := 2) (a := 9) (b := 8) (c := 9) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9_9 := basis_mul_basis δ (n := 2) (a := 9) (b := 9) (c := 9) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9_10 := basis_mul_basis δ (n := 2) (a := 9) (b := 10) (c := 10) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9_11 := basis_mul_basis δ (n := 2) (a := 9) (b := 11) (c := 12) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9_12 := basis_mul_basis δ (n := 2) (a := 9) (b := 12) (c := 12) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9_13 := basis_mul_basis δ (n := 2) (a := 9) (b := 13) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9_14 := basis_mul_basis δ (n := 2) (a := 9) (b := 14) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10_0 := basis_mul_basis δ (n := 2) (a := 10) (b := 0) (c := 9) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10_1 := basis_mul_basis δ (n := 2) (a := 10) (b := 1) (c := 10) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10_2 := basis_mul_basis δ (n := 2) (a := 10) (b := 2) (c := 12) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10_3 := basis_mul_basis δ (n := 2) (a := 10) (b := 3) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10_4 := basis_mul_basis δ (n := 2) (a := 10) (b := 4) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10_5 := basis_mul_basis δ (n := 2) (a := 10) (b := 5) (c := 9) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10_6 := basis_mul_basis δ (n := 2) (a := 10) (b := 6) (c := 10) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10_7 := basis_mul_basis δ (n := 2) (a := 10) (b := 7) (c := 10) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10_8 := basis_mul_basis δ (n := 2) (a := 10) (b := 8) (c := 12) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10_9 := basis_mul_basis δ (n := 2) (a := 10) (b := 9) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10_10 := basis_mul_basis δ (n := 2) (a := 10) (b := 10) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10_11 := basis_mul_basis δ (n := 2) (a := 10) (b := 11) (c := 12) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10_12 := basis_mul_basis δ (n := 2) (a := 10) (b := 12) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10_13 := basis_mul_basis δ (n := 2) (a := 10) (b := 13) (c := 13) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10_14 := basis_mul_basis δ (n := 2) (a := 10) (b := 14) (c := 14) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11_0 := basis_mul_basis δ (n := 2) (a := 11) (b := 0) (c := 5) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11_1 := basis_mul_basis δ (n := 2) (a := 11) (b := 1) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11_2 := basis_mul_basis δ (n := 2) (a := 11) (b := 2) (c := 11) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11_3 := basis_mul_basis δ (n := 2) (a := 11) (b := 3) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11_4 := basis_mul_basis δ (n := 2) (a := 11) (b := 4) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11_5 := basis_mul_basis δ (n := 2) (a := 11) (b := 5) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11_6 := basis_mul_basis δ (n := 2) (a := 11) (b := 6) (c := 11) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11_7 := basis_mul_basis δ (n := 2) (a := 11) (b := 7) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11_8 := basis_mul_basis δ (n := 2) (a := 11) (b := 8) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11_9 := basis_mul_basis δ (n := 2) (a := 11) (b := 9) (c := 5) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11_10 := basis_mul_basis δ (n := 2) (a := 11) (b := 10) (c := 7) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11_11 := basis_mul_basis δ (n := 2) (a := 11) (b := 11) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11_12 := basis_mul_basis δ (n := 2) (a := 11) (b := 12) (c := 11) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11_13 := basis_mul_basis δ (n := 2) (a := 11) (b := 13) (c := 13) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11_14 := basis_mul_basis δ (n := 2) (a := 11) (b := 14) (c := 14) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12_0 := basis_mul_basis δ (n := 2) (a := 12) (b := 0) (c := 9) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12_1 := basis_mul_basis δ (n := 2) (a := 12) (b := 1) (c := 10) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12_2 := basis_mul_basis δ (n := 2) (a := 12) (b := 2) (c := 12) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12_3 := basis_mul_basis δ (n := 2) (a := 12) (b := 3) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12_4 := basis_mul_basis δ (n := 2) (a := 12) (b := 4) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12_5 := basis_mul_basis δ (n := 2) (a := 12) (b := 5) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12_6 := basis_mul_basis δ (n := 2) (a := 12) (b := 6) (c := 12) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12_7 := basis_mul_basis δ (n := 2) (a := 12) (b := 7) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12_8 := basis_mul_basis δ (n := 2) (a := 12) (b := 8) (c := 10) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12_9 := basis_mul_basis δ (n := 2) (a := 12) (b := 9) (c := 9) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12_10 := basis_mul_basis δ (n := 2) (a := 12) (b := 10) (c := 10) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12_11 := basis_mul_basis δ (n := 2) (a := 12) (b := 11) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12_12 := basis_mul_basis δ (n := 2) (a := 12) (b := 12) (c := 12) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12_13 := basis_mul_basis δ (n := 2) (a := 12) (b := 13) (c := 13) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12_14 := basis_mul_basis δ (n := 2) (a := 12) (b := 14) (c := 14) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13_0 := basis_mul_basis δ (n := 2) (a := 13) (b := 0) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13_1 := basis_mul_basis δ (n := 2) (a := 13) (b := 1) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13_2 := basis_mul_basis δ (n := 2) (a := 13) (b := 2) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13_3 := basis_mul_basis δ (n := 2) (a := 13) (b := 3) (c := 13) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13_4 := basis_mul_basis δ (n := 2) (a := 13) (b := 4) (c := 14) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13_5 := basis_mul_basis δ (n := 2) (a := 13) (b := 5) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13_6 := basis_mul_basis δ (n := 2) (a := 13) (b := 6) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13_7 := basis_mul_basis δ (n := 2) (a := 13) (b := 7) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13_8 := basis_mul_basis δ (n := 2) (a := 13) (b := 8) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13_9 := basis_mul_basis δ (n := 2) (a := 13) (b := 9) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13_10 := basis_mul_basis δ (n := 2) (a := 13) (b := 10) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13_11 := basis_mul_basis δ (n := 2) (a := 13) (b := 11) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13_12 := basis_mul_basis δ (n := 2) (a := 13) (b := 12) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13_13 := basis_mul_basis δ (n := 2) (a := 13) (b := 13) (c := 13) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13_14 := basis_mul_basis δ (n := 2) (a := 13) (b := 14) (c := 14) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14_0 := basis_mul_basis δ (n := 2) (a := 14) (b := 0) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14_1 := basis_mul_basis δ (n := 2) (a := 14) (b := 1) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14_2 := basis_mul_basis δ (n := 2) (a := 14) (b := 2) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14_3 := basis_mul_basis δ (n := 2) (a := 14) (b := 3) (c := 13) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14_4 := basis_mul_basis δ (n := 2) (a := 14) (b := 4) (c := 14) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14_5 := basis_mul_basis δ (n := 2) (a := 14) (b := 5) (c := 13) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14_6 := basis_mul_basis δ (n := 2) (a := 14) (b := 6) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14_7 := basis_mul_basis δ (n := 2) (a := 14) (b := 7) (c := 14) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14_8 := basis_mul_basis δ (n := 2) (a := 14) (b := 8) (c := 14) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14_9 := basis_mul_basis δ (n := 2) (a := 14) (b := 9) (c := 13) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14_10 := basis_mul_basis δ (n := 2) (a := 14) (b := 10) (c := 14) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14_11 := basis_mul_basis δ (n := 2) (a := 14) (b := 11) (c := 14) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14_12 := basis_mul_basis δ (n := 2) (a := 14) (b := 12) (c := 14) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14_13 := basis_mul_basis δ (n := 2) (a := 14) (b := 13) (c := 13) (κ := 2) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14_14 := basis_mul_basis δ (n := 2) (a := 14) (b := 14) (c := 14) (κ := 2) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [partitionAlgebraSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply', hsum,
    h0_0, h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7, h0_8, h0_9, h0_10, h0_11, h0_12, h0_13, h0_14, h1_0, h1_1, h1_2, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8, h1_9, h1_10, h1_11, h1_12, h1_13, h1_14, h2_0, h2_1, h2_2, h2_3, h2_4, h2_5, h2_6, h2_7, h2_8, h2_9, h2_10, h2_11, h2_12, h2_13, h2_14, h3_0, h3_1, h3_2, h3_3, h3_4, h3_5, h3_6, h3_7, h3_8, h3_9, h3_10, h3_11, h3_12, h3_13, h3_14, h4_0, h4_1, h4_2, h4_3, h4_4, h4_5, h4_6, h4_7, h4_8, h4_9, h4_10, h4_11, h4_12, h4_13, h4_14, h5_0, h5_1, h5_2, h5_3, h5_4, h5_5, h5_6, h5_7, h5_8, h5_9, h5_10, h5_11, h5_12, h5_13, h5_14, h6_0, h6_1, h6_2, h6_3, h6_4, h6_5, h6_6, h6_7, h6_8, h6_9, h6_10, h6_11, h6_12, h6_13, h6_14, h7_0, h7_1, h7_2, h7_3, h7_4, h7_5, h7_6, h7_7, h7_8, h7_9, h7_10, h7_11, h7_12, h7_13, h7_14, h8_0, h8_1, h8_2, h8_3, h8_4, h8_5, h8_6, h8_7, h8_8, h8_9, h8_10, h8_11, h8_12, h8_13, h8_14, h9_0, h9_1, h9_2, h9_3, h9_4, h9_5, h9_6, h9_7, h9_8, h9_9, h9_10, h9_11, h9_12, h9_13, h9_14, h10_0, h10_1, h10_2, h10_3, h10_4, h10_5, h10_6, h10_7, h10_8, h10_9, h10_10, h10_11, h10_12, h10_13, h10_14, h11_0, h11_1, h11_2, h11_3, h11_4, h11_5, h11_6, h11_7, h11_8, h11_9, h11_10, h11_11, h11_12, h11_13, h11_14, h12_0, h12_1, h12_2, h12_3, h12_4, h12_5, h12_6, h12_7, h12_8, h12_9, h12_10, h12_11, h12_12, h12_13, h12_14, h13_0, h13_1, h13_2, h13_3, h13_4, h13_5, h13_6, h13_7, h13_8, h13_9, h13_10, h13_11, h13_12, h13_13, h13_14, h14_0, h14_1, h14_2, h14_3, h14_4, h14_5, h14_6, h14_7, h14_8, h14_9, h14_10, h14_11, h14_12, h14_13, h14_14, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp (config := { decide := true })
  ring

/-! The anti-involution on every basis diagram for `n = 2`. -/

example (F : Type*) [Field F] (δ : F) :
    partitionAlgebraAntiInvolution 2 F δ (PartitionAlgebras.basis 2 F δ (index 2 0)) =
      PartitionAlgebras.basis 2 F δ (index 2 0) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    partitionAlgebraAntiInvolution 2 F δ (PartitionAlgebras.basis 2 F δ (index 2 1)) =
      PartitionAlgebras.basis 2 F δ (index 2 5) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    partitionAlgebraAntiInvolution 2 F δ (PartitionAlgebras.basis 2 F δ (index 2 2)) =
      PartitionAlgebras.basis 2 F δ (index 2 9) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    partitionAlgebraAntiInvolution 2 F δ (PartitionAlgebras.basis 2 F δ (index 2 3)) =
      PartitionAlgebras.basis 2 F δ (index 2 3) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    partitionAlgebraAntiInvolution 2 F δ (PartitionAlgebras.basis 2 F δ (index 2 4)) =
      PartitionAlgebras.basis 2 F δ (index 2 13) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    partitionAlgebraAntiInvolution 2 F δ (PartitionAlgebras.basis 2 F δ (index 2 5)) =
      PartitionAlgebras.basis 2 F δ (index 2 1) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    partitionAlgebraAntiInvolution 2 F δ (PartitionAlgebras.basis 2 F δ (index 2 6)) =
      PartitionAlgebras.basis 2 F δ (index 2 6) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    partitionAlgebraAntiInvolution 2 F δ (PartitionAlgebras.basis 2 F δ (index 2 7)) =
      PartitionAlgebras.basis 2 F δ (index 2 7) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    partitionAlgebraAntiInvolution 2 F δ (PartitionAlgebras.basis 2 F δ (index 2 8)) =
      PartitionAlgebras.basis 2 F δ (index 2 8) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    partitionAlgebraAntiInvolution 2 F δ (PartitionAlgebras.basis 2 F δ (index 2 9)) =
      PartitionAlgebras.basis 2 F δ (index 2 2) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    partitionAlgebraAntiInvolution 2 F δ (PartitionAlgebras.basis 2 F δ (index 2 10)) =
      PartitionAlgebras.basis 2 F δ (index 2 11) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    partitionAlgebraAntiInvolution 2 F δ (PartitionAlgebras.basis 2 F δ (index 2 11)) =
      PartitionAlgebras.basis 2 F δ (index 2 10) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    partitionAlgebraAntiInvolution 2 F δ (PartitionAlgebras.basis 2 F δ (index 2 12)) =
      PartitionAlgebras.basis 2 F δ (index 2 12) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    partitionAlgebraAntiInvolution 2 F δ (PartitionAlgebras.basis 2 F δ (index 2 13)) =
      PartitionAlgebras.basis 2 F δ (index 2 4) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    partitionAlgebraAntiInvolution 2 F δ (PartitionAlgebras.basis 2 F δ (index 2 14)) =
      PartitionAlgebras.basis 2 F δ (index 2 14) :=
  antiInvolution_basis δ _ _ (by decide) (by decide)

end Catalogue.Tests.PartitionAlgebras
