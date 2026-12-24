import OpenTanuki.RepresentationTheory.Decomposition
import OpenTanuki.Structures.Decomposition
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! A swap of two coordinates gives a representation equivalence between different diagonal
actions and an algebra equivalence between two presentations of a nonassociative product.
Larger rational certificates, with matrices computed by a sympy script outside Lean, check a
five-by-five inverse pair, the decomposition of the permutation representation of the dihedral
group of order six into the trivial and the two-dimensional representation, the Wedderburn
decomposition of the rational group algebra of the symmetric group on three letters, and a
change of basis of the cross product. Each check is also shown to reject a certificate that fails
exactly one of its conditions. -/

namespace OpenTanuki.Tests

open RepresentationTheory Structures
open scoped Matrix

private def swap : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![1, 0]]

private def inversePair : MatrixInverseCert ℤ 2 2 := ⟨swap, swap⟩

private def fromPower (a : Matrix (Fin 2) (Fin 2) ℤ) : MatrixRep ℤ (Multiplicative ℕ) 2 where
  toFun g := a ^ g.toAdd
  map_one' := pow_zero a
  map_mul' g h := pow_add a g.toAdd h.toAdd

private def ρ : MatrixRep ℤ (Multiplicative ℕ) 2 := fromPower (Matrix.diagonal ![2, 3])
private def σ : MatrixRep ℤ (Multiplicative ℕ) 2 := fromPower (Matrix.diagonal ![3, 2])

private def generators : List (Multiplicative ℕ) := [Multiplicative.ofAdd 1]

private def repCert : RepDecompositionCert ℤ 2 2 := ⟨inversePair⟩

example : repCert.check ρ σ generators = true := by decide +kernel

example : repCert.check ρ ρ generators = false := by decide +kernel

private def productTensor : Tensor 2 2 2 ℤ :=
  fun i j o => if i = 0 ∧ j = 1 ∧ o = 0 then 1 else 0

private def swappedTensor : Tensor 2 2 2 ℤ :=
  fun i j o => productTensor (1 - i) (1 - j) (1 - o)

private def algCert : DecompositionCert ℤ 2 2 := ⟨inversePair⟩

example : algCert.check productTensor swappedTensor = true := by decide +kernel

example : algCert.check productTensor productTensor = false := by decide +kernel

/-! Inverse pairs over the rationals. -/

private def tridiagonal : Matrix (Fin 5) (Fin 5) ℚ :=
  !![2, 1, 0, 0, 1; 1, 3, 1, 0, 0; 0, 1, 4, 1, 0; 0, 0, 1, 5, 1; 1, 0, 0, 1, 6]

private def tridiagonalInverse : Matrix (Fin 5) (Fin 5) ℚ :=
  !![301/442, -109/442, 1/17, 5/442, -3/26; -109/442, 201/442, -2/17, 7/442, 1/26;
    1/17, -2/17, 5/17, -1/17, 0; 5/442, 7/442, -1/17, 97/442, -1/26;
    -3/26, 1/26, 0, -1/26, 5/26]

example : (⟨tridiagonal, tridiagonalInverse⟩ : MatrixInverseCert ℚ 5 5).check = true := by
  decide +kernel

example : (⟨tridiagonal, tridiagonalInverse.updateRow 4
    ![-3/26, 1/26, 0, -1/26, 2513/13000]⟩ : MatrixInverseCert ℚ 5 5).check = false := by
  decide +kernel

/-- An inclusion of a plane into three-space and a projection back, inverse on one side only. -/
private def inclusion : Matrix (Fin 3) (Fin 2) ℚ := !![1, 0; 0, 1; 1, 1]

private def projection : Matrix (Fin 2) (Fin 3) ℚ := !![1, 0, 0; 0, 1, 0]

example : projection * inclusion = 1 := by decide +kernel

example : (⟨inclusion, projection⟩ : MatrixInverseCert ℚ 2 3).check = false := by decide +kernel

example : (⟨projection, inclusion⟩ : MatrixInverseCert ℚ 3 2).check = false := by decide +kernel

/-! The permutation representation of the dihedral group of order six. -/

open DihedralGroup in
private def permutationMatrix : DihedralGroup 3 → Matrix (Fin 3) (Fin 3) ℚ
  | r i => ![!![1, 0, 0; 0, 1, 0; 0, 0, 1], !![0, 0, 1; 1, 0, 0; 0, 1, 0],
      !![0, 1, 0; 0, 0, 1; 1, 0, 0]] i
  | sr i => ![!![1, 0, 0; 0, 0, 1; 0, 1, 0], !![0, 0, 1; 0, 1, 0; 1, 0, 0],
      !![0, 1, 0; 1, 0, 0; 0, 0, 1]] i

/-- The dihedral group permuting the vertices of a triangle. -/
private def permutationRep : MatrixRep ℚ (DihedralGroup 3) 3 where
  toFun := permutationMatrix
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

open DihedralGroup in
private def blockMatrix : DihedralGroup 3 → Matrix (Fin 3) (Fin 3) ℚ
  | r i => ![!![1, 0, 0; 0, 1, 0; 0, 0, 1], !![1, 0, 0; 0, 0, -1; 0, 1, -1],
      !![1, 0, 0; 0, -1, 1; 0, -1, 0]] i
  | sr i => ![!![1, 0, 0; 0, 1, 0; 0, 1, -1], !![1, 0, 0; 0, 0, -1; 0, -1, 0],
      !![1, 0, 0; 0, -1, 1; 0, 0, 1]] i

/-- The trivial representation followed by the two-dimensional one in the root lattice basis. -/
private def blockRep : MatrixRep ℚ (DihedralGroup 3) 3 where
  toFun := blockMatrix
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

private def dihedralGenerators : List (DihedralGroup 3) := [DihedralGroup.r 1, DihedralGroup.sr 0]

private theorem dihedralGenerators_closure :
    Subgroup.closure {g | g ∈ dihedralGenerators} = ⊤ := by
  have hwords : ∀ g : DihedralGroup 3, ∃ a : Fin 3, ∃ b : Fin 2,
      g = DihedralGroup.r 1 ^ a.val * DihedralGroup.sr 0 ^ b.val := by
    decide +kernel
  have hr : DihedralGroup.r 1 ∈ Subgroup.closure {g | g ∈ dihedralGenerators} :=
    Subgroup.subset_closure (by decide +kernel)
  have hs : DihedralGroup.sr 0 ∈ Subgroup.closure {g | g ∈ dihedralGenerators} :=
    Subgroup.subset_closure (by decide +kernel)
  rw [eq_top_iff]
  rintro g -
  obtain ⟨a, b, rfl⟩ := hwords g
  exact Subgroup.mul_mem _ (Subgroup.pow_mem _ hr _) (Subgroup.pow_mem _ hs _)

private def splitting : RepDecompositionCert ℚ 3 3 :=
  ⟨⟨!![1/3, 1/3, 1/3; 2/3, -1/3, -1/3; 1/3, 1/3, -2/3], !![1, 1, 0; 1, -1, 1; 1, 0, -1]⟩⟩

private theorem splitting_check :
    splitting.check permutationRep blockRep dihedralGenerators = true := by
  decide +kernel

/-- The checked splitting is an equivalence of the two representations. -/
noncomputable example : permutationRep.toRepresentation.Equiv blockRep.toRepresentation :=
  splitting.soundGroup permutationRep blockRep dihedralGenerators dihedralGenerators_closure
    splitting_check

/-- A change of basis twisted by a rotation intertwines the rotation but not the reflection. -/
private def twisted : RepDecompositionCert ℚ 3 3 :=
  ⟨⟨!![1/3, 1/3, 1/3; -1/3, -1/3, 2/3; 1/3, -2/3, 1/3], !![1, -1, 1; 1, 0, -1; 1, 1, 0]⟩⟩

example : twisted.check permutationRep blockRep [DihedralGroup.r 1] = true := by decide +kernel

example : twisted.check permutationRep blockRep dihedralGenerators = false := by decide +kernel

example : (⟨⟨splitting.linear.forward, splitting.linear.inverse.updateRow 0 ![1, 1, 1]⟩⟩ :
    RepDecompositionCert ℚ 3 3).check permutationRep blockRep dihedralGenerators = false := by
  decide +kernel

/-! The Wedderburn decomposition of the rational group algebra of the symmetric group on three
letters, with the elements in the order identity, (0 1), (1 2), (0 2), and the two three-cycles. -/

private def symmetricTable : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![1, 0, 4, 5, 2, 3], ![2, 5, 0, 4, 3, 1], ![3, 4, 5, 0, 1, 2],
    ![4, 3, 1, 2, 5, 0], ![5, 2, 3, 1, 0, 4]]

private def symmetricGroupTensor : Tensor 6 6 6 ℚ :=
  fun i j k => if symmetricTable i j = k then 1 else 0

/-- Two copies of the rationals followed by the two-by-two matrices with the units `E₀₀`, `E₀₁`,
`E₁₀`, `E₁₁`; with `opposite` the matrix block multiplies in the opposite order. -/
private def wedderburnTensor (opposite : Bool) : Tensor 6 6 6 ℚ := fun x y z =>
  if x.val < 2 ∨ y.val < 2 then (if x = y ∧ y = z ∧ x.val < 2 then 1 else 0)
  else
    let u := if opposite then y.val - 2 else x.val - 2
    let v := if opposite then x.val - 2 else y.val - 2
    if 2 ≤ z.val ∧ u % 2 = v / 2 ∧ (z.val - 2) / 2 = u / 2 ∧ (z.val - 2) % 2 = v % 2 then 1 else 0

private def fourier : DecompositionCert ℚ 6 6 :=
  ⟨⟨!![1, 1, 1, 1, 1, 1; 1, -1, -1, -1, 1, 1; 1, -1, 1, 0, 0, -1; 0, 1, 0, -1, -1, 1;
      0, 0, 1, -1, 1, -1; 1, 1, -1, 0, -1, 0],
    !![1/6, 1/6, 1/3, 0, 0, 1/3; 1/6, -1/6, -1/3, 0, 1/3, 1/3; 1/6, -1/6, 1/3, 1/3, 0, -1/3;
      1/6, -1/6, 0, -1/3, -1/3, 0; 1/6, 1/6, -1/3, -1/3, 1/3, 0; 1/6, 1/6, 0, 1/3, -1/3, -1/3]⟩⟩

private theorem fourier_check : fourier.check symmetricGroupTensor (wedderburnTensor false) = true :=
  by decide +kernel

/-- The checked isomorphism sends the identity of the group to the unit of the product. -/
example : fourier.sound symmetricGroupTensor (wedderburnTensor false) fourier_check
    (show Catalogue.StructAlg ℚ symmetricGroupTensor from Pi.single 0 1) =
      (show Catalogue.StructAlg ℚ (wedderburnTensor false) from ![1, 1, 1, 0, 0, 1]) := by
  rw [DecompositionCert.sound_apply]
  change fourier.linear.forward *ᵥ (Pi.single 0 1 : Fin 6 → ℚ) = ![1, 1, 1, 0, 0, 1]
  decide +kernel

example : fourier.check symmetricGroupTensor (wedderburnTensor true) = false := by decide +kernel

example : (⟨⟨fourier.linear.forward, fourier.linear.inverse.updateRow 0 ![7/6, 1/6, 1/3, 0, 0, 1/3]⟩⟩ :
    DecompositionCert ℚ 6 6).check symmetricGroupTensor (wedderburnTensor false) = false := by
  decide +kernel

/-! The cross product in the basis `e₀ + e₂`, `e₀ + e₁`, `e₁ + e₂`. -/

private def crossTensor : Tensor 3 3 3 ℚ :=
  ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]], ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]],
    ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]]

private def crossTensorInBasis : Tensor 3 3 3 ℚ :=
  ![![![0, 0, 0], ![-1/2, -1/2, 3/2], ![1/2, -3/2, 1/2]],
    ![![1/2, 1/2, -3/2], ![0, 0, 0], ![3/2, -1/2, -1/2]],
    ![![-1/2, 3/2, -1/2], ![-3/2, 1/2, 1/2], ![0, 0, 0]]]

private def crossChange : DecompositionCert ℚ 3 3 :=
  ⟨⟨!![1/2, -1/2, 1/2; 1/2, 1/2, -1/2; -1/2, 1/2, 1/2], !![1, 1, 0; 0, 1, 1; 1, 0, 1]⟩⟩

example : crossChange.check crossTensor crossTensorInBasis = true := by decide +kernel

example : crossChange.check crossTensor (fun a b c => crossTensorInBasis b a c) = false := by
  decide +kernel

end OpenTanuki.Tests
