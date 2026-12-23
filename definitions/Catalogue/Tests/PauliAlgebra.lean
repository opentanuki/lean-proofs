import Catalogue.PauliAlgebra

/-! Checks of the Pauli algebra definitions against the records O000342, M001216, M001217,
M001218, M001219, M001220, M001221, M001610, and M001611: the structure constants against the
multiplication table of the object's page, and the maps on sample elements against values
computed outside Lean from the records' formulas, including the inverse formula over `ℚ`. -/

namespace Catalogue.Tests.PauliAlgebra

open Catalogue OpenTanuki MvPolynomial Module

/-- A sample element `x` of the Pauli algebra over `ℤ`. -/
abbrev x : Fin 8 → ℤ := ![1, 2, -1, 3, 2, -2, 1, 1]

/-- A sample element `y` of the Pauli algebra over `ℤ`. -/
abbrev y : Fin 8 → ℤ := ![2, -1, 1, 0, 3, 1, 1, -1]

/-! The multiplication table of the page, whose row `j` and column `i` hold the product `ji`. -/

example : structureTensor (PauliAlgebra.basis ℤ) = fun a b c =>
    (![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]], ![![0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0]], ![![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0]], ![![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0]]] : Fin 8 → Fin 8 → Fin 8 → ℤ) a b c := by
  rw [PauliAlgebra.structureTensor_basis]
  decide +kernel

/-! The product, square, outer product, and inner product. -/

example : StructAlg.equivFun (pauliAlgebraProduct ℤ (StructAlg.equivFun.symm x)
    (StructAlg.equivFun.symm y)) = ![7, -2, 6, 11, 8, 6, -8, 14] := by
  decide

example : ∀ k, eval x (pauliAlgebraSquaring ℤ k) = (![-5, 2, -6, 10, -2, -2, 6, 14] : Fin 8 → ℤ) k := by
  have key : ∀ k : Fin 8, (StructAlg.equivFun.symm x * StructAlg.equivFun.symm x :
      PauliAlgebra ℤ) k = (![-5, 2, -6, 10, -2, -2, 6, 14] : Fin 8 → ℤ) k := by
    decide +kernel
  intro k
  exact (eval_diagonalPolynomial (PauliAlgebra.basis ℤ) (PauliAlgebra.basis ℤ) (LinearMap.mul ℤ _)
    (StructAlg.equivFun.symm x) k).trans (key k)

example : StructAlg.equivFun (pauliAlgebraOuterProduct ℤ (StructAlg.equivFun.symm x)
    (StructAlg.equivFun.symm y)) = ![2, 3, -1, 7, 7, 5, -2, 14] := by
  decide

example : StructAlg.equivFun (pauliAlgebraInnerProduct ℤ (StructAlg.equivFun.symm x)
    (StructAlg.equivFun.symm y)) = ![7, -2, 6, 7, 8, -5, 0, 1] := by
  decide

/-! The reversion negates the bivectors and the trivector. -/

example (z : PauliAlgebra ℤ) (a : Fin 8) :
    pauliAlgebraReversion ℤ z a = (![1, 1, 1, -1, 1, -1, -1, -1] : Fin 8 → ℤ) a * z a := by
  rw [pauliAlgebraReversion, CliffordAlgebras.cliffordReversion_apply]
  congr 1
  revert a
  decide +kernel

/-! The rotor sandwich product of `V = 2 + e_{12} - e_{13} + 3 e_{23}` and `v = 2 e_1 - e_2 + 3 e_3`. -/

example : ∀ i, eval (![2, 1, -1, 3, 2, -1, 3] : Fin 7 → ℤ) (pauliAlgebraRotorSandwichProduct ℤ i) =
    (![18, 51, 15] : Fin 3 → ℤ) i := by
  intro i
  refine (eval_cliffordRotorSandwichProduct (p := 3) (q := 0) _ i).trans ?_
  revert i
  decide +kernel

/-! The squared norm of `x`. -/

example : eval x (pauliAlgebraSquaredNorm ℤ 0) = 25 := by
  simp only [pauliAlgebraSquaredNorm, cliffordSquaredNorm, map_sum, map_mul, eval_C, map_pow,
    eval_X]
  decide

/-! The inverse formula at `x` over `ℚ`, where `D(x) = 125`. -/

example : StructAlg.equivFun (PauliAlgebra.inverseFormula ℚ
    (StructAlg.equivFun.symm ![1, 2, -1, 3, 2, -2, 1, 1])) = ![(-1 / 25 : ℚ), (0 : ℚ), (1 / 5 : ℚ), (-7 / 25 : ℚ), (4 / 25 : ℚ), (0 : ℚ), (-1 / 5 : ℚ), (3 / 25 : ℚ)] := by
  have hr : cliffordReversion 3 0 ℚ = StructAlg.diagMap fun a =>
      (-1) ^ ((Finset.univ.filter fun s : Fin (3 + 0) => (a : ℕ).testBit s).card *
        ((Finset.univ.filter fun s : Fin (3 + 0) => (a : ℕ).testBit s).card - 1) / 2) :=
    LinearMap.ext fun z => StructAlg.ext fun a => CliffordAlgebras.cliffordReversion_apply z a
  have hc : cliffordConjugation 3 0 ℚ = StructAlg.diagMap fun a =>
      (-1) ^ ((Finset.univ.filter fun s : Fin (3 + 0) => (a : ℕ).testBit s).card *
        ((Finset.univ.filter fun s : Fin (3 + 0) => (a : ℕ).testBit s).card + 1) / 2) :=
    LinearMap.ext fun z => StructAlg.ext fun a => cliffordConjugation_apply z a
  have hg : cliffordGradeInvolution 3 0 ℚ = StructAlg.diagMap fun a =>
      (-1) ^ (Finset.univ.filter fun s : Fin (3 + 0) => (a : ℕ).testBit s).card :=
    LinearMap.ext fun z => StructAlg.ext fun a => cliffordGradeInvolution_apply z a
  simp only [PauliAlgebra.inverseFormula, hr, hc, hg]
  decide +kernel

end Catalogue.Tests.PauliAlgebra
