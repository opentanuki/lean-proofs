import Catalogue.DiracAlgebra

/-! Checks of the Dirac algebra definitions against the records O000344, M001228, M001229,
M001230, M001614, and M001615. The product, square, and reversion are checked on sample elements
against values computed outside Lean from the records' formulas with `η = diag(1, -1, -1, -1)`.
The Dirac representation is checked over `ZMod 5` with `i = 2`, a square root of `-1`: the
matrices `Γ_S` against those computed outside Lean from the record's gamma matrices, the image of a
sample element, and the multiplicativity `Γ_S Γ_T = Γ(γ^S γ^T)` on all pairs of blades. The
inverse is the formula `SpacetimeAlgebra.inverseFormula`, checked at a sample element over `ℚ`. -/

namespace Catalogue.Tests.DiracAlgebra

open Catalogue OpenTanuki MvPolynomial Module

/-- A sample element `x` of the Dirac algebra over `ℤ`. -/
abbrev x : Fin 16 → ℤ := ![1, 2, -1, 3, 2, -2, 1, 1, 0, 1, -1, 2, 1, 0, 3, -1]

/-- A sample element `y` of the Dirac algebra over `ℤ`. -/
abbrev y : Fin 16 → ℤ := ![2, -1, 1, 0, 3, 1, 1, -1, 1, 1, 0, -2, 2, 1, -1, 1]

example : StructAlg.equivFun (diracAlgebraProduct ℤ (StructAlg.equivFun.symm x)
    (StructAlg.equivFun.symm y)) = ![-6, 2, -7, 6, 5, 8, -11, 24, -8, 14, -4, -4, 11, -5, 10, 1] := by
  decide +kernel

example : ∀ k, eval x (diracAlgebraSquaring ℤ k) = (![14, 6, -8, 4, 4, -4, 4, 14, 6, 0, 14, 2, 2, 0, 8, 2] : Fin 16 → ℤ) k := by
  have key : ∀ k : Fin 16, (StructAlg.equivFun.symm x * StructAlg.equivFun.symm x :
      DiracAlgebra ℤ) k = (![14, 6, -8, 4, 4, -4, 4, 14, 6, 0, 14, 2, 2, 0, 8, 2] : Fin 16 → ℤ) k := by
    decide +kernel
  intro k
  exact (eval_diagonalPolynomial (DiracAlgebra.basis ℤ) (DiracAlgebra.basis ℤ) (LinearMap.mul ℤ _)
    (StructAlg.equivFun.symm x) k).trans (key k)

example (z : DiracAlgebra ℤ) (a : Fin 16) :
    diracAlgebraReversion ℤ z a = (![1, 1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1] : Fin 16 → ℤ) a * z a := by
  rw [diracAlgebraReversion, CliffordAlgebras.cliffordReversion_apply]
  congr 1
  revert a
  decide +kernel

/-! The Dirac representation over `ZMod 5` with `i = 2`. -/

/-- The matrices `Γ_S` over `ZMod 5`, computed outside Lean from the record's gamma matrices. -/
abbrev gamma5 : Fin 16 → Matrix (Fin 4) (Fin 4) (ZMod 5) := ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 4, 0; 0, 0, 0, 4], !![0, 0, 0, 1; 0, 0, 1, 0; 0, 4, 0, 0; 4, 0, 0, 0], !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0], !![0, 0, 0, 3; 0, 0, 2, 0; 0, 2, 0, 0; 3, 0, 0, 0], !![0, 0, 0, 3; 0, 0, 2, 0; 0, 3, 0, 0; 2, 0, 0, 0], !![3, 0, 0, 0; 0, 2, 0, 0; 0, 0, 3, 0; 0, 0, 0, 2], !![3, 0, 0, 0; 0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 3], !![0, 0, 1, 0; 0, 0, 0, 4; 4, 0, 0, 0; 0, 1, 0, 0], !![0, 0, 1, 0; 0, 0, 0, 4; 1, 0, 0, 0; 0, 4, 0, 0], !![0, 1, 0, 0; 4, 0, 0, 0; 0, 0, 0, 1; 0, 0, 4, 0], !![0, 1, 0, 0; 4, 0, 0, 0; 0, 0, 0, 4; 0, 0, 1, 0], !![0, 3, 0, 0; 3, 0, 0, 0; 0, 0, 0, 3; 0, 0, 3, 0], !![0, 3, 0, 0; 3, 0, 0, 0; 0, 0, 0, 2; 0, 0, 2, 0], !![0, 0, 3, 0; 0, 0, 0, 3; 2, 0, 0, 0; 0, 2, 0, 0], !![0, 0, 3, 0; 0, 0, 0, 3; 3, 0, 0, 0; 0, 3, 0, 0]]

example : ∀ S, diracBladeMatrix (ZMod 5) 2 S = gamma5 S := by
  decide +kernel

example : diracRepresentation (ZMod 5) 2 (by decide) (StructAlg.equivFun.symm fun k => (x k : ZMod 5)) =
    ![4, 4, 2, 2, 2, 2, 2, 0, 4, 2, 4, 0, 1, 2, 1, 4] := by
  decide +kernel

example : ∀ S T : Fin 16, diracBladeMatrix (ZMod 5) 2 S * diracBladeMatrix (ZMod 5) 2 T =
    ∑ U : Fin 16, CliffordAlgebras.tensor 1 3 (ZMod 5) S T U • diracBladeMatrix (ZMod 5) 2 U := by
  decide +kernel

/-! The inverse formula at a second sample element over `ℚ`, where `D(x) = 245`. -/

example : StructAlg.equivFun (SpacetimeAlgebra.inverseFormula ℚ
    (StructAlg.equivFun.symm ![3, 0, 1, -1, 0, 2, 0, 1, 1, 0, -2, 0, 1, 1, 0, 2])) = ![(39 / 245 : ℚ), (-2 / 245 : ℚ), (-43 / 245 : ℚ), (-1 / 245 : ℚ), (-2 / 245 : ℚ), (-2 / 35 : ℚ), (4 / 245 : ℚ), (-47 / 245 : ℚ), (-1 / 35 : ℚ), (4 / 245 : ℚ), (6 / 245 : ℚ), (-2 / 245 : ℚ), (-11 / 245 : ℚ), (-3 / 245 : ℚ), (18 / 245 : ℚ), (-16 / 245 : ℚ)] := by
  have hc : cliffordConjugation 1 3 ℚ = StructAlg.diagMap fun a =>
      (-1) ^ ((Finset.univ.filter fun s : Fin (1 + 3) => (a : ℕ).testBit s).card *
        ((Finset.univ.filter fun s : Fin (1 + 3) => (a : ℕ).testBit s).card + 1) / 2) :=
    LinearMap.ext fun z => StructAlg.ext fun a => cliffordConjugation_apply z a
  simp only [SpacetimeAlgebra.inverseFormula, hc]
  decide +kernel

end Catalogue.Tests.DiracAlgebra
