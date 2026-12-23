import Catalogue.HammingTerwilligerAlgebras

/-! Checks of the Hamming Terwilliger definitions against the records O000284, M000534, M000867,
M000868, and M000910. The nonzero matrices and the products were computed outside Lean from the
record's text: the matrices `M^{t,p}_{i,j}` were built on all words, multiplied as matrices, and
the products decomposed in the basis, which also checks that they lie in its span. The dimensions
are `C(n + 3, 3)` for `q = 2` and `C(n + 4, 4)` for `q ≥ 3`. -/

namespace Catalogue.Tests.HammingTerwilligerAlgebras

open Catalogue OpenTanuki MvPolynomial Module HammingTerwilligerAlgebras

theorem two_le_three : 2 ≤ 3 := by norm_num

theorem two_le_two : 2 ≤ 2 := le_rfl

/-! The dimensions for `(n, q) = (1, 2), (1, 3), (2, 2), (2, 3)`. -/

example : (quads 1 2).length = 4 := by decide

example : (quads 1 3).length = 5 := by decide

example : (quads 2 2).length = 10 := by decide

example : (quads 2 3).length = 15 := by decide

/-! The parameters `[i, j, t, p]` of the basis for `(n, q) = (1, 3)` and `(2, 2)`. -/

example : quads 1 3 = [[0, 0, 0, 0], [0, 1, 0, 0], [1, 0, 0, 0], [1, 1, 1, 0], [1, 1, 1, 1]] := by decide

example : quads 2 2 =
    [[0, 0, 0, 0], [0, 1, 0, 0], [0, 2, 0, 0], [1, 0, 0, 0], [1, 1, 0, 0], [1, 1, 1, 1], [1, 2, 1, 1], [2, 0, 0, 0], [2, 1, 1, 1], [2, 2, 2, 2]] := by
  decide

/-! All structure constants for `(n, q) = (1, 3)`, listed by `a`, then `b`, then `c`. -/

example : ((List.range 5).flatMap fun a => (List.range 5).flatMap fun b =>
    (List.range 5).map fun c => structureConstant 1 3 a b c) =
      [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1] := by
  decide

/-! Some nonzero rows of structure constants for `(n, q) = (2, 2)`. -/

example : (List.range 10).map (structureConstant 2 2 2 8) = [0, 1, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

example : (List.range 10).map (structureConstant 2 2 4 5) = [0, 0, 0, 0, 1, 0, 0, 0, 0, 0] := by decide

example : (List.range 10).map (structureConstant 2 2 5 5) = [0, 0, 0, 0, 0, 1, 0, 0, 0, 0] := by decide

example : (List.range 10).map (structureConstant 2 2 6 9) = [0, 0, 0, 0, 0, 0, 1, 0, 0, 0] := by decide

example : (List.range 10).map (structureConstant 2 2 8 5) = [0, 0, 0, 0, 0, 0, 0, 0, 1, 0] := by decide

example : (List.range 10).map (structureConstant 2 2 9 9) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by decide

/-! Products of basis matrices for `(n, q) = (1, 3)`. -/

example (F : Type*) [Field F] :
    HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 2) * HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 1) =
      HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 3) +
        HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 4) := by
  have h0 : structureConstant 1 3 2 1 0 = 0 := by decide
  have h1 : structureConstant 1 3 2 1 1 = 0 := by decide
  have h2 : structureConstant 1 3 2 1 2 = 0 := by decide
  have h3 : structureConstant 1 3 2 1 3 = 1 := by decide
  have h4 : structureConstant 1 3 2 1 4 = 1 := by decide
  refine StructAlg.ext fun k => ?_
  rw [HammingTerwilligerAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [tensor, StructAlg.basis_apply, index, h0, h1, h2, h3, h4]

example (F : Type*) [Field F] :
    HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 1) * HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 2) =
      (2 : F) • HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 0) := by
  have h0 : structureConstant 1 3 1 2 0 = 2 := by decide
  have h1 : structureConstant 1 3 1 2 1 = 0 := by decide
  have h2 : structureConstant 1 3 1 2 2 = 0 := by decide
  have h3 : structureConstant 1 3 1 2 3 = 0 := by decide
  have h4 : structureConstant 1 3 1 2 4 = 0 := by decide
  refine StructAlg.ext fun k => ?_
  rw [HammingTerwilligerAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [tensor, StructAlg.basis_apply, index, h0, h1, h2, h3, h4]

example (F : Type*) [Field F] :
    HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 3) * HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 4) =
      HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 3) := by
  have h0 : structureConstant 1 3 3 4 0 = 0 := by decide
  have h1 : structureConstant 1 3 3 4 1 = 0 := by decide
  have h2 : structureConstant 1 3 3 4 2 = 0 := by decide
  have h3 : structureConstant 1 3 3 4 3 = 1 := by decide
  have h4 : structureConstant 1 3 3 4 4 = 0 := by decide
  refine StructAlg.ext fun k => ?_
  rw [HammingTerwilligerAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [tensor, StructAlg.basis_apply, index, h0, h1, h2, h3, h4]

example (F : Type*) [Field F] :
    HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 4) * HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 4) =
      HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 4) := by
  have h0 : structureConstant 1 3 4 4 0 = 0 := by decide
  have h1 : structureConstant 1 3 4 4 1 = 0 := by decide
  have h2 : structureConstant 1 3 4 4 2 = 0 := by decide
  have h3 : structureConstant 1 3 4 4 3 = 0 := by decide
  have h4 : structureConstant 1 3 4 4 4 = 1 := by decide
  refine StructAlg.ext fun k => ?_
  rw [HammingTerwilligerAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [tensor, StructAlg.basis_apply, index, h0, h1, h2, h3, h4]

example (F : Type*) [Field F] :
    HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 2) * HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 3) =
      0 := by
  have h0 : structureConstant 1 3 2 3 0 = 0 := by decide
  have h1 : structureConstant 1 3 2 3 1 = 0 := by decide
  have h2 : structureConstant 1 3 2 3 2 = 0 := by decide
  have h3 : structureConstant 1 3 2 3 3 = 0 := by decide
  have h4 : structureConstant 1 3 2 3 4 = 0 := by decide
  refine StructAlg.ext fun k => ?_
  rw [HammingTerwilligerAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [tensor, index, h0, h1, h2, h3, h4]

/-- The commutator `[M_1, M_2] = M_1 M_2 - M_2 M_1` for `(n, q) = (1, 3)`. -/
example (F : Type*) [Field F] :
    hammingTerwilligerCommutator 1 3 two_le_three F (HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 1)) (HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 2)) =
      ((2 : F) • HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 0)) -
        (HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 3) +
        HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 4)) := by
  have h0 : structureConstant 1 3 1 2 0 = 2 := by decide
  have h1 : structureConstant 1 3 1 2 1 = 0 := by decide
  have h2 : structureConstant 1 3 1 2 2 = 0 := by decide
  have h3 : structureConstant 1 3 1 2 3 = 0 := by decide
  have h4 : structureConstant 1 3 1 2 4 = 0 := by decide
  have g0 : structureConstant 1 3 2 1 0 = 0 := by decide
  have g1 : structureConstant 1 3 2 1 1 = 0 := by decide
  have g2 : structureConstant 1 3 2 1 2 = 0 := by decide
  have g3 : structureConstant 1 3 2 1 3 = 1 := by decide
  have g4 : structureConstant 1 3 2 1 4 = 1 := by decide
  refine StructAlg.ext fun k => ?_
  simp only [hammingTerwilligerCommutator, LinearMap.sub_apply, LinearMap.flip_apply,
    LinearMap.mul_apply']
  rw [StructAlg.sub_apply, HammingTerwilligerAlgebras.basis, StructAlg.basis_mul_basis_apply,
    StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [tensor, StructAlg.basis_apply, index, h0, h1, h2, h3, h4, g0, g1, g2, g3, g4]

/-! The transpose `M^{t,p}_{i,j} ↦ M^{t,p}_{j,i}` on every basis matrix for `(n, q) = (1, 3)`. -/

example (F : Type*) [Field F] :
    hammingTerwilligerAntiInvolution 1 3 two_le_three F (HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 0)) =
      HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 0) :=
  basisRelabel_basis _ _ (by decide) (by decide)

example (F : Type*) [Field F] :
    hammingTerwilligerAntiInvolution 1 3 two_le_three F (HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 1)) =
      HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 2) :=
  basisRelabel_basis _ _ (by decide) (by decide)

example (F : Type*) [Field F] :
    hammingTerwilligerAntiInvolution 1 3 two_le_three F (HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 2)) =
      HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 1) :=
  basisRelabel_basis _ _ (by decide) (by decide)

example (F : Type*) [Field F] :
    hammingTerwilligerAntiInvolution 1 3 two_le_three F (HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 3)) =
      HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 3) :=
  basisRelabel_basis _ _ (by decide) (by decide)

example (F : Type*) [Field F] :
    hammingTerwilligerAntiInvolution 1 3 two_le_three F (HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 4)) =
      HammingTerwilligerAlgebras.basis 1 3 two_le_three F (index 1 3 4) :=
  basisRelabel_basis _ _ (by decide) (by decide)

/-- The coordinate 1 of the square for `(n, q) = (1, 3)`. -/
example (F : Type*) [Field F] :
    hammingTerwilligerSquaring 1 3 two_le_three F (index 1 3 1) =
      X (index 1 3 0) * X (index 1 3 1) +
        X (index 1 3 1) * X (index 1 3 3) +
        X (index 1 3 1) * X (index 1 3 4) := by
  have h00 : structureConstant 1 3 0 0 1 = 0 := by decide
  have h01 : structureConstant 1 3 0 1 1 = 1 := by decide
  have h02 : structureConstant 1 3 0 2 1 = 0 := by decide
  have h03 : structureConstant 1 3 0 3 1 = 0 := by decide
  have h04 : structureConstant 1 3 0 4 1 = 0 := by decide
  have h10 : structureConstant 1 3 1 0 1 = 0 := by decide
  have h11 : structureConstant 1 3 1 1 1 = 0 := by decide
  have h12 : structureConstant 1 3 1 2 1 = 0 := by decide
  have h13 : structureConstant 1 3 1 3 1 = 1 := by decide
  have h14 : structureConstant 1 3 1 4 1 = 1 := by decide
  have h20 : structureConstant 1 3 2 0 1 = 0 := by decide
  have h21 : structureConstant 1 3 2 1 1 = 0 := by decide
  have h22 : structureConstant 1 3 2 2 1 = 0 := by decide
  have h23 : structureConstant 1 3 2 3 1 = 0 := by decide
  have h24 : structureConstant 1 3 2 4 1 = 0 := by decide
  have h30 : structureConstant 1 3 3 0 1 = 0 := by decide
  have h31 : structureConstant 1 3 3 1 1 = 0 := by decide
  have h32 : structureConstant 1 3 3 2 1 = 0 := by decide
  have h33 : structureConstant 1 3 3 3 1 = 0 := by decide
  have h34 : structureConstant 1 3 3 4 1 = 0 := by decide
  have h40 : structureConstant 1 3 4 0 1 = 0 := by decide
  have h41 : structureConstant 1 3 4 1 1 = 0 := by decide
  have h42 : structureConstant 1 3 4 2 1 = 0 := by decide
  have h43 : structureConstant 1 3 4 3 1 = 0 := by decide
  have h44 : structureConstant 1 3 4 4 1 = 0 := by decide
  simp [hammingTerwilligerSquaring, diagonalPolynomial, bilinearTensor,
    HammingTerwilligerAlgebras.basis, StructAlg.basis_mul_basis_apply, tensor, index,
    sum_fin_of_eq (show (quads 1 3).length = 5 by decide), Fin.sum_univ_five, h00, h01, h02, h03, h04, h10, h11, h12, h13, h14, h20, h21, h22, h23, h24, h30, h31, h32, h33, h34, h40, h41, h42, h43, h44]
  ring

/-- The coordinate 4 of the square for `(n, q) = (1, 3)`. -/
example (F : Type*) [Field F] :
    hammingTerwilligerSquaring 1 3 two_le_three F (index 1 3 4) =
      X (index 1 3 2) * X (index 1 3 1) +
        X (index 1 3 3) * X (index 1 3 3) +
        X (index 1 3 4) * X (index 1 3 4) := by
  have h00 : structureConstant 1 3 0 0 4 = 0 := by decide
  have h01 : structureConstant 1 3 0 1 4 = 0 := by decide
  have h02 : structureConstant 1 3 0 2 4 = 0 := by decide
  have h03 : structureConstant 1 3 0 3 4 = 0 := by decide
  have h04 : structureConstant 1 3 0 4 4 = 0 := by decide
  have h10 : structureConstant 1 3 1 0 4 = 0 := by decide
  have h11 : structureConstant 1 3 1 1 4 = 0 := by decide
  have h12 : structureConstant 1 3 1 2 4 = 0 := by decide
  have h13 : structureConstant 1 3 1 3 4 = 0 := by decide
  have h14 : structureConstant 1 3 1 4 4 = 0 := by decide
  have h20 : structureConstant 1 3 2 0 4 = 0 := by decide
  have h21 : structureConstant 1 3 2 1 4 = 1 := by decide
  have h22 : structureConstant 1 3 2 2 4 = 0 := by decide
  have h23 : structureConstant 1 3 2 3 4 = 0 := by decide
  have h24 : structureConstant 1 3 2 4 4 = 0 := by decide
  have h30 : structureConstant 1 3 3 0 4 = 0 := by decide
  have h31 : structureConstant 1 3 3 1 4 = 0 := by decide
  have h32 : structureConstant 1 3 3 2 4 = 0 := by decide
  have h33 : structureConstant 1 3 3 3 4 = 1 := by decide
  have h34 : structureConstant 1 3 3 4 4 = 0 := by decide
  have h40 : structureConstant 1 3 4 0 4 = 0 := by decide
  have h41 : structureConstant 1 3 4 1 4 = 0 := by decide
  have h42 : structureConstant 1 3 4 2 4 = 0 := by decide
  have h43 : structureConstant 1 3 4 3 4 = 0 := by decide
  have h44 : structureConstant 1 3 4 4 4 = 1 := by decide
  simp [hammingTerwilligerSquaring, diagonalPolynomial, bilinearTensor,
    HammingTerwilligerAlgebras.basis, StructAlg.basis_mul_basis_apply, tensor, index,
    sum_fin_of_eq (show (quads 1 3).length = 5 by decide), Fin.sum_univ_five, h00, h01, h02, h03, h04, h10, h11, h12, h13, h14, h20, h21, h22, h23, h24, h30, h31, h32, h33, h34, h40, h41, h42, h43, h44]

end Catalogue.Tests.HammingTerwilligerAlgebras
