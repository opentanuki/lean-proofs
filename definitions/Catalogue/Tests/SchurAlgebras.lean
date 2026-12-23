import Catalogue.SchurAlgebras

/-! Checks of the Schur algebra definitions against the records O000263, M000513, M000812, M000813,
and M000906. The orbits and the products were computed outside Lean from the record's text: the
orbit sums `ξ_A` of `S_r` on `I × I` were built as `I × I` matrices, multiplied as matrices, and the
products decomposed in the basis, which checks the record's product formula. The dimensions are
`C(n^2 + r - 1, r)`. -/

namespace Catalogue.Tests.SchurAlgebras

open Catalogue OpenTanuki MvPolynomial Module SchurAlgebras

example : (matrices 2 1).length = 4 := by decide

example : (matrices 2 2).length = 10 := by decide

example : (matrices 2 3).length = 20 := by decide

example : (matrices 3 1).length = 9 := by decide

/-! The matrices of the orbits for `(n, r) = (2, 2)`, row by row, in the order of the basis. -/

example : matrices 2 2 =
    [[0, 0, 0, 2], [0, 0, 1, 1], [0, 0, 2, 0], [0, 1, 0, 1], [0, 1, 1, 0], [0, 2, 0, 0], [1, 0, 0, 1], [1, 0, 1, 0], [1, 1, 0, 0], [2, 0, 0, 0]] := by
  decide

/-! All structure constants for `(n, r) = (2, 1)`, listed by `a`, then `b`, then `c`. -/

example : ((List.range 4).flatMap fun a => (List.range 4).flatMap fun b =>
    (List.range 4).map fun c => structureConstant 2 1 a b c) =
      [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1] := by
  decide

/-! Rows of structure constants for `(n, r) = (2, 2)`. -/

example : (List.range 10).map (structureConstant 2 2 9 4) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

example : (List.range 10).map (structureConstant 2 2 5 8) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

example : (List.range 10).map (structureConstant 2 2 0 7) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

example : (List.range 10).map (structureConstant 2 2 3 0) = [0, 0, 0, 1, 0, 0, 0, 0, 0, 0] := by decide

example : (List.range 10).map (structureConstant 2 2 2 1) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

example : (List.range 10).map (structureConstant 2 2 5 7) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

example : (List.range 10).map (structureConstant 2 2 3 6) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

example : (List.range 10).map (structureConstant 2 2 8 1) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

/-! Products of basis elements for `(n, r) = (2, 2)`. -/

-- (0, 0, 1, 1) * (0, 1, 0, 1)
example (F : Type*) [Field F] :
    SchurAlgebras.basis 2 2 F (index 2 2 1) * SchurAlgebras.basis 2 2 F (index 2 2 3) =
      (2 : F) • SchurAlgebras.basis 2 2 F (index 2 2 0) := by
  have h0 : structureConstant 2 2 1 3 0 = 2 := by decide
  have h1 : structureConstant 2 2 1 3 1 = 0 := by decide
  have h2 : structureConstant 2 2 1 3 2 = 0 := by decide
  have h3 : structureConstant 2 2 1 3 3 = 0 := by decide
  have h4 : structureConstant 2 2 1 3 4 = 0 := by decide
  have h5 : structureConstant 2 2 1 3 5 = 0 := by decide
  have h6 : structureConstant 2 2 1 3 6 = 0 := by decide
  have h7 : structureConstant 2 2 1 3 7 = 0 := by decide
  have h8 : structureConstant 2 2 1 3 8 = 0 := by decide
  have h9 : structureConstant 2 2 1 3 9 = 0 := by decide
  refine StructAlg.ext fun k => ?_
  rw [SchurAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [tensor, StructAlg.basis_apply, index, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

-- (1, 1, 0, 0) * (1, 0, 1, 0)
example (F : Type*) [Field F] :
    SchurAlgebras.basis 2 2 F (index 2 2 8) * SchurAlgebras.basis 2 2 F (index 2 2 7) =
      (2 : F) • SchurAlgebras.basis 2 2 F (index 2 2 9) := by
  have h0 : structureConstant 2 2 8 7 0 = 0 := by decide
  have h1 : structureConstant 2 2 8 7 1 = 0 := by decide
  have h2 : structureConstant 2 2 8 7 2 = 0 := by decide
  have h3 : structureConstant 2 2 8 7 3 = 0 := by decide
  have h4 : structureConstant 2 2 8 7 4 = 0 := by decide
  have h5 : structureConstant 2 2 8 7 5 = 0 := by decide
  have h6 : structureConstant 2 2 8 7 6 = 0 := by decide
  have h7 : structureConstant 2 2 8 7 7 = 0 := by decide
  have h8 : structureConstant 2 2 8 7 8 = 0 := by decide
  have h9 : structureConstant 2 2 8 7 9 = 2 := by decide
  refine StructAlg.ext fun k => ?_
  rw [SchurAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [tensor, StructAlg.basis_apply, index, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

-- (0, 0, 0, 2) * (0, 0, 0, 2)
example (F : Type*) [Field F] :
    SchurAlgebras.basis 2 2 F (index 2 2 0) * SchurAlgebras.basis 2 2 F (index 2 2 0) =
      SchurAlgebras.basis 2 2 F (index 2 2 0) := by
  have h0 : structureConstant 2 2 0 0 0 = 1 := by decide
  have h1 : structureConstant 2 2 0 0 1 = 0 := by decide
  have h2 : structureConstant 2 2 0 0 2 = 0 := by decide
  have h3 : structureConstant 2 2 0 0 3 = 0 := by decide
  have h4 : structureConstant 2 2 0 0 4 = 0 := by decide
  have h5 : structureConstant 2 2 0 0 5 = 0 := by decide
  have h6 : structureConstant 2 2 0 0 6 = 0 := by decide
  have h7 : structureConstant 2 2 0 0 7 = 0 := by decide
  have h8 : structureConstant 2 2 0 0 8 = 0 := by decide
  have h9 : structureConstant 2 2 0 0 9 = 0 := by decide
  refine StructAlg.ext fun k => ?_
  rw [SchurAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [tensor, StructAlg.basis_apply, index, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

-- (0, 1, 1, 0) * (0, 1, 0, 1)
example (F : Type*) [Field F] :
    SchurAlgebras.basis 2 2 F (index 2 2 4) * SchurAlgebras.basis 2 2 F (index 2 2 3) =
      SchurAlgebras.basis 2 2 F (index 2 2 3) := by
  have h0 : structureConstant 2 2 4 3 0 = 0 := by decide
  have h1 : structureConstant 2 2 4 3 1 = 0 := by decide
  have h2 : structureConstant 2 2 4 3 2 = 0 := by decide
  have h3 : structureConstant 2 2 4 3 3 = 1 := by decide
  have h4 : structureConstant 2 2 4 3 4 = 0 := by decide
  have h5 : structureConstant 2 2 4 3 5 = 0 := by decide
  have h6 : structureConstant 2 2 4 3 6 = 0 := by decide
  have h7 : structureConstant 2 2 4 3 7 = 0 := by decide
  have h8 : structureConstant 2 2 4 3 8 = 0 := by decide
  have h9 : structureConstant 2 2 4 3 9 = 0 := by decide
  refine StructAlg.ext fun k => ?_
  rw [SchurAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [tensor, StructAlg.basis_apply, index, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

-- (0, 1, 1, 0) * (1, 0, 0, 1)
example (F : Type*) [Field F] :
    SchurAlgebras.basis 2 2 F (index 2 2 4) * SchurAlgebras.basis 2 2 F (index 2 2 6) =
      SchurAlgebras.basis 2 2 F (index 2 2 4) := by
  have h0 : structureConstant 2 2 4 6 0 = 0 := by decide
  have h1 : structureConstant 2 2 4 6 1 = 0 := by decide
  have h2 : structureConstant 2 2 4 6 2 = 0 := by decide
  have h3 : structureConstant 2 2 4 6 3 = 0 := by decide
  have h4 : structureConstant 2 2 4 6 4 = 1 := by decide
  have h5 : structureConstant 2 2 4 6 5 = 0 := by decide
  have h6 : structureConstant 2 2 4 6 6 = 0 := by decide
  have h7 : structureConstant 2 2 4 6 7 = 0 := by decide
  have h8 : structureConstant 2 2 4 6 8 = 0 := by decide
  have h9 : structureConstant 2 2 4 6 9 = 0 := by decide
  refine StructAlg.ext fun k => ?_
  rw [SchurAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [tensor, StructAlg.basis_apply, index, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- A commutator for `(n, r) = (2, 2)`. -/
example (F : Type*) [Field F] :
    schurAlgebraCommutator 2 2 F (SchurAlgebras.basis 2 2 F (index 2 2 0)) (SchurAlgebras.basis 2 2 F (index 2 2 1)) =
      (SchurAlgebras.basis 2 2 F (index 2 2 1)) -
        (0) := by
  have h0 : structureConstant 2 2 0 1 0 = 0 := by decide
  have h1 : structureConstant 2 2 0 1 1 = 1 := by decide
  have h2 : structureConstant 2 2 0 1 2 = 0 := by decide
  have h3 : structureConstant 2 2 0 1 3 = 0 := by decide
  have h4 : structureConstant 2 2 0 1 4 = 0 := by decide
  have h5 : structureConstant 2 2 0 1 5 = 0 := by decide
  have h6 : structureConstant 2 2 0 1 6 = 0 := by decide
  have h7 : structureConstant 2 2 0 1 7 = 0 := by decide
  have h8 : structureConstant 2 2 0 1 8 = 0 := by decide
  have h9 : structureConstant 2 2 0 1 9 = 0 := by decide
  have g0 : structureConstant 2 2 1 0 0 = 0 := by decide
  have g1 : structureConstant 2 2 1 0 1 = 0 := by decide
  have g2 : structureConstant 2 2 1 0 2 = 0 := by decide
  have g3 : structureConstant 2 2 1 0 3 = 0 := by decide
  have g4 : structureConstant 2 2 1 0 4 = 0 := by decide
  have g5 : structureConstant 2 2 1 0 5 = 0 := by decide
  have g6 : structureConstant 2 2 1 0 6 = 0 := by decide
  have g7 : structureConstant 2 2 1 0 7 = 0 := by decide
  have g8 : structureConstant 2 2 1 0 8 = 0 := by decide
  have g9 : structureConstant 2 2 1 0 9 = 0 := by decide
  refine StructAlg.ext fun k => ?_
  simp only [schurAlgebraCommutator, LinearMap.sub_apply, LinearMap.flip_apply,
    LinearMap.mul_apply']
  rw [StructAlg.sub_apply, SchurAlgebras.basis, StructAlg.basis_mul_basis_apply,
    StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [tensor, StructAlg.basis_apply, index, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9]

/-! The transpose `ξ_A ↦ ξ_{A^T}` on every basis element for `(n, r) = (2, 2)`. -/

example (F : Type*) [Field F] :
    schurAlgebraAntiInvolution 2 2 F (SchurAlgebras.basis 2 2 F (index 2 2 0)) = SchurAlgebras.basis 2 2 F (index 2 2 0) :=
  basisRelabel_basis _ _ (by decide) (by decide)

example (F : Type*) [Field F] :
    schurAlgebraAntiInvolution 2 2 F (SchurAlgebras.basis 2 2 F (index 2 2 1)) = SchurAlgebras.basis 2 2 F (index 2 2 3) :=
  basisRelabel_basis _ _ (by decide) (by decide)

example (F : Type*) [Field F] :
    schurAlgebraAntiInvolution 2 2 F (SchurAlgebras.basis 2 2 F (index 2 2 2)) = SchurAlgebras.basis 2 2 F (index 2 2 5) :=
  basisRelabel_basis _ _ (by decide) (by decide)

example (F : Type*) [Field F] :
    schurAlgebraAntiInvolution 2 2 F (SchurAlgebras.basis 2 2 F (index 2 2 3)) = SchurAlgebras.basis 2 2 F (index 2 2 1) :=
  basisRelabel_basis _ _ (by decide) (by decide)

example (F : Type*) [Field F] :
    schurAlgebraAntiInvolution 2 2 F (SchurAlgebras.basis 2 2 F (index 2 2 4)) = SchurAlgebras.basis 2 2 F (index 2 2 4) :=
  basisRelabel_basis _ _ (by decide) (by decide)

example (F : Type*) [Field F] :
    schurAlgebraAntiInvolution 2 2 F (SchurAlgebras.basis 2 2 F (index 2 2 5)) = SchurAlgebras.basis 2 2 F (index 2 2 2) :=
  basisRelabel_basis _ _ (by decide) (by decide)

example (F : Type*) [Field F] :
    schurAlgebraAntiInvolution 2 2 F (SchurAlgebras.basis 2 2 F (index 2 2 6)) = SchurAlgebras.basis 2 2 F (index 2 2 6) :=
  basisRelabel_basis _ _ (by decide) (by decide)

example (F : Type*) [Field F] :
    schurAlgebraAntiInvolution 2 2 F (SchurAlgebras.basis 2 2 F (index 2 2 7)) = SchurAlgebras.basis 2 2 F (index 2 2 8) :=
  basisRelabel_basis _ _ (by decide) (by decide)

example (F : Type*) [Field F] :
    schurAlgebraAntiInvolution 2 2 F (SchurAlgebras.basis 2 2 F (index 2 2 8)) = SchurAlgebras.basis 2 2 F (index 2 2 7) :=
  basisRelabel_basis _ _ (by decide) (by decide)

example (F : Type*) [Field F] :
    schurAlgebraAntiInvolution 2 2 F (SchurAlgebras.basis 2 2 F (index 2 2 9)) = SchurAlgebras.basis 2 2 F (index 2 2 9) :=
  basisRelabel_basis _ _ (by decide) (by decide)

/-- The coordinate 3 of the square for `(n, r) = (2, 1)`, the basis `E_22, E_21, E_12, E_11`. -/
example (F : Type*) [Field F] :
    schurAlgebraSquaring 2 1 F (index 2 1 3) =
      X (index 2 1 2) * X (index 2 1 1) + X (index 2 1 3) * X (index 2 1 3) := by
  have h00 : structureConstant 2 1 0 0 3 = 0 := by decide
  have h01 : structureConstant 2 1 0 1 3 = 0 := by decide
  have h02 : structureConstant 2 1 0 2 3 = 0 := by decide
  have h03 : structureConstant 2 1 0 3 3 = 0 := by decide
  have h10 : structureConstant 2 1 1 0 3 = 0 := by decide
  have h11 : structureConstant 2 1 1 1 3 = 0 := by decide
  have h12 : structureConstant 2 1 1 2 3 = 0 := by decide
  have h13 : structureConstant 2 1 1 3 3 = 0 := by decide
  have h20 : structureConstant 2 1 2 0 3 = 0 := by decide
  have h21 : structureConstant 2 1 2 1 3 = 1 := by decide
  have h22 : structureConstant 2 1 2 2 3 = 0 := by decide
  have h23 : structureConstant 2 1 2 3 3 = 0 := by decide
  have h30 : structureConstant 2 1 3 0 3 = 0 := by decide
  have h31 : structureConstant 2 1 3 1 3 = 0 := by decide
  have h32 : structureConstant 2 1 3 2 3 = 0 := by decide
  have h33 : structureConstant 2 1 3 3 3 = 1 := by decide
  simp [schurAlgebraSquaring, diagonalPolynomial, bilinearTensor, SchurAlgebras.basis,
    StructAlg.basis_mul_basis_apply, tensor, index,
    sum_fin_of_eq (show (matrices 2 1).length = 4 by decide), Fin.sum_univ_four, h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]

/-- The coordinate 1 of the square for `(n, r) = (2, 1)`, the basis `E_22, E_21, E_12, E_11`. -/
example (F : Type*) [Field F] :
    schurAlgebraSquaring 2 1 F (index 2 1 1) =
      X (index 2 1 0) * X (index 2 1 1) + X (index 2 1 1) * X (index 2 1 3) := by
  have h00 : structureConstant 2 1 0 0 1 = 0 := by decide
  have h01 : structureConstant 2 1 0 1 1 = 1 := by decide
  have h02 : structureConstant 2 1 0 2 1 = 0 := by decide
  have h03 : structureConstant 2 1 0 3 1 = 0 := by decide
  have h10 : structureConstant 2 1 1 0 1 = 0 := by decide
  have h11 : structureConstant 2 1 1 1 1 = 0 := by decide
  have h12 : structureConstant 2 1 1 2 1 = 0 := by decide
  have h13 : structureConstant 2 1 1 3 1 = 1 := by decide
  have h20 : structureConstant 2 1 2 0 1 = 0 := by decide
  have h21 : structureConstant 2 1 2 1 1 = 0 := by decide
  have h22 : structureConstant 2 1 2 2 1 = 0 := by decide
  have h23 : structureConstant 2 1 2 3 1 = 0 := by decide
  have h30 : structureConstant 2 1 3 0 1 = 0 := by decide
  have h31 : structureConstant 2 1 3 1 1 = 0 := by decide
  have h32 : structureConstant 2 1 3 2 1 = 0 := by decide
  have h33 : structureConstant 2 1 3 3 1 = 0 := by decide
  simp [schurAlgebraSquaring, diagonalPolynomial, bilinearTensor, SchurAlgebras.basis,
    StructAlg.basis_mul_basis_apply, tensor, index,
    sum_fin_of_eq (show (matrices 2 1).length = 4 by decide), Fin.sum_univ_four, h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]

/-- The coordinate 0 of the square for `(n, r) = (2, 2)`, a noncommutative case. -/
example (F : Type*) [Field F] :
    schurAlgebraSquaring 2 2 F (index 2 2 0) =
      X (index 2 2 0) * X (index 2 2 0) +
        2 * X (index 2 2 1) * X (index 2 2 3) +
        X (index 2 2 2) * X (index 2 2 5) := by
  have h0_0 : structureConstant 2 2 0 0 0 = 1 := by decide
  have h0_1 : structureConstant 2 2 0 1 0 = 0 := by decide
  have h0_2 : structureConstant 2 2 0 2 0 = 0 := by decide
  have h0_3 : structureConstant 2 2 0 3 0 = 0 := by decide
  have h0_4 : structureConstant 2 2 0 4 0 = 0 := by decide
  have h0_5 : structureConstant 2 2 0 5 0 = 0 := by decide
  have h0_6 : structureConstant 2 2 0 6 0 = 0 := by decide
  have h0_7 : structureConstant 2 2 0 7 0 = 0 := by decide
  have h0_8 : structureConstant 2 2 0 8 0 = 0 := by decide
  have h0_9 : structureConstant 2 2 0 9 0 = 0 := by decide
  have h1_0 : structureConstant 2 2 1 0 0 = 0 := by decide
  have h1_1 : structureConstant 2 2 1 1 0 = 0 := by decide
  have h1_2 : structureConstant 2 2 1 2 0 = 0 := by decide
  have h1_3 : structureConstant 2 2 1 3 0 = 2 := by decide
  have h1_4 : structureConstant 2 2 1 4 0 = 0 := by decide
  have h1_5 : structureConstant 2 2 1 5 0 = 0 := by decide
  have h1_6 : structureConstant 2 2 1 6 0 = 0 := by decide
  have h1_7 : structureConstant 2 2 1 7 0 = 0 := by decide
  have h1_8 : structureConstant 2 2 1 8 0 = 0 := by decide
  have h1_9 : structureConstant 2 2 1 9 0 = 0 := by decide
  have h2_0 : structureConstant 2 2 2 0 0 = 0 := by decide
  have h2_1 : structureConstant 2 2 2 1 0 = 0 := by decide
  have h2_2 : structureConstant 2 2 2 2 0 = 0 := by decide
  have h2_3 : structureConstant 2 2 2 3 0 = 0 := by decide
  have h2_4 : structureConstant 2 2 2 4 0 = 0 := by decide
  have h2_5 : structureConstant 2 2 2 5 0 = 1 := by decide
  have h2_6 : structureConstant 2 2 2 6 0 = 0 := by decide
  have h2_7 : structureConstant 2 2 2 7 0 = 0 := by decide
  have h2_8 : structureConstant 2 2 2 8 0 = 0 := by decide
  have h2_9 : structureConstant 2 2 2 9 0 = 0 := by decide
  have h3_0 : structureConstant 2 2 3 0 0 = 0 := by decide
  have h3_1 : structureConstant 2 2 3 1 0 = 0 := by decide
  have h3_2 : structureConstant 2 2 3 2 0 = 0 := by decide
  have h3_3 : structureConstant 2 2 3 3 0 = 0 := by decide
  have h3_4 : structureConstant 2 2 3 4 0 = 0 := by decide
  have h3_5 : structureConstant 2 2 3 5 0 = 0 := by decide
  have h3_6 : structureConstant 2 2 3 6 0 = 0 := by decide
  have h3_7 : structureConstant 2 2 3 7 0 = 0 := by decide
  have h3_8 : structureConstant 2 2 3 8 0 = 0 := by decide
  have h3_9 : structureConstant 2 2 3 9 0 = 0 := by decide
  have h4_0 : structureConstant 2 2 4 0 0 = 0 := by decide
  have h4_1 : structureConstant 2 2 4 1 0 = 0 := by decide
  have h4_2 : structureConstant 2 2 4 2 0 = 0 := by decide
  have h4_3 : structureConstant 2 2 4 3 0 = 0 := by decide
  have h4_4 : structureConstant 2 2 4 4 0 = 0 := by decide
  have h4_5 : structureConstant 2 2 4 5 0 = 0 := by decide
  have h4_6 : structureConstant 2 2 4 6 0 = 0 := by decide
  have h4_7 : structureConstant 2 2 4 7 0 = 0 := by decide
  have h4_8 : structureConstant 2 2 4 8 0 = 0 := by decide
  have h4_9 : structureConstant 2 2 4 9 0 = 0 := by decide
  have h5_0 : structureConstant 2 2 5 0 0 = 0 := by decide
  have h5_1 : structureConstant 2 2 5 1 0 = 0 := by decide
  have h5_2 : structureConstant 2 2 5 2 0 = 0 := by decide
  have h5_3 : structureConstant 2 2 5 3 0 = 0 := by decide
  have h5_4 : structureConstant 2 2 5 4 0 = 0 := by decide
  have h5_5 : structureConstant 2 2 5 5 0 = 0 := by decide
  have h5_6 : structureConstant 2 2 5 6 0 = 0 := by decide
  have h5_7 : structureConstant 2 2 5 7 0 = 0 := by decide
  have h5_8 : structureConstant 2 2 5 8 0 = 0 := by decide
  have h5_9 : structureConstant 2 2 5 9 0 = 0 := by decide
  have h6_0 : structureConstant 2 2 6 0 0 = 0 := by decide
  have h6_1 : structureConstant 2 2 6 1 0 = 0 := by decide
  have h6_2 : structureConstant 2 2 6 2 0 = 0 := by decide
  have h6_3 : structureConstant 2 2 6 3 0 = 0 := by decide
  have h6_4 : structureConstant 2 2 6 4 0 = 0 := by decide
  have h6_5 : structureConstant 2 2 6 5 0 = 0 := by decide
  have h6_6 : structureConstant 2 2 6 6 0 = 0 := by decide
  have h6_7 : structureConstant 2 2 6 7 0 = 0 := by decide
  have h6_8 : structureConstant 2 2 6 8 0 = 0 := by decide
  have h6_9 : structureConstant 2 2 6 9 0 = 0 := by decide
  have h7_0 : structureConstant 2 2 7 0 0 = 0 := by decide
  have h7_1 : structureConstant 2 2 7 1 0 = 0 := by decide
  have h7_2 : structureConstant 2 2 7 2 0 = 0 := by decide
  have h7_3 : structureConstant 2 2 7 3 0 = 0 := by decide
  have h7_4 : structureConstant 2 2 7 4 0 = 0 := by decide
  have h7_5 : structureConstant 2 2 7 5 0 = 0 := by decide
  have h7_6 : structureConstant 2 2 7 6 0 = 0 := by decide
  have h7_7 : structureConstant 2 2 7 7 0 = 0 := by decide
  have h7_8 : structureConstant 2 2 7 8 0 = 0 := by decide
  have h7_9 : structureConstant 2 2 7 9 0 = 0 := by decide
  have h8_0 : structureConstant 2 2 8 0 0 = 0 := by decide
  have h8_1 : structureConstant 2 2 8 1 0 = 0 := by decide
  have h8_2 : structureConstant 2 2 8 2 0 = 0 := by decide
  have h8_3 : structureConstant 2 2 8 3 0 = 0 := by decide
  have h8_4 : structureConstant 2 2 8 4 0 = 0 := by decide
  have h8_5 : structureConstant 2 2 8 5 0 = 0 := by decide
  have h8_6 : structureConstant 2 2 8 6 0 = 0 := by decide
  have h8_7 : structureConstant 2 2 8 7 0 = 0 := by decide
  have h8_8 : structureConstant 2 2 8 8 0 = 0 := by decide
  have h8_9 : structureConstant 2 2 8 9 0 = 0 := by decide
  have h9_0 : structureConstant 2 2 9 0 0 = 0 := by decide
  have h9_1 : structureConstant 2 2 9 1 0 = 0 := by decide
  have h9_2 : structureConstant 2 2 9 2 0 = 0 := by decide
  have h9_3 : structureConstant 2 2 9 3 0 = 0 := by decide
  have h9_4 : structureConstant 2 2 9 4 0 = 0 := by decide
  have h9_5 : structureConstant 2 2 9 5 0 = 0 := by decide
  have h9_6 : structureConstant 2 2 9 6 0 = 0 := by decide
  have h9_7 : structureConstant 2 2 9 7 0 = 0 := by decide
  have h9_8 : structureConstant 2 2 9 8 0 = 0 := by decide
  have h9_9 : structureConstant 2 2 9 9 0 = 0 := by decide
  simp [schurAlgebraSquaring, diagonalPolynomial, bilinearTensor, SchurAlgebras.basis,
    StructAlg.basis_mul_basis_apply, tensor, index,
    sum_fin_of_eq (show (matrices 2 2).length = 10 by decide), Fin.sum_univ_succ, h0_0, h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7, h0_8, h0_9, h1_0, h1_1, h1_2, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8, h1_9, h2_0, h2_1, h2_2, h2_3, h2_4, h2_5, h2_6, h2_7, h2_8, h2_9, h3_0, h3_1, h3_2, h3_3, h3_4, h3_5, h3_6, h3_7, h3_8, h3_9, h4_0, h4_1, h4_2, h4_3, h4_4, h4_5, h4_6, h4_7, h4_8, h4_9, h5_0, h5_1, h5_2, h5_3, h5_4, h5_5, h5_6, h5_7, h5_8, h5_9, h6_0, h6_1, h6_2, h6_3, h6_4, h6_5, h6_6, h6_7, h6_8, h6_9, h7_0, h7_1, h7_2, h7_3, h7_4, h7_5, h7_6, h7_7, h7_8, h7_9, h8_0, h8_1, h8_2, h8_3, h8_4, h8_5, h8_6, h8_7, h8_8, h8_9, h9_0, h9_1, h9_2, h9_3, h9_4, h9_5, h9_6, h9_7, h9_8, h9_9]
  ring

end Catalogue.Tests.SchurAlgebras
