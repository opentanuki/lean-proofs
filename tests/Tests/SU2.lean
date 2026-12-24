import OpenTanuki.RepresentationTheory.ClebschGordan

/-! Checks of the binary-form model of SU(2) against values computed independently by
differentiating monomials (`indep_values.py` in the agent's scratch directory). -/

namespace OpenTanuki.Tests.SU2

open OpenTanuki OpenTanuki.RepresentationTheory MvPolynomial LieAlgebra.SpecialLinear

/-- The matrix of `e = x∂_y` on cubic binary forms in the basis `y³, xy², x²y, x³`. -/
example : SU2Rep.eMatrix 3 = !![0, 0, 0, 0; 3, 0, 0, 0; 0, 2, 0, 0; 0, 0, 1, 0] := by
  decide

/-- The matrix of `f = y∂_x` on cubic binary forms. -/
example : SU2Rep.fMatrix 3 = !![0, 1, 0, 0; 0, 0, 2, 0; 0, 0, 0, 3; 0, 0, 0, 0] := by
  decide

/-- The matrix of `h = x∂_x - y∂_y` on cubic binary forms. -/
example : SU2Rep.hMatrix 3 = !![-3, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 3] := by
  decide

/-- The sl₂ matrices in the monomial basis are the integer matrices above, over `ℚ`. -/
example : LieMatrixRep.ofLieModule (L := sl (Fin 2) ℚ) (SU2Rep.monomialBasis ℚ 3) (Sl2.e ℚ) =
    (!![0, 0, 0, 0; 3, 0, 0, 0; 0, 2, 0, 0; 0, 0, 1, 0] : Matrix (Fin 4) (Fin 4) ℤ).map
      (Int.cast : ℤ → ℚ) := by
  rw [SU2Rep.ofLieModule_e]
  congr 1
  decide

/-- The second basis vector of cubic forms is `x y²`. -/
example : (SU2Rep.monomialBasis ℚ 3 1 : MvPolynomial (Fin 2) ℚ) = X 0 * X 1 ^ 2 := by
  rw [SU2Rep.monomialBasis_apply, SU2Rep.monomialForm_eq]
  norm_num

/-- The tensor of the first transvectant of two quadratic forms. -/
example : SU2Rep.su2Tensor 1 2 2 = fun i j o =>
    ([0, 0, 0, -2, 0, 0, 0, -4, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 4, 0, 0, 0, 2, 0, 0, 0] :
      List ℚ).getD ((i.val * 3 + j.val) * 3 + o.val) 0 := by
  decide +kernel

/-- Binary forms of degree four are an irreducible sl₂ module over `ℚ`. -/
example : LieModule.IsIrreducible ℚ (sl (Fin 2) ℚ) (SU2Rep ℚ 4) := inferInstance

/-- The space of binary forms of degree five has dimension six. -/
example : Module.finrank ℚ (SU2Rep ℚ 5) = 6 := SU2Rep.finrank_eq ℚ 5

/-- Admissibility of degrees is the triangle condition with an even sum. -/
example : SU2Rep.Admissible 3 4 5 ∧ ¬ SU2Rep.Admissible 3 4 6 ∧ ¬ SU2Rep.Admissible 1 1 3 := by
  decide

/-- A subspace of complex binary forms invariant under `SU(2)` is an sl₂ submodule. -/
example {n : ℕ} (W : Submodule ℂ (SU2Rep ℂ n))
    (hW : ∀ g : Matrix.specialUnitaryGroup (Fin 2) ℂ, ∀ v ∈ W, SU2Rep.representation ℂ n g v ∈ W)
    (A : sl (Fin 2) ℂ) {v : SU2Rep ℂ n} (hv : v ∈ W) : ⁅A, v⁆ ∈ W :=
  SU2Rep.lie_mem_of_forall_representation_mem Complex.I_mul_I (by simp) W hW A hv

/-- The Cayley numerator of the rotation generator `[[0, 1], [-1, 0]]` (determinant one) at `t = 1`
is `-2` times the generator. -/
example : SU2Rep.cayleyNum (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) 1 = !![0, -2; 2, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SU2Rep.cayleyNum, Matrix.det_fin_two]

end OpenTanuki.Tests.SU2
