import OpenTanuki.RepresentationTheory.ClebschGordan

/-! Checks of the harmonic-polynomial model of SO(3) against values computed independently by
differentiating polynomials (`indep_values.py` and `check_rotx_formula.py` in the agent's scratch
directory). -/

namespace OpenTanuki.Tests.SO3

open OpenTanuki OpenTanuki.RepresentationTheory MvPolynomial LieAlgebra.Orthogonal

/-- The matrix of rotations about the `x`-axis on harmonic quadratics in the basis
`2xy, yz, z² - (x² + y²)/2, xz, x² - y²`. -/
example : SO3Rep.rotXMatrix 2 = !![0, 0, 0, -1/2, 0; 0, 0, -3, 0, -2; 0, 1, 0, 0, 0;
    2, 0, 0, 0, 0; 0, 1/2, 0, 0, 0] := by
  decide +kernel

/-- The matrix of rotations about the `z`-axis on harmonic quadratics. -/
example : SO3Rep.rotZMatrix 2 = !![0, 0, 0, 0, 2; 0, 0, 0, 1, 0; 0, 0, 0, 0, 0;
    0, -1, 0, 0, 0; -2, 0, 0, 0, 0] := by
  decide +kernel

/-- The zonal solid harmonic of degree two is `z² - (x² + y²)/2`. -/
example : solidHarmonic (K := ℚ) 2 ⟨2, by decide⟩ =
    X 2 ^ 2 - C (1 / 2) * (X 0 ^ 2 + X 1 ^ 2) := by
  simp only [solidHarmonic, cosHarmonic, zonalPoly, Finset.sum_range_succ, zsSubst_monomial,
    map_add, Finset.range_zero, Finset.sum_empty]
  norm_num [zonalCoeff]
  ring

/-- The sine-type solid harmonic of degree two and order two is `2xy`. -/
example : solidHarmonic (K := ℚ) 2 ⟨0, by decide⟩ = 2 * X 0 * X 1 := by
  simp only [solidHarmonic, sinHarmonic, sinPoly_succ, cosPoly_succ, sinPoly_zero, cosPoly_zero]
  norm_num [zonalPoly_zero]
  ring

/-- The space of harmonic polynomials of degree three has dimension seven. -/
example : Module.finrank ℚ (SO3Rep ℚ 3) = 7 := SO3Rep.finrank_eq ℚ 3

/-- Harmonic quadratics form an irreducible so(3) module over `ℂ`. -/
example : LieModule.IsIrreducible ℂ (so (Fin 3) ℂ) (SO3Rep ℂ 2) :=
  SO3Rep.isIrreducible Complex.I Complex.I_mul_I 2

/-- The cross-product bracket basis of so(3). -/
example : ⁅SO3Rep.soX ℚ, SO3Rep.soY ℚ⁆ = SO3Rep.soZ ℚ := SO3Rep.lie_soX_soY ℚ

/-- A subspace of harmonic polynomials over `ℚ` invariant under `SO(3)(ℚ)` is an so(3)
submodule. -/
example {l : ℕ} (W : Submodule ℚ (SO3Rep ℚ l))
    (hW : ∀ g : Matrix.specialOrthogonalGroup (Fin 3) ℚ, ∀ v ∈ W, representation ℚ l g v ∈ W)
    (A : so (Fin 3) ℚ) {v : SO3Rep ℚ l} (hv : v ∈ W) : ⁅A, v⁆ ∈ W :=
  SO3Rep.lie_mem_of_forall_representation_mem W hW A hv

/-- The Cayley numerator of the rotation generator about the `z`-axis at `t = 1` is twice the
rotation by a right angle: `2·1 - 2 rotZ + 2 rotZ²`. -/
example : SO3Rep.cayleyNum (rotZ ℚ) 1 = !![0, 2, 0; -2, 0, 0; 0, 0, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SO3Rep.cayleyNum, rotZ] <;> norm_num

end OpenTanuki.Tests.SO3
