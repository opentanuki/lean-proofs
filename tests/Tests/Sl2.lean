import OpenTanuki.RepresentationTheory.Sl2TensorProduct
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Kernel checks of the highest-weight matrices and a tensor product decomposition over ℚ. -/

open OpenTanuki.RepresentationTheory.Sl2 LieAlgebra.SpecialLinear
open scoped DirectSum Matrix TensorProduct

example : highestWeight ℤ 2 (e ℤ) = !![0, 2, 0; 0, 0, 1; 0, 0, 0] := by decide +kernel

example : highestWeight ℤ 2 (f ℤ) = !![0, 0, 0; 1, 0, 0; 0, 2, 0] := by decide +kernel

example : highestWeight ℤ 2 (h ℤ) = !![2, 0, 0; 0, 0, 0; 0, 0, -2] := by decide +kernel

example : Nonempty (V ℚ 2 ⊗[ℚ] V ℚ 3 ≃ₗ⁅ℚ, sl (Fin 2) ℚ⁆
    ⨁ k : Fin 3, V ℚ (5 - 2 * k.val)) := tensor_equiv ℚ 2 3
