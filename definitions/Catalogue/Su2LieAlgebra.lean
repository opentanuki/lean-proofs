import Catalogue.So3LieAlgebra
import Catalogue.Support.CliffordLie
import Mathlib.Analysis.Complex.Basic

/-! The Lie algebra `su(2)` and its bracket: O000322 (Lie algebra su(2)) and M001113 (Lie bracket
of su(2)).

The Lie algebra `su(2)` is given by its structure constants in the basis `u_1, u_2, u_3`, the
Levi-Civita symbol `ε_abc` of `Catalogue.So3LieAlgebra`, so that `[u_a, u_b] = ∑ c, ε_abc u_c` and
the bracket in coordinates is the cross product; it is therefore the same algebra as `so(3)`, with
its Lie algebra structure. The record takes the real numbers as base field; the structure constants
are integers and the definition is given over every field, agreeing with the record over `ℝ`. Over
`ℝ` the matrices `u_a = -(i/2) σ_a`, with `σ_a` the Pauli matrices, satisfy these relations
(`Su2LieAlgebra.pauli_commutator`), so that `u_a ↦ -(i/2) σ_a` carries these brackets to
commutators of matrices; the linear independence of these matrices is not proved here. -/

namespace Catalogue

open OpenTanuki Module

/-- The Lie algebra `su(2)` over a field `F`: the free `F`-module with basis `u_1, u_2, u_3` and
bracket `[u_a, u_b] := ∑ c, ε_abc u_c`, the product of this type. -/
abbrev Su2LieAlgebra (F : Type*) [Field F] : Type _ :=
  StructAlg F (So3LieAlgebra.tensor F)

/-- The basis `u_1, u_2, u_3` of `su(2)`. -/
noncomputable def Su2LieAlgebra.basis (F : Type*) [Field F] : Basis (Fin 3) F (Su2LieAlgebra F) :=
  StructAlg.basis

/-- `su(2)` is a Lie ring whose bracket is its product. -/
instance Su2LieAlgebra.instLieRing (F : Type*) [Field F] : LieRing (Su2LieAlgebra F) :=
  So3LieAlgebra.instLieRing F

/-- `su(2)` is a Lie algebra over `F`. -/
instance Su2LieAlgebra.instLieAlgebra (F : Type*) [Field F] : LieAlgebra F (Su2LieAlgebra F) :=
  So3LieAlgebra.instLieAlgebra F

/-- The bracket of `su(2)`, the bilinear map with
`[x, y] = (x_2 y_3 - x_3 y_2) u_1 + (x_3 y_1 - x_1 y_3) u_2 + (x_1 y_2 - x_2 y_1) u_3`. -/
noncomputable def su2LieBracket (F : Type*) [Field F] :
    Su2LieAlgebra F →ₗ[F] Su2LieAlgebra F →ₗ[F] Su2LieAlgebra F :=
  LinearMap.mul F (Su2LieAlgebra F)

/-- The bracket map of `su(2)` is the Lie bracket. -/
theorem su2LieBracket_apply {F : Type*} [Field F] (x y : Su2LieAlgebra F) :
    su2LieBracket F x y = ⁅x, y⁆ :=
  rfl

/-- The matrices `u_a := -(i/2) σ_a`, where `σ_1, σ_2, σ_3` are the Pauli matrices. -/
noncomputable def Su2LieAlgebra.pauliMatrix (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-(Complex.I / 2)) • ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]] a

/-- Over `ℝ`, the matrices `u_a = -(i/2) σ_a` satisfy `[u_a, u_b] = ∑ c, ε_abc u_c`. -/
theorem Su2LieAlgebra.pauli_commutator (a b : Fin 3) :
    ∑ c, So3LieAlgebra.tensor ℝ a b c • Su2LieAlgebra.pauliMatrix c =
      Su2LieAlgebra.pauliMatrix a * Su2LieAlgebra.pauliMatrix b -
        Su2LieAlgebra.pauliMatrix b * Su2LieAlgebra.pauliMatrix a := by
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [Su2LieAlgebra.pauliMatrix, So3LieAlgebra.tensor,
      Complex.ext_iff] <;> ring

end Catalogue
