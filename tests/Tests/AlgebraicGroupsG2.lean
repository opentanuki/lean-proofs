import OpenTanuki.AlgebraicGroups.G2

/-! Tests of `G₂` and of the derivations of the octonions against values computed independently in
Python with the doubling formula `(a, b)(c, d) = (ac - d̄b, da + bc̄)` and with Zorn's product
(`code/g2_derivations.py`, `code/g2_automorphisms.py`): the signed permutation fixing
`e_0, …, e_3` with `e_4 ↦ e_5 ↦ -e_4` and `e_6 ↦ e_7 ↦ -e_6` is an automorphism of the octonions,
the sign change of `e_1` alone is not, the matrix with entries `∓1` at `(2, 5), (3, 4), (4, 3),
(5, 2)` is a derivation, the identity is not, and the derivations of the octonions and of the
split octonions have dimension `14` over `ℚ`. -/

namespace Tests.AlgebraicGroupsG2

open OpenTanuki OpenTanuki.AlgebraicGroups Catalogue Matrix

/-- A signed permutation matrix fixing the quaternion subalgebra spanned by `e_0, …, e_3`. -/
def gMat : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 0, 0, 1, 0]

/-- The signed permutation `gMat` as an invertible matrix, with inverse its transpose. -/
def g : GL (Fin 8) ℤ := ⟨gMat, gMatᵀ, by decide, by decide⟩

theorem g_mem : g ∈ (G2.{0, 0} ℤ).points ℤ :=
  MatrixAlgGroup.mem_tensorAut_points.mpr ((isTensorHom_iff _ _).mpr (by decide +kernel))

/-- The sign change of `e_1`. -/
def h : GL (Fin 8) ℤ :=
  ⟨Matrix.diagonal ![1, -1, 1, 1, 1, 1, 1, 1], Matrix.diagonal ![1, -1, 1, 1, 1, 1, 1, 1],
    by decide, by decide⟩

theorem h_not_mem : h ∉ (G2.{0, 0} ℤ).points ℤ := by
  intro hh
  have := (isTensorHom_iff _ _).mp (MatrixAlgGroup.mem_tensorAut_points.mp hh) 1 2 3
  revert this
  decide +kernel

/-- A derivation of the octonions, the first of the basis computed in Python. -/
def D : Matrix (Fin 8) (Fin 8) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, -1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0]

theorem D_mem : D ∈ tensorDerivations (Tensor.cayleyDickson ℚ 3) :=
  (isTensorDerivation_iff _ _).mpr (by decide +kernel)

theorem one_not_mem : (1 : Matrix (Fin 8) (Fin 8) ℚ) ∉ tensorDerivations (Tensor.cayleyDickson ℚ 3) := by
  rw [mem_tensorDerivations, isTensorDerivation_iff]
  intro hh
  have := hh 0 0 0
  revert this
  decide +kernel

theorem finrank_rat : Module.finrank ℚ (tensorDerivations (Tensor.cayleyDickson ℚ 3)) = 14 :=
  finrank_tensorDerivations_octonions ℚ two_ne_zero

theorem finrank_split_rat :
    Module.finrank ℚ (tensorDerivations (SplitOctonions.tensor ℚ)) = 14 :=
  finrank_tensorDerivations_splitOctonions ℚ

end Tests.AlgebraicGroupsG2
