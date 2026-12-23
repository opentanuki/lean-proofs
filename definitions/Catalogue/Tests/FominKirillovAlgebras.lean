import Catalogue.FominKirillovAlgebras
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-! Checks of the Fomin-Kirillov definitions against the records O000273, M000523, M000832,
M000833, M000834, and M000907, over `ZMod 5`. In the basis `1, a, b, c, ab, ac, ba, bc, aba, abc,
bac, abac` (indices `0, …, 11`), the letters `a, b, c` satisfy the defining relations
`a^2 = b^2 = c^2 = 0` and `ca + bc + ab = cb + ba + ac = 0`, and each basis element is the product
of the letters of its word; with the associativity proved in the module and the dimension `12`
stated in the record, this identifies the table with the presented algebra. The anti-involution and the comultiplication were computed outside Lean: the first by
multiplying the letters of each word in reverse order, the second by multiplying the factors
`y ⊗ 1 + 1 ⊗ y` in the braided tensor product `(P_1 ⊗ Q_1)(P_2 ⊗ Q_2) = P_1 σ_{Q_1}(P_2) ⊗ Q_1 Q_2`,
which the definition instead expands as a sum over the letters sent to each factor; for instance
`Δ(ab) = ab ⊗ 1 + a ⊗ b - c ⊗ a + 1 ⊗ ab`. -/

namespace Catalogue.Tests.FominKirillovAlgebras

open Catalogue OpenTanuki MvPolynomial Module HopfQuiverLocal FominKirillovAlgebras

private instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The basis vector with index `i`. -/
private def v (i : Fin 12) : FominKirillovAlgebras (ZMod 5) := fun k => if i = k then 1 else 0

private theorem basis_eq (i : Fin 12) : FominKirillovAlgebras.basis (ZMod 5) i = v i :=
  funext (StructAlg.basis_apply i)

/-- The coordinates of an element. -/
private def coords (x : FominKirillovAlgebras (ZMod 5)) : Fin 12 → ZMod 5 := x

private theorem repr_eq (x : FominKirillovAlgebras (ZMod 5)) (j : Fin 12) :
    (FominKirillovAlgebras.basis (ZMod 5)).repr x j = x j :=
  rfl

/-! The defining relations, with `a`, `b`, `c` the basis vectors `1`, `2`, `3`. -/

example : ∀ k, (v 1 * v 1) k = 0 ∧ (v 2 * v 2) k = 0 ∧ (v 3 * v 3) k = 0 := by
  decide +kernel

example : ∀ k, (v 3 * v 1) k + (v 2 * v 3) k + (v 1 * v 2) k = 0 ∧
    (v 3 * v 2) k + (v 2 * v 1) k + (v 1 * v 3) k = 0 := by
  decide +kernel

/-! Each basis element is the product of the letters of its word. -/

example : ∀ i k : Fin 12, coords (evalWord (ZMod 5) (words.getD i [])) k = if i = k then 1 else 0 := by
  simp only [evalWord, basis_eq]
  decide +kernel

/-! The anti-involution: the coordinates of `rev(b_i)`, for instance `rev(ac) = ca = -ab - bc`. -/

private def revTable : List (List ℤ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]]

example : ∀ i k, (FominKirillovAlgebras.basis (ZMod 5)).repr
    (fominKirillovAntiInvolution (ZMod 5) (FominKirillovAlgebras.basis (ZMod 5) i)) k =
      ((revTable.getD i []).getD k 0 : ZMod 5) := by
  intro i k
  rw [fominKirillovAntiInvolution, Basis.constr_basis, repr_eq]
  show coords _ k = _
  simp only [basis_eq]
  revert i k
  decide +kernel

/-! The comultiplication: the coefficient of `b_j ⊗ b_k` in `Δ(b_i)`, for the letter `a` and for the
basis elements of degree at least two whose words start with `a` or `b`. -/

private def deltaTable : List (List (List ℤ)) := [[[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]]

example : ∀ j k : Fin 12, (tensorSquareBasis (FominKirillovAlgebras.basis (ZMod 5))).repr
    (fominKirillovComultiplication (ZMod 5) (FominKirillovAlgebras.basis (ZMod 5) 1)) (finProdFinEquiv (j, k)) =
      (((deltaTable.getD 1 []).getD j []).getD k 0 : ZMod 5) := by
  intro j k
  rw [← Basis.coord_apply, fominKirillovComultiplication, Basis.constr_basis, map_list_sum, List.map_map]
  simp only [Function.comp_def, map_smul, Basis.coord_apply, tensorSquareBasis_repr_tmul, smul_eq_mul,
    repr_eq, evalWord, basis_eq]
  revert j k
  decide +kernel

example : ∀ j k : Fin 12, (tensorSquareBasis (FominKirillovAlgebras.basis (ZMod 5))).repr
    (fominKirillovComultiplication (ZMod 5) (FominKirillovAlgebras.basis (ZMod 5) 4)) (finProdFinEquiv (j, k)) =
      (((deltaTable.getD 4 []).getD j []).getD k 0 : ZMod 5) := by
  intro j k
  rw [← Basis.coord_apply, fominKirillovComultiplication, Basis.constr_basis, map_list_sum, List.map_map]
  simp only [Function.comp_def, map_smul, Basis.coord_apply, tensorSquareBasis_repr_tmul, smul_eq_mul,
    repr_eq, evalWord, basis_eq]
  revert j k
  decide +kernel

example : ∀ j k : Fin 12, (tensorSquareBasis (FominKirillovAlgebras.basis (ZMod 5))).repr
    (fominKirillovComultiplication (ZMod 5) (FominKirillovAlgebras.basis (ZMod 5) 5)) (finProdFinEquiv (j, k)) =
      (((deltaTable.getD 5 []).getD j []).getD k 0 : ZMod 5) := by
  intro j k
  rw [← Basis.coord_apply, fominKirillovComultiplication, Basis.constr_basis, map_list_sum, List.map_map]
  simp only [Function.comp_def, map_smul, Basis.coord_apply, tensorSquareBasis_repr_tmul, smul_eq_mul,
    repr_eq, evalWord, basis_eq]
  revert j k
  decide +kernel

example : ∀ j k : Fin 12, (tensorSquareBasis (FominKirillovAlgebras.basis (ZMod 5))).repr
    (fominKirillovComultiplication (ZMod 5) (FominKirillovAlgebras.basis (ZMod 5) 8)) (finProdFinEquiv (j, k)) =
      (((deltaTable.getD 8 []).getD j []).getD k 0 : ZMod 5) := by
  intro j k
  rw [← Basis.coord_apply, fominKirillovComultiplication, Basis.constr_basis, map_list_sum, List.map_map]
  simp only [Function.comp_def, map_smul, Basis.coord_apply, tensorSquareBasis_repr_tmul, smul_eq_mul,
    repr_eq, evalWord, basis_eq]
  revert j k
  decide +kernel

example : ∀ j k : Fin 12, (tensorSquareBasis (FominKirillovAlgebras.basis (ZMod 5))).repr
    (fominKirillovComultiplication (ZMod 5) (FominKirillovAlgebras.basis (ZMod 5) 9)) (finProdFinEquiv (j, k)) =
      (((deltaTable.getD 9 []).getD j []).getD k 0 : ZMod 5) := by
  intro j k
  rw [← Basis.coord_apply, fominKirillovComultiplication, Basis.constr_basis, map_list_sum, List.map_map]
  simp only [Function.comp_def, map_smul, Basis.coord_apply, tensorSquareBasis_repr_tmul, smul_eq_mul,
    repr_eq, evalWord, basis_eq]
  revert j k
  decide +kernel

example : ∀ j k : Fin 12, (tensorSquareBasis (FominKirillovAlgebras.basis (ZMod 5))).repr
    (fominKirillovComultiplication (ZMod 5) (FominKirillovAlgebras.basis (ZMod 5) 10)) (finProdFinEquiv (j, k)) =
      (((deltaTable.getD 10 []).getD j []).getD k 0 : ZMod 5) := by
  intro j k
  rw [← Basis.coord_apply, fominKirillovComultiplication, Basis.constr_basis, map_list_sum, List.map_map]
  simp only [Function.comp_def, map_smul, Basis.coord_apply, tensorSquareBasis_repr_tmul, smul_eq_mul,
    repr_eq, evalWord, basis_eq]
  revert j k
  decide +kernel

example : ∀ j k : Fin 12, (tensorSquareBasis (FominKirillovAlgebras.basis (ZMod 5))).repr
    (fominKirillovComultiplication (ZMod 5) (FominKirillovAlgebras.basis (ZMod 5) 11)) (finProdFinEquiv (j, k)) =
      (((deltaTable.getD 11 []).getD j []).getD k 0 : ZMod 5) := by
  intro j k
  rw [← Basis.coord_apply, fominKirillovComultiplication, Basis.constr_basis, map_list_sum, List.map_map]
  simp only [Function.comp_def, map_smul, Basis.coord_apply, tensorSquareBasis_repr_tmul, smul_eq_mul,
    repr_eq, evalWord, basis_eq]
  revert j k
  decide +kernel

/-! The commutator `[c, a] = ca - ac = -ab - ac - bc`, from the relation `ca + bc + ab = 0`. -/

example : ∀ k, coords (fominKirillovCommutator (ZMod 5) (v 3) (v 1)) k =
    if k = 4 ∨ k = 5 ∨ k = 7 then -1 else 0 := by
  intro k
  rw [fominKirillovCommutator, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.mul_apply',
    LinearMap.flip_apply, LinearMap.mul_apply']
  revert k
  decide +kernel

/-! Squaring: `(a + b + c)^2 = 0` by the relations, and `(a + b)^2 = ab + ba`. -/

example : ∀ o, MvPolynomial.eval (![0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ZMod 5)
    (fominKirillovSquaring (ZMod 5) o) = 0 := by
  intro o
  rw [fominKirillovSquaring, FominKirillovAlgebras.basis,
    eval_diagonalPolynomial_structAlg (T := FominKirillovAlgebras.tensor (ZMod 5))
      (![0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ZMod 5)]
  revert o
  decide +kernel

example : ∀ o, MvPolynomial.eval (![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ZMod 5)
    (fominKirillovSquaring (ZMod 5) o) = if o = 4 ∨ o = 6 then 1 else 0 := by
  intro o
  rw [fominKirillovSquaring, FominKirillovAlgebras.basis,
    eval_diagonalPolynomial_structAlg (T := FominKirillovAlgebras.tensor (ZMod 5))
      (![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ZMod 5)]
  revert o
  decide +kernel

end Catalogue.Tests.FominKirillovAlgebras
