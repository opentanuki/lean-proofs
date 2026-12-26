import Catalogue.SpecialUnitaryGroupSu2
import Catalogue.Su2LieAlgebra
import Circuits.Support.General
import Catalogue.Quaternions
import Circuits.Support.Hypercomplex

/-! The SU(2) adjoint action and the quaternion sandwich product agree up to signed permutations of
the coordinates. Each map is evaluated by a theorem that gives its coordinates as explicit
polynomials in the input coordinates, and the theorems `coords_…` compare these polynomials, which
for maps that agree only in characteristic `2` differ by multiples of `2`. -/

namespace SpecialUnitaryGroupSu2.R013469

section

open Circuits Catalogue MvPolynomial

/-- The straight-line program_M002827 of the circuit over `R`. The inputs `a0`, `a1`, `a2`, and `a3`
are the entries of `q`, and `b0`, `b1`, and `b2` are those of `x`. Each further `let` is one line of
the circuit file, and the result lists the outputs `o0`, `o1`, and `o2`. -/
def program_M002827 (R : Type*) [CommRing R] (q : Fin 4 → R) (x : Fin 3 → R) : Fin 3 → R :=
  let a0 := q 0
  let a1 := q 1
  let a2 := q 2
  let a3 := q 3
  let b0 := x 0
  let b1 := x 1
  let b2 := x 2
  let m_a0_a0 := a0 * a0
  let m_a0_a0_b0 := m_a0_a0 * b0
  let m_a0_a1 := a0 * a1
  let m_a0_a1_b1 := m_a0_a1 * b1
  let m_a0_a2 := a0 * a2
  let m_a0_a2_b2 := m_a0_a2 * b2
  let m_a1_a1 := a1 * a1
  let m_a1_a1_b0 := m_a1_a1 * b0
  let m_a1_a3 := a1 * a3
  let m_a1_a3_b2 := m_a1_a3 * b2
  let m_a2_a2 := a2 * a2
  let m_a2_a2_b0 := m_a2_a2 * b0
  let m_a2_a3 := a2 * a3
  let m_a2_a3_b1 := m_a2_a3 * b1
  let m_a3_a3 := a3 * a3
  let m_a3_a3_b0 := m_a3_a3 * b0
  let o0 := m_a0_a0_b0 + 2 * m_a0_a1_b1 + 2 * m_a0_a2_b2 - m_a1_a1_b0 - 2 * m_a1_a3_b2 -
      m_a2_a2_b0 + 2 * m_a2_a3_b1 + m_a3_a3_b0
  let m_a0_a0_b1 := m_a0_a0 * b1
  let m_a0_a1_b0 := m_a0_a1 * b0
  let m_a0_a3 := a0 * a3
  let m_a0_a3_b2 := m_a0_a3 * b2
  let m_a1_a1_b1 := m_a1_a1 * b1
  let m_a1_a2 := a1 * a2
  let m_a1_a2_b2 := m_a1_a2 * b2
  let m_a2_a2_b1 := m_a2_a2 * b1
  let m_a2_a3_b0 := m_a2_a3 * b0
  let m_a3_a3_b1 := m_a3_a3 * b1
  let o1 := m_a0_a0_b1 - 2 * m_a0_a1_b0 - 2 * m_a0_a3_b2 - m_a1_a1_b1 - 2 * m_a1_a2_b2 +
      m_a2_a2_b1 + 2 * m_a2_a3_b0 - m_a3_a3_b1
  let m_a0_a0_b2 := m_a0_a0 * b2
  let m_a0_a2_b0 := m_a0_a2 * b0
  let m_a0_a3_b1 := m_a0_a3 * b1
  let m_a1_a1_b2 := m_a1_a1 * b2
  let m_a1_a2_b1 := m_a1_a2 * b1
  let m_a1_a3_b0 := m_a1_a3 * b0
  let m_a2_a2_b2 := m_a2_a2 * b2
  let m_a3_a3_b2 := m_a3_a3 * b2
  let o2 := m_a0_a0_b2 - 2 * m_a0_a2_b0 + 2 * m_a0_a3_b1 + m_a1_a1_b2 - 2 * m_a1_a2_b1 -
      2 * m_a1_a3_b0 - m_a2_a2_b2 - m_a3_a3_b2
  ![o0, o1, o2]

-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `simp` closes each output whose coordinate it evaluates to the program_M002827's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
-- `decide` evaluates the conditions in the structure constants of the map at numerals
/-- Let `R` be a commutative ring, and let `q` in `Fin 4 → R` be the coordinates of an element of
`SpecialUnitaryGroupSu2`, and let `x` in `Fin 3 → R` be the coordinates of an element of
`Su2LieAlgebra R` in the basis `u_1, u_2, u_3`. Then output `k` of `program_M002827 R q x` is the
polynomial `su2AdjointAction R k` evaluated at the coordinates of `q` followed by those of `x`. -/
theorem correct_M002827 (R : Type*) [CommRing R] (q : Fin 4 → R) (x : Fin 3 → R) (k : Fin 3) :
    program_M002827 R q x k = eval ![q 0, q 1, q 2, q 3, x 0, x 1, x 2] (su2AdjointAction R k) := by
  simp only [program_M002827]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [su2AdjointAction, SpecialUnitaryGroupSu2,
    SpecialUnitaryGroupSu2.point, Su2LieAlgebra.basis, Su2LieAlgebra.pauliMatrix,
    OpenTanuki.vecOfMatrix, finProdFinEquiv_symm_apply, eval_diagonalPolynomial_sum,
    LinearMap.mul_apply', LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.compr₂_apply,
    LinearMap.restrictScalars_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Hypercomplex.associatorMap_apply, Hypercomplex.quaternionMap,
    Hypercomplex.structAlgLinear_apply, Hypercomplex.diagonalMap_repr,
    Hypercomplex.diagonalMap_structAlg_apply, map_sub, map_add, map_neg, Finsupp.coe_sub,
    Finsupp.coe_add, Finsupp.coe_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, StructAlg.sub_apply,
    StructAlg.add_apply, StructAlg.neg_apply, basisAddition, repr_mul_eq_structureTensor,
    Module.Basis.repr_sum_self]
  all_goals conv_rhs => simp +decide [Fin.divNat, Fin.modNat, Fin.sum_univ_succ, diagonalPolynomial,
    OpenTanuki.bilinearTensor, Fin.castAdd, Fin.natAdd, Even.neg_one_pow, Odd.neg_one_pow, map_sum,
    map_smul, Module.Basis.constr_basis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    StructAlg.basis_apply, StructAlg.smul_apply, LinearMap.mk₂_apply, tensorBilin_apply,
    OpenTanuki.Tensor.eval, Fin.prod_univ_succ, Module.Basis.constr_apply, Module.Basis.repr_self,
    Finsupp.single_apply, Finsupp.smul_apply, Finsupp.coe_finsetSum, cross_apply,
    SpecialUnitaryGroupSu2, SpecialUnitaryGroupSu2.point, Su2LieAlgebra.basis,
    Su2LieAlgebra.pauliMatrix, So3LieAlgebra.tensor, OpenTanuki.vecOfMatrix,
    finProdFinEquiv_symm_apply, eval_diagonalPolynomial_sum, LinearMap.mul_apply',
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.flip_apply,
    LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.restrictScalars_apply,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Hypercomplex.associatorMap_apply, Hypercomplex.quaternionMap,
    Hypercomplex.structAlgLinear_apply, Hypercomplex.diagonalMap_repr,
    Hypercomplex.diagonalMap_structAlg_apply, map_sub, map_add, map_neg, Finsupp.coe_sub,
    Finsupp.coe_add, Finsupp.coe_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, StructAlg.sub_apply,
    StructAlg.add_apply, StructAlg.neg_apply, basisAddition, repr_mul_eq_structureTensor,
    Module.Basis.repr_sum_self]
  all_goals ring

end

section

open Circuits Catalogue MvPolynomial

/-- The straight-line program_M000036 of the circuit over `R`. The inputs `a0`, `a1`, `a2`, and `a3`
are the entries of `q`, and `b0`, `b1`, and `b2` are those of `v`. Each further `let` is one line of
the circuit file, and the result lists the outputs `o0`, `o1`, and `o2`. -/
def program_M000036 (R : Type*) [CommRing R] (q : Fin 4 → R) (v : Fin 3 → R) : Fin 3 → R :=
  let a0 := q 0
  let a1 := q 1
  let a2 := q 2
  let a3 := q 3
  let b0 := v 0
  let b1 := v 1
  let b2 := v 2
  let m_a0_a0 := a0 * a0
  let m_a0_a0_b0 := m_a0_a0 * b0
  let m_a0_a2 := a0 * a2
  let m_a0_a2_b2 := m_a0_a2 * b2
  let m_a0_a3 := a0 * a3
  let m_a0_a3_b1 := m_a0_a3 * b1
  let m_a1_a1 := a1 * a1
  let m_a1_a1_b0 := m_a1_a1 * b0
  let m_a1_a2 := a1 * a2
  let m_a1_a2_b1 := m_a1_a2 * b1
  let m_a1_a3 := a1 * a3
  let m_a1_a3_b2 := m_a1_a3 * b2
  let m_a2_a2 := a2 * a2
  let m_a2_a2_b0 := m_a2_a2 * b0
  let m_a3_a3 := a3 * a3
  let m_a3_a3_b0 := m_a3_a3 * b0
  let o0 := m_a0_a0_b0 + 2 * m_a0_a2_b2 - 2 * m_a0_a3_b1 + m_a1_a1_b0 + 2 * m_a1_a2_b1 +
      2 * m_a1_a3_b2 - m_a2_a2_b0 - m_a3_a3_b0
  let m_a0_a0_b1 := m_a0_a0 * b1
  let m_a0_a1 := a0 * a1
  let m_a0_a1_b2 := m_a0_a1 * b2
  let m_a0_a3_b0 := m_a0_a3 * b0
  let m_a1_a1_b1 := m_a1_a1 * b1
  let m_a1_a2_b0 := m_a1_a2 * b0
  let m_a2_a2_b1 := m_a2_a2 * b1
  let m_a2_a3 := a2 * a3
  let m_a2_a3_b2 := m_a2_a3 * b2
  let m_a3_a3_b1 := m_a3_a3 * b1
  let o1 := m_a0_a0_b1 - 2 * m_a0_a1_b2 + 2 * m_a0_a3_b0 - m_a1_a1_b1 + 2 * m_a1_a2_b0 +
      m_a2_a2_b1 + 2 * m_a2_a3_b2 - m_a3_a3_b1
  let m_a0_a0_b2 := m_a0_a0 * b2
  let m_a0_a1_b1 := m_a0_a1 * b1
  let m_a0_a2_b0 := m_a0_a2 * b0
  let m_a1_a1_b2 := m_a1_a1 * b2
  let m_a1_a3_b0 := m_a1_a3 * b0
  let m_a2_a2_b2 := m_a2_a2 * b2
  let m_a2_a3_b1 := m_a2_a3 * b1
  let m_a3_a3_b2 := m_a3_a3 * b2
  let o2 := m_a0_a0_b2 + 2 * m_a0_a1_b1 - 2 * m_a0_a2_b0 - m_a1_a1_b2 + 2 * m_a1_a3_b0 -
      m_a2_a2_b2 + 2 * m_a2_a3_b1 + m_a3_a3_b2
  ![o0, o1, o2]

-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `simp` closes each output whose coordinate it evaluates to the program_M000036's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Let `R` be a commutative ring, and let `q` in `Fin 4 → R` be the coordinates of an element of
`Quaternions R` in the basis `1, i, j, k`, and let `v` in `Fin 3 → R` be coordinates in the basis
`i, j, k`. Then output `k` of `program_M000036 R q v` is the polynomial
`quaternionSandwichProduct R k` evaluated at the coordinates of `q` followed by those of `v`. -/
theorem correct_M000036 (R : Type*) [CommRing R] (q : Fin 4 → R) (v : Fin 3 → R) (k : Fin 3) :
    program_M000036 R q v k = eval ![q 0, q 1, q 2, q 3, v 0, v 1, v 2] (quaternionSandwichProduct R k) := by
  simp only [program_M000036]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [quaternionSandwichProduct, Quaternions.imPart,
    quaternionConjugation, OpenTanuki.vecOfMatrix, finProdFinEquiv_symm_apply,
    eval_diagonalPolynomial_sum, LinearMap.mul_apply', LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.compr₂_apply,
    LinearMap.restrictScalars_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Hypercomplex.associatorMap_apply, Hypercomplex.quaternionMap,
    Hypercomplex.structAlgLinear_apply, Hypercomplex.diagonalMap_repr,
    Hypercomplex.diagonalMap_structAlg_apply, map_sub, map_add, map_neg, Finsupp.coe_sub,
    Finsupp.coe_add, Finsupp.coe_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, StructAlg.sub_apply,
    StructAlg.add_apply, StructAlg.neg_apply, basisAddition, quaternion_sum_smul_basis,
    quaternion_repr]
  all_goals conv_rhs => simp [Fin.divNat, Fin.modNat, Fin.sum_univ_succ, diagonalPolynomial,
    OpenTanuki.bilinearTensor, Fin.castAdd, Fin.natAdd, OpenTanuki.vecOfMatrix,
    finProdFinEquiv_symm_apply, eval_diagonalPolynomial_sum, LinearMap.mul_apply',
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.flip_apply,
    LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.restrictScalars_apply,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Hypercomplex.associatorMap_apply, Hypercomplex.quaternionMap,
    Hypercomplex.structAlgLinear_apply, Hypercomplex.diagonalMap_repr,
    Hypercomplex.diagonalMap_structAlg_apply, map_sub, map_add, map_neg, Finsupp.coe_sub,
    Finsupp.coe_add, Finsupp.coe_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, StructAlg.sub_apply,
    StructAlg.add_apply, StructAlg.neg_apply, basisAddition, quaternion_sum_smul_basis,
    quaternion_repr]
  all_goals ring

end

section

open Catalogue MvPolynomial

-- one list of simp arguments serves every output, and the certificates of some outputs are not needed
-- when `simp` closes them
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Let `R` be a commutative ring. Then the quaternion sandwich product at the inputs moved by a
signed permutation of their coordinates has the coordinates of the SU(2) adjoint action, permuted
and with signs changed in the same way. -/
theorem coords_D07 (R : Type*) [CommRing R] (q : Fin 4 → R) (x : Fin 3 → R) (k : Fin 3) :
    eval ![q 0, q 1, q 2, q 3, ![-x 2, x 1, x 0] 0, ![-x 2, x 1, x 0] 1, ![-x 2, x 1, x 0] 2] (quaternionSandwichProduct R k) =
      ![-(eval ![q 0, q 1, q 2, q 3, x 0, x 1, x 2] (su2AdjointAction R 2)), eval ![q 0, q 1, q 2, q 3, x 0, x 1, x 2] (su2AdjointAction R 1), eval ![q 0, q 1, q 2, q 3, x 0, x 1, x 2] (su2AdjointAction R 0)] k := by
  rw [← correct_M000036 R q ![-x 2, x 1, x 0] k]
  have hA : ∀ j, eval ![q 0, q 1, q 2, q 3, x 0, x 1, x 2] (su2AdjointAction R j) = program_M002827 R q x j := fun j => (correct_M002827 R q x j).symm
  simp only [hA]
  simp only [program_M002827, program_M000036]
  all_goals fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals ring

/-- Let `R` be a commutative ring. Then the quaternion sandwich product at the inputs moved by a
signed permutation of their coordinates has the coordinates of the SU(2) adjoint action, permuted
and with signs changed in the same way. -/
theorem main (R : Type*) [CommRing R] (q : Fin 4 → R) (x : Fin 3 → R) (k : Fin 3) :
    eval ![q 0, q 1, q 2, q 3, ![-x 2, x 1, x 0] 0, ![-x 2, x 1, x 0] 1, ![-x 2, x 1, x 0] 2] (quaternionSandwichProduct R k) =
      ![-(eval ![q 0, q 1, q 2, q 3, x 0, x 1, x 2] (su2AdjointAction R 2)), eval ![q 0, q 1, q 2, q 3, x 0, x 1, x 2] (su2AdjointAction R 1), eval ![q 0, q 1, q 2, q 3, x 0, x 1, x 2] (su2AdjointAction R 0)] k :=
  coords_D07 R q x k

end

end SpecialUnitaryGroupSu2.R013469
