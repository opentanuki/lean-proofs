import Catalogue.SplitQuaternions
import Circuits.Support.General
import Catalogue.CliffordAlgebras
import Catalogue.Maps.CliffordSquaredNorm
import Catalogue.Quaternions
import Circuits.Support.Hypercomplex

/-! The split-quaternion norm and the Clifford squared norm for `p = 0` and `q = 2` agree up to
signed permutations of the coordinates. Over every commutative ring of characteristic `2`, the
split-quaternion norm and the quaternion squared norm are the same map. Each map is evaluated by a
theorem that gives its coordinates as explicit polynomials in the input coordinates, and the
theorems `coords_…` compare these polynomials, which for maps that agree only in characteristic `2`
differ by multiples of `2`. -/

namespace Quaternions.R013492

section

open Circuits Catalogue MvPolynomial

/-- The straight-line program_M001048 of the circuit over `R`. The inputs `a0`, `a1`, `a2`, and `a3`
are the entries of `q`. Each further `let` is one line of the circuit file, and the result lists the
outputs `o0`. -/
def program_M001048 (R : Type*) [CommRing R] (q : Fin 4 → R) : Fin 1 → R :=
  let a0 := q 0
  let a1 := q 1
  let a2 := q 2
  let a3 := q 3
  let m_a0_a0 := a0 * a0
  let m_a1_a1 := a1 * a1
  let m_a2_a2 := a2 * a2
  let m_a3_a3 := a3 * a3
  let o0 := m_a0_a0 + m_a1_a1 - m_a2_a2 - m_a3_a3
  ![o0]

-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `simp` closes each output whose coordinate it evaluates to the program_M001048's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
-- `decide` evaluates the conditions in the structure constants of the map at numerals
/-- Let `R` be a commutative ring, and let `q` in `Fin 4 → R` be the coordinates of an element of
`SplitQuaternions R` in the basis `1, i, j, k`. Then output `k` of `program_M001048 R q` is the
polynomial `splitQuaternionNorm R k` evaluated at `q`. -/
theorem correct_M001048 (R : Type*) [CommRing R] (q : Fin 4 → R) (k : Fin 1) :
    program_M001048 R q k = eval q (splitQuaternionNorm R k) := by
  simp only [program_M001048]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [splitQuaternionNorm, SplitQuaternions.basis,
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
    SplitQuaternions.basis, OpenTanuki.vecOfMatrix, finProdFinEquiv_symm_apply,
    eval_diagonalPolynomial_sum, LinearMap.mul_apply', LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.compr₂_apply,
    LinearMap.restrictScalars_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Hypercomplex.associatorMap_apply, Hypercomplex.quaternionMap,
    Hypercomplex.structAlgLinear_apply, Hypercomplex.diagonalMap_repr,
    Hypercomplex.diagonalMap_structAlg_apply, map_sub, map_add, map_neg, Finsupp.coe_sub,
    Finsupp.coe_add, Finsupp.coe_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, StructAlg.sub_apply,
    StructAlg.add_apply, StructAlg.neg_apply, basisAddition, repr_mul_eq_structureTensor,
    Module.Basis.repr_sum_self]
  all_goals ring

end

section

open Circuits Catalogue MvPolynomial

/-- The straight-line program_M001604_p0_q2 of the circuit over `R`. The inputs `a0`, `a1`, `a2`,
and `a3` are the entries of `x`. Each further `let` is one line of the circuit file, and the result
lists the outputs `o0`. -/
def program_M001604_p0_q2 (R : Type*) [CommRing R] (x : Fin 4 → R) : Fin 1 → R :=
  let a0 := x 0
  let a1 := x 1
  let a2 := x 2
  let a3 := x 3
  let m_a0_a0 := a0 * a0
  let m_a1_a1 := a1 * a1
  let m_a2_a2 := a2 * a2
  let m_a3_a3 := a3 * a3
  let o0 := m_a0_a0 - m_a1_a1 - m_a2_a2 + m_a3_a3
  ![o0]

-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `simp` closes each output whose coordinate it evaluates to the program_M001604_p0_q2's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
-- `decide` evaluates the conditions in the structure constants of the map at numerals
/-- Let `R` be a commutative ring, and let `x` in `Fin 4 → R` be the coordinates of an element of
`CliffordAlgebras 0 2 R` in the basis `CliffordAlgebras.basis R`. Then output `k` of
`program_M001604_p0_q2 R x` is the polynomial `cliffordSquaredNorm 0 2 R k` evaluated at `x`. -/
theorem correct_M001604_p0_q2 (R : Type*) [CommRing R] (x : Fin 4 → R) (k : Fin 1) :
    program_M001604_p0_q2 R x k = eval x (cliffordSquaredNorm 0 2 R k) := by
  simp only [program_M001604_p0_q2]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [cliffordSquaredNorm, CliffordAlgebras.basis,
    CliffordAlgebras.sign, OpenTanuki.vecOfMatrix, finProdFinEquiv_symm_apply,
    eval_diagonalPolynomial_sum, LinearMap.mul_apply', LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.compr₂_apply,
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
    CliffordAlgebras.basis, CliffordAlgebras.tensor, CliffordAlgebras.sign, OpenTanuki.vecOfMatrix,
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

/-- The straight-line program_M000006 of the circuit over `R`. The inputs `a0`, `a1`, `a2`, and `a3`
are the entries of `x`. Each further `let` is one line of the circuit file, and the result lists the
outputs `o0`. -/
def program_M000006 (R : Type*) [CommRing R] (x : Fin 4 → R) : Fin 1 → R :=
  let a0 := x 0
  let a1 := x 1
  let a2 := x 2
  let a3 := x 3
  let m_a0_a0 := a0 * a0
  let m_a1_a1 := a1 * a1
  let m_a2_a2 := a2 * a2
  let m_a3_a3 := a3 * a3
  let o0 := m_a0_a0 + m_a1_a1 + m_a2_a2 + m_a3_a3
  ![o0]

-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `simp` closes each output whose coordinate it evaluates to the program_M000006's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Let `R` be a commutative ring, and let `x` in `Fin 4 → R` be the coordinates of an element of
`Quaternions R` in the basis `1, i, j, k`. Then output `k` of `program_M000006 R x` is the
polynomial `quaternionNorm R k` evaluated at `x`. -/
theorem correct_M000006 (R : Type*) [CommRing R] (x : Fin 4 → R) (k : Fin 1) :
    program_M000006 R x k = eval x (quaternionNorm R k) := by
  simp only [program_M000006]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [quaternionNorm, OpenTanuki.vecOfMatrix,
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
/-- Let `R` be a commutative ring. Then the Clifford squared norm for `p = 0` and `q = 2` at the
inputs moved by a signed permutation of their coordinates has the coordinates of the
split-quaternion norm, permuted and with signs changed in the same way. -/
theorem coords_D08 (R : Type*) [CommRing R] (q : Fin 4 → R) (k : Fin 1) :
    eval ![q 0, q 2, q 3, q 1] (cliffordSquaredNorm 0 2 R k) =
      eval q (splitQuaternionNorm R 0) := by
  rw [← correct_M001604_p0_q2 R ![q 0, q 2, q 3, q 1] k]
  have hA : ∀ j, eval q (splitQuaternionNorm R j) = program_M001048 R q j := fun j => (correct_M001048 R q j).symm
  simp only [hA]
  simp only [program_M001048, program_M001604_p0_q2]
  all_goals fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals ring

-- one list of simp arguments serves every output, and the certificates of some outputs are not needed
-- when `simp` closes them
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Let `R` be a commutative ring of characteristic `2`. Then the split-quaternion norm and the
quaternion squared norm give values with the same coordinates at inputs with the same coordinates.
-/
theorem coords_E15 (R : Type*) [CommRing R] [CharP R 2] (q : Fin 4 → R) (k : Fin 1) :
    eval q (splitQuaternionNorm R k) =
      eval q (quaternionNorm R k) := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  rw [← correct_M001048 R q k, ← correct_M000006 R q k]
  simp only [program_M001048, program_M000006]
  all_goals fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals first | linear_combination ((-1) * (q 2 * q 2) + (-1) * (q 3 * q 3)) * h2

/-- Let `R` be a commutative ring of characteristic `2`. Then the split-quaternion norm and the
quaternion squared norm give values with the same coordinates at inputs with the same coordinates.
-/
theorem main (R : Type*) [CommRing R] [CharP R 2] (q : Fin 4 → R) (k : Fin 1) :
    eval q (splitQuaternionNorm R k) =
      eval q (quaternionNorm R k) :=
  coords_E15 R q k

end

end Quaternions.R013492
