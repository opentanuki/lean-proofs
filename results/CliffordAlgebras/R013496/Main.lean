import Catalogue.SplitQuaternions
import Circuits.Support.General
import Catalogue.CliffordAlgebras

/-! Split-quaternion multiplication and the Clifford product for `p = q = 1` agree up to signed
permutations of the coordinates. Each map is evaluated by a theorem that gives its coordinates as
explicit polynomials in the input coordinates, and the theorems `coords_…` compare these
polynomials, which for maps that agree only in characteristic `2` differ by multiples of `2`. -/

namespace CliffordAlgebras.R013496

section

open Circuits Catalogue MvPolynomial

/-- The straight-line program_M001045 of the circuit over `R`. The inputs `a0`, `a1`, `a2`, and `a3`
are the entries of `x`, and `b0`, `b1`, `b2`, and `b3` are those of `y`. Each further `let` is one
line of the circuit file, and the result lists the outputs `o0`, `o1`, `o2`, and `o3`. -/
def program_M001045 (R : Type*) [CommRing R] (x y : Fin 4 → R) : Fin 4 → R :=
  let a0 := x 0
  let a1 := x 1
  let a2 := x 2
  let a3 := x 3
  let b0 := y 0
  let b1 := y 1
  let b2 := y 2
  let b3 := y 3
  let m_a0_b0 := a0 * b0
  let m_a1_b1 := a1 * b1
  let m_a2_b2 := a2 * b2
  let m_a3_b3 := a3 * b3
  let o0 := m_a0_b0 - m_a1_b1 + m_a2_b2 + m_a3_b3
  let m_a0_b1 := a0 * b1
  let m_a1_b0 := a1 * b0
  let m_a2_b3 := a2 * b3
  let m_a3_b2 := a3 * b2
  let o1 := m_a0_b1 + m_a1_b0 - m_a2_b3 + m_a3_b2
  let m_a0_b2 := a0 * b2
  let m_a1_b3 := a1 * b3
  let m_a2_b0 := a2 * b0
  let m_a3_b1 := a3 * b1
  let o2 := m_a0_b2 - m_a1_b3 + m_a2_b0 + m_a3_b1
  let m_a0_b3 := a0 * b3
  let m_a1_b2 := a1 * b2
  let m_a2_b1 := a2 * b1
  let m_a3_b0 := a3 * b0
  let o3 := m_a0_b3 + m_a1_b2 - m_a2_b1 + m_a3_b0
  ![o0, o1, o2, o3]

-- the evaluation of the map's structure constants takes many steps
set_option maxHeartbeats 2000000 in
-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `simp` closes each output whose coordinate it evaluates to the program_M001045's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
-- `decide` evaluates the conditions in the structure constants of the map at numerals
/-- Let `R` be a commutative ring, and let `x` and `y` in `Fin 4 → R` be the coordinates of two
elements of `SplitQuaternions R` in the basis `1, i, j, k`. Then output `k` of
`program_M001045 R x y` is coordinate `k` of the value of `splitQuaternionMultiplication R` at these
inputs, in the basis `SplitQuaternions.basis R`. -/
theorem correct_M001045 (R : Type*) [CommRing R] (x y : Fin 4 → R) (k : Fin 4) :
    program_M001045 R x y k = (SplitQuaternions.basis R).repr
      (splitQuaternionMultiplication R
        (∑ i, x i • SplitQuaternions.basis R i)
        (∑ i, y i • SplitQuaternions.basis R i)) k := by
  simp only [program_M001045]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [splitQuaternionMultiplication, SplitQuaternions.basis,
    OpenTanuki.vecOfMatrix, finProdFinEquiv_symm_apply, eval_diagonalPolynomial_sum,
    LinearMap.mul_apply', LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.compr₂_apply,
    LinearMap.restrictScalars_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Hypercomplex.associatorMap_apply, Hypercomplex.quaternionMap,
    Hypercomplex.structAlgLinear_apply, Hypercomplex.diagonalMap_repr,
    Hypercomplex.diagonalMap_structAlg_apply, map_sub, map_add, map_neg, Finsupp.coe_sub,
    Finsupp.coe_add, Finsupp.coe_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, StructAlg.sub_apply,
    StructAlg.add_apply, StructAlg.neg_apply, basisAddition, quaternionAlgebra_sum_smul_basis,
    quaternionAlgebra_repr]
  all_goals conv_rhs => simp +decide [Fin.divNat, Fin.modNat, Fin.sum_univ_succ, diagonalPolynomial,
    OpenTanuki.bilinearTensor, Fin.castAdd, Fin.natAdd, Even.neg_one_pow, Odd.neg_one_pow, map_sum,
    map_smul, Module.Basis.constr_basis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    StructAlg.basis_apply, StructAlg.smul_apply, LinearMap.mk₂_apply, tensorBilin_apply,
    OpenTanuki.Tensor.eval, Fin.prod_univ_succ, Module.Basis.constr_apply_fintype,
    Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.smul_apply,
    Finsupp.coe_finsetSum, cross_apply, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Matrix.of_apply, Matrix.det_fin_two, Matrix.det_fin_three, SplitQuaternions.basis,
    OpenTanuki.vecOfMatrix, finProdFinEquiv_symm_apply, eval_diagonalPolynomial_sum,
    LinearMap.mul_apply', LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.compr₂_apply,
    LinearMap.restrictScalars_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Hypercomplex.associatorMap_apply, Hypercomplex.quaternionMap,
    Hypercomplex.structAlgLinear_apply, Hypercomplex.diagonalMap_repr,
    Hypercomplex.diagonalMap_structAlg_apply, map_sub, map_add, map_neg, Finsupp.coe_sub,
    Finsupp.coe_add, Finsupp.coe_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, StructAlg.sub_apply,
    StructAlg.add_apply, StructAlg.neg_apply, basisAddition, quaternionAlgebra_sum_smul_basis,
    quaternionAlgebra_repr]
  all_goals ring

end

section

open Circuits Catalogue MvPolynomial

/-- The straight-line program_M000327_p1_q1 of the circuit over `R`. The inputs `a0`, `a1`, `a2`,
and `a3` are the entries of `x`, and `b0`, `b1`, `b2`, and `b3` are those of `y`. Each further `let`
is one line of the circuit file, and the result lists the outputs `o0`, `o1`, `o2`, and `o3`. -/
def program_M000327_p1_q1 (R : Type*) [CommRing R] (x y : Fin 4 → R) : Fin 4 → R :=
  ![x 0 * y 0 + x 1 * y 1 + -(x 2 * y 2) + x 3 * y 3, x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + -(x 3 * y 2), x 0 * y 2 + x 1 * y 3 + x 2 * y 0 + -(x 3 * y 1), x 0 * y 3 + x 1 * y 2 + -(x 2 * y 1) + x 3 * y 0]

-- the evaluation of the map's structure constants takes many steps
set_option maxHeartbeats 2000000 in
-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `simp` closes each output whose coordinate it evaluates to the program_M000327_p1_q1's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
-- `decide` evaluates the conditions in the structure constants of the map at numerals
/-- Let `R` be a commutative ring, and let `x` and `y` in `Fin 4 → R` be the coordinates of two
elements of `CliffordAlgebras 1 1 R` in the basis `CliffordAlgebras.basis 1 1 R`. Then output `k` of
`program_M000327_p1_q1 R x y` is coordinate `k` of the value of `cliffordProduct 1 1 R` at these
inputs, in the basis `CliffordAlgebras.basis 1 1 R`. -/
theorem correct_M000327_p1_q1 (R : Type*) [CommRing R] (x y : Fin 4 → R) (k : Fin 4) :
    program_M000327_p1_q1 R x y k = (CliffordAlgebras.basis 1 1 R).repr
      (cliffordProduct 1 1 R
        (∑ i, x i • CliffordAlgebras.basis 1 1 R i)
        (∑ i, y i • CliffordAlgebras.basis 1 1 R i)) k := by
  simp only [program_M000327_p1_q1]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [cliffordProduct, CliffordAlgebras.basis, CliffordAlgebras.sign,
    OpenTanuki.vecOfMatrix, finProdFinEquiv_symm_apply, eval_diagonalPolynomial_sum,
    LinearMap.mul_apply', LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.compr₂_apply,
    LinearMap.restrictScalars_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Hypercomplex.associatorMap_apply, Hypercomplex.quaternionMap,
    Hypercomplex.structAlgLinear_apply, Hypercomplex.diagonalMap_repr,
    Hypercomplex.diagonalMap_structAlg_apply, map_sub, map_add, map_neg, Finsupp.coe_sub,
    Finsupp.coe_add, Finsupp.coe_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, StructAlg.sub_apply,
    StructAlg.add_apply, StructAlg.neg_apply, basisAddition, structAlg_sum_smul_basis,
    StructAlg.basis_repr, StructAlg.mul_apply, structAlg_equivFun_symm_apply_apply]
  all_goals conv_rhs => simp +decide [Fin.divNat, Fin.modNat, Fin.sum_univ_succ, diagonalPolynomial,
    OpenTanuki.bilinearTensor, Fin.castAdd, Fin.natAdd, Even.neg_one_pow, Odd.neg_one_pow, map_sum,
    map_smul, Module.Basis.constr_basis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    StructAlg.basis_apply, StructAlg.smul_apply, LinearMap.mk₂_apply, tensorBilin_apply,
    OpenTanuki.Tensor.eval, Fin.prod_univ_succ, Module.Basis.constr_apply_fintype,
    Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.smul_apply,
    Finsupp.coe_finsetSum, cross_apply, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Matrix.of_apply, Matrix.det_fin_two, Matrix.det_fin_three, CliffordAlgebras.basis,
    CliffordAlgebras.tensor, CliffordAlgebras.sign, OpenTanuki.vecOfMatrix,
    finProdFinEquiv_symm_apply, eval_diagonalPolynomial_sum, LinearMap.mul_apply',
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.flip_apply,
    LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.restrictScalars_apply,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Hypercomplex.associatorMap_apply, Hypercomplex.quaternionMap,
    Hypercomplex.structAlgLinear_apply, Hypercomplex.diagonalMap_repr,
    Hypercomplex.diagonalMap_structAlg_apply, map_sub, map_add, map_neg, Finsupp.coe_sub,
    Finsupp.coe_add, Finsupp.coe_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, StructAlg.sub_apply,
    StructAlg.add_apply, StructAlg.neg_apply, basisAddition, structAlg_sum_smul_basis,
    StructAlg.basis_repr, StructAlg.mul_apply, structAlg_equivFun_symm_apply_apply]
  all_goals ring

end

section

open Catalogue MvPolynomial

-- one list of simp arguments serves every output, and the certificates of some outputs are not needed
-- when `simp` closes them
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Let `R` be a commutative ring. Then the Clifford product for `p = q = 1` at the inputs moved by
a signed permutation of their coordinates has the coordinates of split-quaternion multiplication,
permuted and with signs changed in the same way. -/
theorem coords_F01 (R : Type*) [CommRing R] (x y : Fin 4 → R) (k : Fin 4) :
    (CliffordAlgebras.basis 1 1 R).repr (cliffordProduct 1 1 R (∑ i, ![x 0, x 2, x 1, -x 3] i • CliffordAlgebras.basis 1 1 R i) (∑ i, ![y 0, y 2, y 1, -y 3] i • CliffordAlgebras.basis 1 1 R i)) k =
      ![(SplitQuaternions.basis R).repr (splitQuaternionMultiplication R (∑ i, x i • SplitQuaternions.basis R i) (∑ i, y i • SplitQuaternions.basis R i)) 0, (SplitQuaternions.basis R).repr (splitQuaternionMultiplication R (∑ i, x i • SplitQuaternions.basis R i) (∑ i, y i • SplitQuaternions.basis R i)) 2, (SplitQuaternions.basis R).repr (splitQuaternionMultiplication R (∑ i, x i • SplitQuaternions.basis R i) (∑ i, y i • SplitQuaternions.basis R i)) 1, -((SplitQuaternions.basis R).repr (splitQuaternionMultiplication R (∑ i, x i • SplitQuaternions.basis R i) (∑ i, y i • SplitQuaternions.basis R i)) 3)] k := by
  rw [← correct_M000327_p1_q1 R ![x 0, x 2, x 1, -x 3] ![y 0, y 2, y 1, -y 3] k]
  have hA : ∀ j, (SplitQuaternions.basis R).repr (splitQuaternionMultiplication R (∑ i, x i • SplitQuaternions.basis R i) (∑ i, y i • SplitQuaternions.basis R i)) j = program_M001045 R x y j := fun j => (correct_M001045 R x y j).symm
  simp only [hA]
  simp only [program_M001045, program_M000327_p1_q1]
  all_goals fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals ring

/-- Let `R` be a commutative ring. Then the Clifford product for `p = q = 1` at the inputs moved by
a signed permutation of their coordinates has the coordinates of split-quaternion multiplication,
permuted and with signs changed in the same way. -/
theorem main (R : Type*) [CommRing R] (x y : Fin 4 → R) (k : Fin 4) :
    (CliffordAlgebras.basis 1 1 R).repr (cliffordProduct 1 1 R (∑ i, ![x 0, x 2, x 1, -x 3] i • CliffordAlgebras.basis 1 1 R i) (∑ i, ![y 0, y 2, y 1, -y 3] i • CliffordAlgebras.basis 1 1 R i)) k =
      ![(SplitQuaternions.basis R).repr (splitQuaternionMultiplication R (∑ i, x i • SplitQuaternions.basis R i) (∑ i, y i • SplitQuaternions.basis R i)) 0, (SplitQuaternions.basis R).repr (splitQuaternionMultiplication R (∑ i, x i • SplitQuaternions.basis R i) (∑ i, y i • SplitQuaternions.basis R i)) 2, (SplitQuaternions.basis R).repr (splitQuaternionMultiplication R (∑ i, x i • SplitQuaternions.basis R i) (∑ i, y i • SplitQuaternions.basis R i)) 1, -((SplitQuaternions.basis R).repr (splitQuaternionMultiplication R (∑ i, x i • SplitQuaternions.basis R i) (∑ i, y i • SplitQuaternions.basis R i)) 3)] k :=
  coords_F01 R x y k

end

end CliffordAlgebras.R013496
