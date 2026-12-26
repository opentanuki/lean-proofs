import Catalogue.Quaternions
import Circuits.Support.Hypercomplex
import Catalogue.CayleyDicksonAlgebras
import Circuits.Support.General

/-! Quaternion multiplication and Cayley-Dickson multiplication for `n = 2` are the same map. Each
map is evaluated by a theorem that gives its coordinates as explicit polynomials in the input
coordinates, and the theorems `coords_…` compare these polynomials, which for maps that agree only
in characteristic `2` differ by multiples of `2`. -/

namespace CayleyDicksonAlgebras.R013445

section

open Circuits Catalogue

/-- The straight-line program_M000001 of the circuit over `R`. The inputs `a0`, `a1`, `a2`, and `a3`
are the entries of `x`, and `b0`, `b1`, `b2`, and `b3` are those of `y`. Each further `let` is one
line of the circuit file, and the result lists the outputs `o0`, `o1`, `o2`, and `o3`. -/
def program_M000001 (R : Type*) [CommRing R] (x y : Fin 4 → R) : Fin 4 → R :=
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
  let o0 := m_a0_b0 - m_a1_b1 - m_a2_b2 - m_a3_b3
  let m_a0_b1 := a0 * b1
  let m_a1_b0 := a1 * b0
  let m_a2_b3 := a2 * b3
  let m_a3_b2 := a3 * b2
  let o1 := m_a0_b1 + m_a1_b0 + m_a2_b3 - m_a3_b2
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

-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `simp` closes each output whose coordinate it evaluates to the program_M000001's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Let `R` be a commutative ring, and let `x` and `y` in `Fin 4 → R` be the coordinates of two
elements of `Quaternions R` in the basis `1, i, j, k`. Then output `k` of `program_M000001 R x y` is
coordinate `k` of the value of `quaternionMultiplication R` at these inputs, in the basis
`1, i, j, k`. -/
theorem correct_M000001 (R : Type*) [CommRing R] (x y : Fin 4 → R) (k : Fin 4) :
    program_M000001 R x y k = (Quaternions.basis R).repr
      (quaternionMultiplication R
        (∑ i, x i • Quaternions.basis R i)
        (∑ i, y i • Quaternions.basis R i)) k := by
  simp only [program_M000001]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [quaternionMultiplication, OpenTanuki.vecOfMatrix,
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

open Circuits Catalogue MvPolynomial

/-- The straight-line program_M000013_n2 of the circuit over `R`. The inputs `a0`, `a1`, `a2`, and
`a3` are the entries of `x`, and `b0`, `b1`, `b2`, and `b3` are those of `y`. Each further `let` is
one line of the circuit file, and the result lists the outputs `o0`, `o1`, `o2`, and `o3`. -/
def program_M000013_n2 (R : Type*) [CommRing R] (x y : Fin 4 → R) : Fin 4 → R :=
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
  let o0 := m_a0_b0 - m_a1_b1 - m_a2_b2 - m_a3_b3
  let m_a0_b1 := a0 * b1
  let m_a1_b0 := a1 * b0
  let m_a2_b3 := a2 * b3
  let m_a3_b2 := a3 * b2
  let o1 := m_a0_b1 + m_a1_b0 + m_a2_b3 - m_a3_b2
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
-- `simp` closes each output whose coordinate it evaluates to the program_M000013_n2's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
-- `decide` evaluates the conditions in the structure constants of the map at numerals
/-- Let `R` be a commutative ring, and let `x` and `y` in `Fin 4 → R` be the coordinates of two
elements of `CayleyDicksonAlgebras 2 R` in the basis `CayleyDicksonAlgebras.basis 2 R`. Then output
`k` of `program_M000013_n2 R x y` is coordinate `k` of the value of
`cayleyDicksonMultiplication 2 R` at these inputs, in the basis `CayleyDicksonAlgebras.basis 2 R`.
-/
theorem correct_M000013_n2 (R : Type*) [CommRing R] (x y : Fin 4 → R) (k : Fin 4) :
    program_M000013_n2 R x y k = (CayleyDicksonAlgebras.basis 2 R).repr
      (cayleyDicksonMultiplication 2 R
        (∑ i, x i • CayleyDicksonAlgebras.basis 2 R i)
        (∑ i, y i • CayleyDicksonAlgebras.basis 2 R i)) k := by
  simp only [program_M000013_n2]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [cayleyDicksonMultiplication, CayleyDicksonAlgebras.basis,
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
    Matrix.of_apply, Matrix.det_fin_two, Matrix.det_fin_three, CayleyDicksonAlgebras.basis,
    OpenTanuki.Tensor.cayleyDickson, OpenTanuki.cdSign, OpenTanuki.vecOfMatrix,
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
/-- Let `R` be a commutative ring. Then quaternion multiplication and Cayley-Dickson multiplication
for `n = 2` give values with the same coordinates at inputs with the same coordinates. -/
theorem coords_D01 (R : Type*) [CommRing R] (x y : Fin 4 → R) (k : Fin 4) :
    (Quaternions.basis R).repr (quaternionMultiplication R (∑ i, x i • Quaternions.basis R i) (∑ i, y i • Quaternions.basis R i)) k =
      (CayleyDicksonAlgebras.basis 2 R).repr (cayleyDicksonMultiplication 2 R (∑ i, x i • CayleyDicksonAlgebras.basis 2 R i) (∑ i, y i • CayleyDicksonAlgebras.basis 2 R i)) k := by
  rw [← correct_M000001 R x y k, ← correct_M000013_n2 R x y k]
  simp only [program_M000001, program_M000013_n2]
  all_goals fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals ring

/-- Let `R` be a commutative ring. Then quaternion multiplication and Cayley-Dickson multiplication
for `n = 2` give values with the same coordinates at inputs with the same coordinates. -/
theorem main (R : Type*) [CommRing R] (x y : Fin 4 → R) (k : Fin 4) :
    (Quaternions.basis R).repr (quaternionMultiplication R (∑ i, x i • Quaternions.basis R i) (∑ i, y i • Quaternions.basis R i)) k =
      (CayleyDicksonAlgebras.basis 2 R).repr (cayleyDicksonMultiplication 2 R (∑ i, x i • CayleyDicksonAlgebras.basis 2 R i) (∑ i, y i • CayleyDicksonAlgebras.basis 2 R i)) k :=
  coords_D01 R x y k

end

end CayleyDicksonAlgebras.R013445
