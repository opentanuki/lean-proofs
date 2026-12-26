import Catalogue.Biquaternions
import Circuits.Support.Hypercomplex
import Catalogue.CliffordAlgebras
import Circuits.Support.General

/-! Biquaternion squaring and Clifford squaring for `p = 3` and `q = 0` agree up to signed
permutations of the coordinates. Each map is evaluated by a theorem that gives its coordinates as
explicit polynomials in the input coordinates, and the theorems `coords_…` compare these
polynomials, which for maps that agree only in characteristic `2` differ by multiples of `2`. -/

namespace CliffordAlgebras.R013522

section

open Circuits Catalogue MvPolynomial

/-- The straight-line program_M001051 of the circuit over `R`. The inputs `a0`, ..., `a7` are the
entries of `q`. Each further `let` is one line of the circuit file, and the result lists the outputs
`o0`, ..., `o7`. -/
def program_M001051 (R : Type*) [CommRing R] (q : Fin 8 → R) : Fin 8 → R :=
  let a0 := q 0
  let a1 := q 1
  let a2 := q 2
  let a3 := q 3
  let a4 := q 4
  let a5 := q 5
  let a6 := q 6
  let a7 := q 7
  let m_a0_a0 := a0 * a0
  let m_a1_a1 := a1 * a1
  let m_a2_a2 := a2 * a2
  let m_a3_a3 := a3 * a3
  let m_a4_a4 := a4 * a4
  let m_a5_a5 := a5 * a5
  let m_a6_a6 := a6 * a6
  let m_a7_a7 := a7 * a7
  let o0 := m_a0_a0 - m_a1_a1 - m_a2_a2 - m_a3_a3 - m_a4_a4 + m_a5_a5 + m_a6_a6 + m_a7_a7
  let m_a0_a1 := a0 * a1
  let m_a4_a5 := a4 * a5
  let o1 := 2 * m_a0_a1 - 2 * m_a4_a5
  let m_a0_a2 := a0 * a2
  let m_a4_a6 := a4 * a6
  let o2 := 2 * m_a0_a2 - 2 * m_a4_a6
  let m_a0_a3 := a0 * a3
  let m_a4_a7 := a4 * a7
  let o3 := 2 * m_a0_a3 - 2 * m_a4_a7
  let m_a0_a4 := a0 * a4
  let m_a1_a5 := a1 * a5
  let m_a2_a6 := a2 * a6
  let m_a3_a7 := a3 * a7
  let o4 := 2 * m_a0_a4 - 2 * m_a1_a5 - 2 * m_a2_a6 - 2 * m_a3_a7
  let m_a0_a5 := a0 * a5
  let m_a1_a4 := a1 * a4
  let o5 := 2 * m_a0_a5 + 2 * m_a1_a4
  let m_a0_a6 := a0 * a6
  let m_a2_a4 := a2 * a4
  let o6 := 2 * m_a0_a6 + 2 * m_a2_a4
  let m_a0_a7 := a0 * a7
  let m_a3_a4 := a3 * a4
  let o7 := 2 * m_a0_a7 + 2 * m_a3_a4
  ![o0, o1, o2, o3, o4, o5, o6, o7]

-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `simp` closes each output whose coordinate it evaluates to the program_M001051's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Let `R` be a commutative ring, and let `q` in `Fin 8 → R` be the coordinates of an element of
`Biquaternions R` in the basis `1, i, ..., hk`. Then output `k` of `program_M001051 R q` is the
polynomial `biquaternionSquaring R k` evaluated at `q`. -/
theorem correct_M001051 (R : Type*) [CommRing R] (q : Fin 8 → R) (k : Fin 8) :
    program_M001051 R q k = eval q (biquaternionSquaring R k) := by
  simp only [program_M001051]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [biquaternionSquaring, OpenTanuki.vecOfMatrix,
    finProdFinEquiv_symm_apply, eval_diagonalPolynomial_sum, LinearMap.mul_apply',
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.flip_apply,
    LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.restrictScalars_apply,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Hypercomplex.associatorMap_apply, Hypercomplex.quaternionMap,
    Hypercomplex.structAlgLinear_apply, Hypercomplex.diagonalMap_repr,
    Hypercomplex.diagonalMap_structAlg_apply, map_sub, map_add, map_neg, Finsupp.coe_sub,
    Finsupp.coe_add, Finsupp.coe_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, StructAlg.sub_apply,
    StructAlg.add_apply, StructAlg.neg_apply, basisAddition, biquaternion_sum_smul_basis,
    biquaternion_repr]
  all_goals conv_rhs => simp [Fin.divNat, Fin.modNat, Fin.sum_univ_succ, diagonalPolynomial,
    OpenTanuki.bilinearTensor, Fin.castAdd, Fin.natAdd, complexOf_mul, complexOf_add, complexOf_sub,
    complexOf_neg, complex_repr, complexConjugation_complexOf, OpenTanuki.vecOfMatrix,
    finProdFinEquiv_symm_apply, eval_diagonalPolynomial_sum, LinearMap.mul_apply',
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.flip_apply,
    LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.restrictScalars_apply,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Hypercomplex.associatorMap_apply, Hypercomplex.quaternionMap,
    Hypercomplex.structAlgLinear_apply, Hypercomplex.diagonalMap_repr,
    Hypercomplex.diagonalMap_structAlg_apply, map_sub, map_add, map_neg, Finsupp.coe_sub,
    Finsupp.coe_add, Finsupp.coe_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, StructAlg.sub_apply,
    StructAlg.add_apply, StructAlg.neg_apply, basisAddition, biquaternion_sum_smul_basis,
    biquaternion_repr]
  all_goals ring

end

section

open Circuits Catalogue MvPolynomial

/-- The straight-line program_M000691_p3_q0 of the circuit over `R`. The inputs `a0`, ..., `a7` are
the entries of `x`. Each further `let` is one line of the circuit file, and the result lists the
outputs `o0`, ..., `o7`. -/
def program_M000691_p3_q0 (R : Type*) [CommRing R] (x : Fin 8 → R) : Fin 8 → R :=
  ![x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + -(x 3 * x 3) + x 4 * x 4 + -(x 5 * x 5) + -(x 6 * x 6) + -(x 7 * x 7), 2 * x 0 * x 1 + -2 * x 6 * x 7, 2 * x 0 * x 2 + 2 * x 5 * x 7, 2 * x 0 * x 3 + 2 * x 4 * x 7, 2 * x 0 * x 4 + -2 * x 3 * x 7, 2 * x 0 * x 5 + -2 * x 2 * x 7, 2 * x 0 * x 6 + 2 * x 1 * x 7, 2 * x 0 * x 7 + 2 * x 1 * x 6 + -2 * x 2 * x 5 + 2 * x 3 * x 4]

-- the evaluation of the map's structure constants takes many steps
set_option maxHeartbeats 2000000 in
-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `simp` closes each output whose coordinate it evaluates to the program_M000691_p3_q0's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
-- `decide` evaluates the conditions in the structure constants of the map at numerals
/-- Let `R` be a commutative ring, and let `x` in `Fin 8 → R` be the coordinates of an element of
`CliffordAlgebras 3 0 R` in the basis `CliffordAlgebras.basis R`. Then output `k` of
`program_M000691_p3_q0 R x` is the polynomial `cliffordSquaring 3 0 R k` evaluated at `x`. -/
theorem correct_M000691_p3_q0 (R : Type*) [CommRing R] (x : Fin 8 → R) (k : Fin 8) :
    program_M000691_p3_q0 R x k = eval x (cliffordSquaring 3 0 R k) := by
  simp only [program_M000691_p3_q0]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [cliffordSquaring, CliffordAlgebras.basis, CliffordAlgebras.sign,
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
/-- Let `R` be a commutative ring. Then Clifford squaring for `p = 3` and `q = 0` at the inputs
moved by a signed permutation of their coordinates has the coordinates of biquaternion squaring,
permuted and with signs changed in the same way. -/
theorem coords_F04 (R : Type*) [CommRing R] (q : Fin 8 → R) (k : Fin 8) :
    eval ![q 0, q 5, q 6, -q 3, q 7, q 2, -q 1, q 4] (cliffordSquaring 3 0 R k) =
      ![eval q (biquaternionSquaring R 0), eval q (biquaternionSquaring R 5), eval q (biquaternionSquaring R 6), -(eval q (biquaternionSquaring R 3)), eval q (biquaternionSquaring R 7), eval q (biquaternionSquaring R 2), -(eval q (biquaternionSquaring R 1)), eval q (biquaternionSquaring R 4)] k := by
  rw [← correct_M000691_p3_q0 R ![q 0, q 5, q 6, -q 3, q 7, q 2, -q 1, q 4] k]
  have hA : ∀ j, eval q (biquaternionSquaring R j) = program_M001051 R q j := fun j => (correct_M001051 R q j).symm
  simp only [hA]
  simp only [program_M001051, program_M000691_p3_q0]
  all_goals fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals ring

/-- Let `R` be a commutative ring. Then Clifford squaring for `p = 3` and `q = 0` at the inputs
moved by a signed permutation of their coordinates has the coordinates of biquaternion squaring,
permuted and with signs changed in the same way. -/
theorem main (R : Type*) [CommRing R] (q : Fin 8 → R) (k : Fin 8) :
    eval ![q 0, q 5, q 6, -q 3, q 7, q 2, -q 1, q 4] (cliffordSquaring 3 0 R k) =
      ![eval q (biquaternionSquaring R 0), eval q (biquaternionSquaring R 5), eval q (biquaternionSquaring R 6), -(eval q (biquaternionSquaring R 3)), eval q (biquaternionSquaring R 7), eval q (biquaternionSquaring R 2), -(eval q (biquaternionSquaring R 1)), eval q (biquaternionSquaring R 4)] k :=
  coords_F04 R q k

end

end CliffordAlgebras.R013522
