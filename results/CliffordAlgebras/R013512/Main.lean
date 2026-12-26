import Catalogue.Biquaternions
import Circuits.Support.Hypercomplex
import Catalogue.CliffordAlgebras
import Circuits.Support.General

/-! Biquaternion multiplication and the Clifford product for `p = 3` and `q = 0` agree up to signed
permutations of the coordinates. Each map is evaluated by a theorem that gives its coordinates as
explicit polynomials in the input coordinates, and the theorems `coords_…` compare these
polynomials, which for maps that agree only in characteristic `2` differ by multiples of `2`. -/

namespace CliffordAlgebras.R013512

section

open Circuits Catalogue

/-- The straight-line program_M001050 of the circuit over `R`. The inputs `a0`, ..., `a7` are the
entries of `p`, and `b0`, ..., `b7` are those of `q`. Each further `let` is one line of the circuit
file, and the result lists the outputs `o0`, ..., `o7`. -/
def program_M001050 (R : Type*) [CommRing R] (p q : Fin 8 → R) : Fin 8 → R :=
  let a0 := p 0
  let a1 := p 1
  let a2 := p 2
  let a3 := p 3
  let a4 := p 4
  let a5 := p 5
  let a6 := p 6
  let a7 := p 7
  let b0 := q 0
  let b1 := q 1
  let b2 := q 2
  let b3 := q 3
  let b4 := q 4
  let b5 := q 5
  let b6 := q 6
  let b7 := q 7
  let m_a0_b0 := a0 * b0
  let m_a1_b1 := a1 * b1
  let m_a2_b2 := a2 * b2
  let m_a3_b3 := a3 * b3
  let m_a4_b4 := a4 * b4
  let m_a5_b5 := a5 * b5
  let m_a6_b6 := a6 * b6
  let m_a7_b7 := a7 * b7
  let o0 := m_a0_b0 - m_a1_b1 - m_a2_b2 - m_a3_b3 - m_a4_b4 + m_a5_b5 + m_a6_b6 + m_a7_b7
  let m_a0_b1 := a0 * b1
  let m_a1_b0 := a1 * b0
  let m_a2_b3 := a2 * b3
  let m_a3_b2 := a3 * b2
  let m_a4_b5 := a4 * b5
  let m_a5_b4 := a5 * b4
  let m_a6_b7 := a6 * b7
  let m_a7_b6 := a7 * b6
  let o1 := m_a0_b1 + m_a1_b0 + m_a2_b3 - m_a3_b2 - m_a4_b5 - m_a5_b4 - m_a6_b7 + m_a7_b6
  let m_a0_b2 := a0 * b2
  let m_a1_b3 := a1 * b3
  let m_a2_b0 := a2 * b0
  let m_a3_b1 := a3 * b1
  let m_a4_b6 := a4 * b6
  let m_a5_b7 := a5 * b7
  let m_a6_b4 := a6 * b4
  let m_a7_b5 := a7 * b5
  let o2 := m_a0_b2 - m_a1_b3 + m_a2_b0 + m_a3_b1 - m_a4_b6 + m_a5_b7 - m_a6_b4 - m_a7_b5
  let m_a0_b3 := a0 * b3
  let m_a1_b2 := a1 * b2
  let m_a2_b1 := a2 * b1
  let m_a3_b0 := a3 * b0
  let m_a4_b7 := a4 * b7
  let m_a5_b6 := a5 * b6
  let m_a6_b5 := a6 * b5
  let m_a7_b4 := a7 * b4
  let o3 := m_a0_b3 + m_a1_b2 - m_a2_b1 + m_a3_b0 - m_a4_b7 - m_a5_b6 + m_a6_b5 - m_a7_b4
  let m_a0_b4 := a0 * b4
  let m_a1_b5 := a1 * b5
  let m_a2_b6 := a2 * b6
  let m_a3_b7 := a3 * b7
  let m_a4_b0 := a4 * b0
  let m_a5_b1 := a5 * b1
  let m_a6_b2 := a6 * b2
  let m_a7_b3 := a7 * b3
  let o4 := m_a0_b4 - m_a1_b5 - m_a2_b6 - m_a3_b7 + m_a4_b0 - m_a5_b1 - m_a6_b2 - m_a7_b3
  let m_a0_b5 := a0 * b5
  let m_a1_b4 := a1 * b4
  let m_a2_b7 := a2 * b7
  let m_a3_b6 := a3 * b6
  let m_a4_b1 := a4 * b1
  let m_a5_b0 := a5 * b0
  let m_a6_b3 := a6 * b3
  let m_a7_b2 := a7 * b2
  let o5 := m_a0_b5 + m_a1_b4 + m_a2_b7 - m_a3_b6 + m_a4_b1 + m_a5_b0 + m_a6_b3 - m_a7_b2
  let m_a0_b6 := a0 * b6
  let m_a1_b7 := a1 * b7
  let m_a2_b4 := a2 * b4
  let m_a3_b5 := a3 * b5
  let m_a4_b2 := a4 * b2
  let m_a5_b3 := a5 * b3
  let m_a6_b0 := a6 * b0
  let m_a7_b1 := a7 * b1
  let o6 := m_a0_b6 - m_a1_b7 + m_a2_b4 + m_a3_b5 + m_a4_b2 - m_a5_b3 + m_a6_b0 + m_a7_b1
  let m_a0_b7 := a0 * b7
  let m_a1_b6 := a1 * b6
  let m_a2_b5 := a2 * b5
  let m_a3_b4 := a3 * b4
  let m_a4_b3 := a4 * b3
  let m_a5_b2 := a5 * b2
  let m_a6_b1 := a6 * b1
  let m_a7_b0 := a7 * b0
  let o7 := m_a0_b7 + m_a1_b6 - m_a2_b5 + m_a3_b4 + m_a4_b3 + m_a5_b2 - m_a6_b1 + m_a7_b0
  ![o0, o1, o2, o3, o4, o5, o6, o7]

-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `simp` closes each output whose coordinate it evaluates to the program_M001050's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Let `R` be a commutative ring, and let `p` and `q` in `Fin 8 → R` be the coordinates of two
elements of `Biquaternions R` in the basis `1, i, ..., hk`. Then output `k` of
`program_M001050 R p q` is coordinate `k` of the value of `biquaternionMultiplication R` at these
inputs, in the basis `1, i, ..., hk`. -/
theorem correct_M001050 (R : Type*) [CommRing R] (p q : Fin 8 → R) (k : Fin 8) :
    program_M001050 R p q k = (Biquaternions.basis R).repr
      (biquaternionMultiplication R
        (∑ i, p i • Biquaternions.basis R i)
        (∑ i, q i • Biquaternions.basis R i)) k := by
  simp only [program_M001050]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [biquaternionMultiplication, OpenTanuki.vecOfMatrix,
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

/-- The straight-line program_M000327_p3_q0 of the circuit over `R`. The inputs `a0`, ..., `a7` are
the entries of `x`, and `b0`, ..., `b7` are those of `y`. Each further `let` is one line of the
circuit file, and the result lists the outputs `o0`, ..., `o7`. -/
def program_M000327_p3_q0 (R : Type*) [CommRing R] (x y : Fin 8 → R) : Fin 8 → R :=
  ![x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + -(x 3 * y 3) + x 4 * y 4 + -(x 5 * y 5) + -(x 6 * y 6) + -(x 7 * y 7), x 0 * y 1 + x 1 * y 0 + -(x 2 * y 3) + x 3 * y 2 + -(x 4 * y 5) + x 5 * y 4 + -(x 6 * y 7) + -(x 7 * y 6), x 0 * y 2 + x 1 * y 3 + x 2 * y 0 + -(x 3 * y 1) + -(x 4 * y 6) + x 5 * y 7 + x 6 * y 4 + x 7 * y 5, x 0 * y 3 + x 1 * y 2 + -(x 2 * y 1) + x 3 * y 0 + x 4 * y 7 + -(x 5 * y 6) + x 6 * y 5 + x 7 * y 4, x 0 * y 4 + x 1 * y 5 + x 2 * y 6 + -(x 3 * y 7) + x 4 * y 0 + -(x 5 * y 1) + -(x 6 * y 2) + -(x 7 * y 3), x 0 * y 5 + x 1 * y 4 + -(x 2 * y 7) + x 3 * y 6 + -(x 4 * y 1) + x 5 * y 0 + -(x 6 * y 3) + -(x 7 * y 2), x 0 * y 6 + x 1 * y 7 + x 2 * y 4 + -(x 3 * y 5) + -(x 4 * y 2) + x 5 * y 3 + x 6 * y 0 + x 7 * y 1, x 0 * y 7 + x 1 * y 6 + -(x 2 * y 5) + x 3 * y 4 + x 4 * y 3 + -(x 5 * y 2) + x 6 * y 1 + x 7 * y 0]

-- the evaluation of the map's structure constants takes many steps
set_option maxHeartbeats 2000000 in
-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `simp` closes each output whose coordinate it evaluates to the program_M000327_p3_q0's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
-- `decide` evaluates the conditions in the structure constants of the map at numerals
/-- Let `R` be a commutative ring, and let `x` and `y` in `Fin 8 → R` be the coordinates of two
elements of `CliffordAlgebras 3 0 R` in the basis `CliffordAlgebras.basis 3 0 R`. Then output `k` of
`program_M000327_p3_q0 R x y` is coordinate `k` of the value of `cliffordProduct 3 0 R` at these
inputs, in the basis `CliffordAlgebras.basis 3 0 R`. -/
theorem correct_M000327_p3_q0 (R : Type*) [CommRing R] (x y : Fin 8 → R) (k : Fin 8) :
    program_M000327_p3_q0 R x y k = (CliffordAlgebras.basis 3 0 R).repr
      (cliffordProduct 3 0 R
        (∑ i, x i • CliffordAlgebras.basis 3 0 R i)
        (∑ i, y i • CliffordAlgebras.basis 3 0 R i)) k := by
  simp only [program_M000327_p3_q0]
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
    StructAlg.basis_repr, StructAlg.mul_apply, structAlg_equivFun_symm_apply_apply,
    structAlg_constr_apply]
  all_goals ring

end

section

open Catalogue MvPolynomial

-- one list of simp arguments serves every output, and the certificates of some outputs are not needed
-- when `simp` closes them
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Let `R` be a commutative ring. Then the Clifford product for `p = 3` and `q = 0` at the inputs
moved by a signed permutation of their coordinates has the coordinates of biquaternion
multiplication, permuted and with signs changed in the same way. -/
theorem coords_F03 (R : Type*) [CommRing R] (p q : Fin 8 → R) (k : Fin 8) :
    (CliffordAlgebras.basis 3 0 R).repr (cliffordProduct 3 0 R (∑ i, ![p 0, p 5, p 6, -p 3, p 7, p 2, -p 1, p 4] i • CliffordAlgebras.basis 3 0 R i) (∑ i, ![q 0, q 5, q 6, -q 3, q 7, q 2, -q 1, q 4] i • CliffordAlgebras.basis 3 0 R i)) k =
      ![(Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 0, (Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 5, (Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 6, -((Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 3), (Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 7, (Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 2, -((Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 1), (Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 4] k := by
  rw [← correct_M000327_p3_q0 R ![p 0, p 5, p 6, -p 3, p 7, p 2, -p 1, p 4] ![q 0, q 5, q 6, -q 3, q 7, q 2, -q 1, q 4] k]
  have hA : ∀ j, (Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) j = program_M001050 R p q j := fun j => (correct_M001050 R p q j).symm
  simp only [hA]
  simp only [program_M001050, program_M000327_p3_q0]
  all_goals fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals ring

/-- Let `R` be a commutative ring. Then the Clifford product for `p = 3` and `q = 0` at the inputs
moved by a signed permutation of their coordinates has the coordinates of biquaternion
multiplication, permuted and with signs changed in the same way. -/
theorem main (R : Type*) [CommRing R] (p q : Fin 8 → R) (k : Fin 8) :
    (CliffordAlgebras.basis 3 0 R).repr (cliffordProduct 3 0 R (∑ i, ![p 0, p 5, p 6, -p 3, p 7, p 2, -p 1, p 4] i • CliffordAlgebras.basis 3 0 R i) (∑ i, ![q 0, q 5, q 6, -q 3, q 7, q 2, -q 1, q 4] i • CliffordAlgebras.basis 3 0 R i)) k =
      ![(Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 0, (Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 5, (Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 6, -((Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 3), (Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 7, (Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 2, -((Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 1), (Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 4] k :=
  coords_F03 R p q k

end

end CliffordAlgebras.R013512
