import Catalogue.BicomplexNumbers
import Circuits.Support.Hypercomplex
import Catalogue.Quaternions

/-! Over every commutative ring of characteristic `2`, bicomplex multiplication and quaternion
multiplication are the same map. Over every commutative ring of characteristic `2`, bicomplex
squaring and quaternion squaring are the same map. Each map is evaluated by a theorem that gives its
coordinates as explicit polynomials in the input coordinates, and the theorems `coords_…` compare
these polynomials, which for maps that agree only in characteristic `2` differ by multiples of `2`.
-/

namespace BicomplexNumbers.R013479

section

open Circuits Catalogue

/-- The straight-line program_M001030 of the circuit over `R`. The inputs `a0`, `a1`, `a2`, and `a3`
are the entries of `x`, and `b0`, `b1`, `b2`, and `b3` are those of `y`. Each further `let` is one
line of the circuit file, and the result lists the outputs `o0`, `o1`, `o2`, and `o3`. -/
def program_M001030 (R : Type*) [CommRing R] (x y : Fin 4 → R) : Fin 4 → R :=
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
  let o0 := m_a0_b0 - m_a1_b1 - m_a2_b2 + m_a3_b3
  let m_a0_b1 := a0 * b1
  let m_a1_b0 := a1 * b0
  let m_a2_b3 := a2 * b3
  let m_a3_b2 := a3 * b2
  let o1 := m_a0_b1 + m_a1_b0 - m_a2_b3 - m_a3_b2
  let m_a0_b2 := a0 * b2
  let m_a1_b3 := a1 * b3
  let m_a2_b0 := a2 * b0
  let m_a3_b1 := a3 * b1
  let o2 := m_a0_b2 - m_a1_b3 + m_a2_b0 - m_a3_b1
  let m_a0_b3 := a0 * b3
  let m_a1_b2 := a1 * b2
  let m_a2_b1 := a2 * b1
  let m_a3_b0 := a3 * b0
  let o3 := m_a0_b3 + m_a1_b2 + m_a2_b1 + m_a3_b0
  ![o0, o1, o2, o3]

-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `simp` closes each output whose coordinate it evaluates to the program_M001030's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Let `R` be a commutative ring, and let `x` and `y` in `Fin 4 → R` be the coordinates of two
elements of `BicomplexNumbers R` in the basis `1, i_1, i_2, j`. Then output `k` of
`program_M001030 R x y` is coordinate `k` of the value of `bicomplexMultiplication R` at these
inputs, in the basis `1, i_1, i_2, j`. -/
theorem correct_M001030 (R : Type*) [CommRing R] (x y : Fin 4 → R) (k : Fin 4) :
    program_M001030 R x y k = (BicomplexNumbers.basis R).repr
      (bicomplexMultiplication R
        (∑ i, x i • BicomplexNumbers.basis R i)
        (∑ i, y i • BicomplexNumbers.basis R i)) k := by
  simp only [program_M001030]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [bicomplexMultiplication, OpenTanuki.vecOfMatrix,
    finProdFinEquiv_symm_apply, eval_diagonalPolynomial_sum, LinearMap.mul_apply',
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.flip_apply,
    LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.restrictScalars_apply,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Hypercomplex.associatorMap_apply, Hypercomplex.quaternionMap,
    Hypercomplex.structAlgLinear_apply, Hypercomplex.diagonalMap_repr,
    Hypercomplex.diagonalMap_structAlg_apply, map_sub, map_add, map_neg, Finsupp.coe_sub,
    Finsupp.coe_add, Finsupp.coe_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, StructAlg.sub_apply,
    StructAlg.add_apply, StructAlg.neg_apply, basisAddition, BicomplexNumbers.basis,
    MulticomplexNumbers.basis, structAlg_sum_smul_basis, StructAlg.basis_repr,
    structAlg_equivFun_symm_apply_apply, bicomplex_mul_apply]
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
    StructAlg.add_apply, StructAlg.neg_apply, basisAddition, BicomplexNumbers.basis,
    MulticomplexNumbers.basis, structAlg_sum_smul_basis, StructAlg.basis_repr,
    structAlg_equivFun_symm_apply_apply, bicomplex_mul_apply]
  all_goals ring

end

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

/-- The straight-line program_M001031 of the circuit over `R`. The inputs `a0`, `a1`, `a2`, and `a3`
are the entries of `x`. Each further `let` is one line of the circuit file, and the result lists the
outputs `o0`, `o1`, `o2`, and `o3`. -/
def program_M001031 (R : Type*) [CommRing R] (x : Fin 4 → R) : Fin 4 → R :=
  let a0 := x 0
  let a1 := x 1
  let a2 := x 2
  let a3 := x 3
  let m_a0_a0 := a0 * a0
  let m_a1_a1 := a1 * a1
  let m_a2_a2 := a2 * a2
  let m_a3_a3 := a3 * a3
  let o0 := m_a0_a0 - m_a1_a1 - m_a2_a2 + m_a3_a3
  let m_a0_a1 := a0 * a1
  let m_a2_a3 := a2 * a3
  let o1 := 2 * m_a0_a1 - 2 * m_a2_a3
  let m_a0_a2 := a0 * a2
  let m_a1_a3 := a1 * a3
  let o2 := 2 * m_a0_a2 - 2 * m_a1_a3
  let m_a0_a3 := a0 * a3
  let m_a1_a2 := a1 * a2
  let o3 := 2 * m_a0_a3 + 2 * m_a1_a2
  ![o0, o1, o2, o3]

-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `simp` closes each output whose coordinate it evaluates to the program_M001031's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Let `R` be a commutative ring, and let `x` in `Fin 4 → R` be the coordinates of an element of
`BicomplexNumbers R` in the basis `1, i_1, i_2, j`. Then output `k` of `program_M001031 R x` is the
polynomial `bicomplexSquaring R k` evaluated at `x`. -/
theorem correct_M001031 (R : Type*) [CommRing R] (x : Fin 4 → R) (k : Fin 4) :
    program_M001031 R x k = eval x (bicomplexSquaring R k) := by
  simp only [program_M001031]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [bicomplexSquaring, OpenTanuki.vecOfMatrix,
    finProdFinEquiv_symm_apply, eval_diagonalPolynomial_sum, LinearMap.mul_apply',
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.flip_apply,
    LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.restrictScalars_apply,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Hypercomplex.associatorMap_apply, Hypercomplex.quaternionMap,
    Hypercomplex.structAlgLinear_apply, Hypercomplex.diagonalMap_repr,
    Hypercomplex.diagonalMap_structAlg_apply, map_sub, map_add, map_neg, Finsupp.coe_sub,
    Finsupp.coe_add, Finsupp.coe_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, StructAlg.sub_apply,
    StructAlg.add_apply, StructAlg.neg_apply, basisAddition, BicomplexNumbers.basis,
    MulticomplexNumbers.basis, structAlg_sum_smul_basis, StructAlg.basis_repr,
    structAlg_equivFun_symm_apply_apply, bicomplex_mul_apply]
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
    StructAlg.add_apply, StructAlg.neg_apply, basisAddition, BicomplexNumbers.basis,
    MulticomplexNumbers.basis, structAlg_sum_smul_basis, StructAlg.basis_repr,
    structAlg_equivFun_symm_apply_apply, bicomplex_mul_apply]
  all_goals ring

end

section

open Circuits Catalogue MvPolynomial

/-- The straight-line program_M000002 of the circuit over `R`. The inputs `a0`, `a1`, `a2`, and `a3`
are the entries of `q`. Each further `let` is one line of the circuit file, and the result lists the
outputs `o0`, `o1`, `o2`, and `o3`. -/
def program_M000002 (R : Type*) [CommRing R] (q : Fin 4 → R) : Fin 4 → R :=
  let a0 := q 0
  let a1 := q 1
  let a2 := q 2
  let a3 := q 3
  let m_a0_a0 := a0 * a0
  let m_a1_a1 := a1 * a1
  let m_a2_a2 := a2 * a2
  let m_a3_a3 := a3 * a3
  let o0 := m_a0_a0 - m_a1_a1 - m_a2_a2 - m_a3_a3
  let m_a0_a1 := a0 * a1
  let o1 := 2 * m_a0_a1
  let m_a0_a2 := a0 * a2
  let o2 := 2 * m_a0_a2
  let m_a0_a3 := a0 * a3
  let o3 := 2 * m_a0_a3
  ![o0, o1, o2, o3]

-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `simp` closes each output whose coordinate it evaluates to the program_M000002's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Let `R` be a commutative ring, and let `q` in `Fin 4 → R` be the coordinates of an element of
`Quaternions R` in the basis `1, i, j, k`. Then output `k` of `program_M000002 R q` is the
polynomial `quaternionSquaring R k` evaluated at `q`. -/
theorem correct_M000002 (R : Type*) [CommRing R] (q : Fin 4 → R) (k : Fin 4) :
    program_M000002 R q k = eval q (quaternionSquaring R k) := by
  simp only [program_M000002]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [quaternionSquaring, OpenTanuki.vecOfMatrix,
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
/-- Let `R` be a commutative ring of characteristic `2`. Then bicomplex multiplication and
quaternion multiplication give values with the same coordinates at inputs with the same coordinates.
-/
theorem coords_E04 (R : Type*) [CommRing R] [CharP R 2] (x y : Fin 4 → R) (k : Fin 4) :
    (BicomplexNumbers.basis R).repr (bicomplexMultiplication R (∑ i, x i • BicomplexNumbers.basis R i) (∑ i, y i • BicomplexNumbers.basis R i)) k =
      (Quaternions.basis R).repr (quaternionMultiplication R (∑ i, x i • Quaternions.basis R i) (∑ i, y i • Quaternions.basis R i)) k := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  rw [← correct_M001030 R x y k, ← correct_M000001 R x y k]
  simp only [program_M001030, program_M000001]
  all_goals fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals first | linear_combination ((1) * (x 3 * y 3)) * h2 | linear_combination ((-1) * (x 2 * y 3)) * h2 | linear_combination ((-1) * (x 3 * y 1)) * h2 | linear_combination ((1) * (x 2 * y 1)) * h2

-- one list of simp arguments serves every output, and the certificates of some outputs are not needed
-- when `simp` closes them
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Let `R` be a commutative ring of characteristic `2`. Then bicomplex squaring and quaternion
squaring give values with the same coordinates at inputs with the same coordinates. -/
theorem coords_E05 (R : Type*) [CommRing R] [CharP R 2] (x : Fin 4 → R) (k : Fin 4) :
    eval x (bicomplexSquaring R k) =
      eval x (quaternionSquaring R k) := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  rw [← correct_M001031 R x k, ← correct_M000002 R x k]
  simp only [program_M001031, program_M000002]
  all_goals fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals first | linear_combination ((1) * (x 3 * x 3)) * h2 | linear_combination ((-1) * (x 2 * x 3)) * h2 | linear_combination ((-1) * (x 1 * x 3)) * h2 | linear_combination ((1) * (x 1 * x 2)) * h2

/-- Let `R` be a commutative ring of characteristic `2`. Then bicomplex squaring and quaternion
squaring give values with the same coordinates at inputs with the same coordinates. -/
theorem main (R : Type*) [CommRing R] [CharP R 2] (x : Fin 4 → R) (k : Fin 4) :
    eval x (bicomplexSquaring R k) =
      eval x (quaternionSquaring R k) :=
  coords_E05 R x k

end

end BicomplexNumbers.R013479
