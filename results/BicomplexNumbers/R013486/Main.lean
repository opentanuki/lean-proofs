import Catalogue.BicomplexNumbers
import Circuits.Support.Hypercomplex
import Catalogue.Quaternions

/-! Over every commutative ring of characteristic `2`, bicomplex conjugation of type 1 and
quaternion conjugation are the same map. Over every commutative ring of characteristic `2`,
bicomplex conjugation of type 2 and bicomplex conjugation of type 1 are the same map. Over every
commutative ring of characteristic `2`, bicomplex conjugation of type 3 and bicomplex conjugation of
type 1 are the same map. Over every commutative ring of characteristic `2`, bicomplex conjugation of
type 3 and bicomplex conjugation of type 2 are the same map. Each map is evaluated by a theorem that
gives its coordinates as explicit polynomials in the input coordinates, and the theorems `coords_…`
compare these polynomials, which for maps that agree only in characteristic `2` differ by multiples
of `2`. -/

namespace BicomplexNumbers.R013486

section

open Circuits Catalogue

/-- The straight-line program_M001032 of the circuit over `R`. The inputs `a0`, `a1`, `a2`, and `a3`
are the entries of `x`. Each further `let` is one line of the circuit file, and the result lists the
outputs `a0`, `o1`, `a2`, and `o3`. -/
def program_M001032 (R : Type*) [CommRing R] (x : Fin 4 → R) : Fin 4 → R :=
  let a0 := x 0
  let a1 := x 1
  let a2 := x 2
  let a3 := x 3
  let o1 := -a1
  let o3 := -a3
  ![a0, o1, a2, o3]

-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `simp` closes each output whose coordinate it evaluates to the program_M001032's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Let `R` be a commutative ring, and let `x` in `Fin 4 → R` be the coordinates of an element of
`BicomplexNumbers R` in the basis `1, i_1, i_2, j`. Then output `k` of `program_M001032 R x` is
coordinate `k` of the value of `bicomplexConjugationType1 R` at this input, in the basis
`1, i_1, i_2, j`. -/
theorem correct_M001032 (R : Type*) [CommRing R] (x : Fin 4 → R) (k : Fin 4) :
    program_M001032 R x k = (BicomplexNumbers.basis R).repr
      (bicomplexConjugationType1 R
        (∑ i, x i • BicomplexNumbers.basis R i)) k := by
  simp only [program_M001032]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [bicomplexConjugationType1, OpenTanuki.vecOfMatrix,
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

/-- The straight-line program_M000004 of the circuit over `R`. The inputs `a0`, `a1`, `a2`, and `a3`
are the entries of `x`. Each further `let` is one line of the circuit file, and the result lists the
outputs `a0`, `o1`, `o2`, and `o3`. -/
def program_M000004 (R : Type*) [CommRing R] (x : Fin 4 → R) : Fin 4 → R :=
  let a0 := x 0
  let a1 := x 1
  let a2 := x 2
  let a3 := x 3
  let o1 := -a1
  let o2 := -a2
  let o3 := -a3
  ![a0, o1, o2, o3]

-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `simp` closes each output whose coordinate it evaluates to the program_M000004's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Let `R` be a commutative ring, and let `x` in `Fin 4 → R` be the coordinates of an element of
`Quaternions R` in the basis `1, i, j, k`. Then output `k` of `program_M000004 R x` is coordinate
`k` of the value of `quaternionConjugation R` at this input, in the basis `1, i, j, k`. -/
theorem correct_M000004 (R : Type*) [CommRing R] (x : Fin 4 → R) (k : Fin 4) :
    program_M000004 R x k = (Quaternions.basis R).repr
      (quaternionConjugation R
        (∑ i, x i • Quaternions.basis R i)) k := by
  simp only [program_M000004]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [quaternionConjugation, OpenTanuki.vecOfMatrix,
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

open Circuits Catalogue

/-- The straight-line program_M001033 of the circuit over `R`. The inputs `a0`, `a1`, `a2`, and `a3`
are the entries of `x`. Each further `let` is one line of the circuit file, and the result lists the
outputs `a0`, `a1`, `o2`, and `o3`. -/
def program_M001033 (R : Type*) [CommRing R] (x : Fin 4 → R) : Fin 4 → R :=
  let a0 := x 0
  let a1 := x 1
  let a2 := x 2
  let a3 := x 3
  let o2 := -a2
  let o3 := -a3
  ![a0, a1, o2, o3]

-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `simp` closes each output whose coordinate it evaluates to the program_M001033's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Let `R` be a commutative ring, and let `x` in `Fin 4 → R` be the coordinates of an element of
`BicomplexNumbers R` in the basis `1, i_1, i_2, j`. Then output `k` of `program_M001033 R x` is
coordinate `k` of the value of `bicomplexConjugationType2 R` at this input, in the basis
`1, i_1, i_2, j`. -/
theorem correct_M001033 (R : Type*) [CommRing R] (x : Fin 4 → R) (k : Fin 4) :
    program_M001033 R x k = (BicomplexNumbers.basis R).repr
      (bicomplexConjugationType2 R
        (∑ i, x i • BicomplexNumbers.basis R i)) k := by
  simp only [program_M001033]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [bicomplexConjugationType2, OpenTanuki.vecOfMatrix,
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

/-- The straight-line program_M001034 of the circuit over `R`. The inputs `a0`, `a1`, `a2`, and `a3`
are the entries of `x`. Each further `let` is one line of the circuit file, and the result lists the
outputs `a0`, `o1`, `o2`, and `a3`. -/
def program_M001034 (R : Type*) [CommRing R] (x : Fin 4 → R) : Fin 4 → R :=
  let a0 := x 0
  let a1 := x 1
  let a2 := x 2
  let a3 := x 3
  let o1 := -a1
  let o2 := -a2
  ![a0, o1, o2, a3]

-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `simp` closes each output whose coordinate it evaluates to the program_M001034's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Let `R` be a commutative ring, and let `x` in `Fin 4 → R` be the coordinates of an element of
`BicomplexNumbers R` in the basis `1, i_1, i_2, j`. Then output `k` of `program_M001034 R x` is
coordinate `k` of the value of `bicomplexConjugationType3 R` at this input, in the basis
`1, i_1, i_2, j`. -/
theorem correct_M001034 (R : Type*) [CommRing R] (x : Fin 4 → R) (k : Fin 4) :
    program_M001034 R x k = (BicomplexNumbers.basis R).repr
      (bicomplexConjugationType3 R
        (∑ i, x i • BicomplexNumbers.basis R i)) k := by
  simp only [program_M001034]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [bicomplexConjugationType3, OpenTanuki.vecOfMatrix,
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

open Catalogue MvPolynomial

-- one list of simp arguments serves every output, and the certificates of some outputs are not needed
-- when `simp` closes them
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Let `R` be a commutative ring of characteristic `2`. Then bicomplex conjugation of type 1 and
quaternion conjugation give values with the same coordinates at inputs with the same coordinates. -/
theorem coords_E09 (R : Type*) [CommRing R] [CharP R 2] (x : Fin 4 → R) (k : Fin 4) :
    (BicomplexNumbers.basis R).repr (bicomplexConjugationType1 R (∑ i, x i • BicomplexNumbers.basis R i)) k =
      (Quaternions.basis R).repr (quaternionConjugation R (∑ i, x i • Quaternions.basis R i)) k := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  rw [← correct_M001032 R x k, ← correct_M000004 R x k]
  simp only [program_M001032, program_M000004]
  all_goals fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals first | linear_combination (0) * h2 | linear_combination ((1) * (x 2)) * h2

-- one list of simp arguments serves every output, and the certificates of some outputs are not needed
-- when `simp` closes them
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Let `R` be a commutative ring of characteristic `2`. Then bicomplex conjugation of type 2 and
bicomplex conjugation of type 1 give values with the same coordinates at inputs with the same
coordinates. -/
theorem coords_E12 (R : Type*) [CommRing R] [CharP R 2] (x : Fin 4 → R) (k : Fin 4) :
    (BicomplexNumbers.basis R).repr (bicomplexConjugationType2 R (∑ i, x i • BicomplexNumbers.basis R i)) k =
      (BicomplexNumbers.basis R).repr (bicomplexConjugationType1 R (∑ i, x i • BicomplexNumbers.basis R i)) k := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  rw [← correct_M001033 R x k, ← correct_M001032 R x k]
  simp only [program_M001033, program_M001032]
  all_goals fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals first | linear_combination (0) * h2 | linear_combination ((1) * (x 1)) * h2 | linear_combination ((-1) * (x 2)) * h2

-- one list of simp arguments serves every output, and the certificates of some outputs are not needed
-- when `simp` closes them
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Let `R` be a commutative ring of characteristic `2`. Then bicomplex conjugation of type 3 and
bicomplex conjugation of type 1 give values with the same coordinates at inputs with the same
coordinates. -/
theorem coords_E13 (R : Type*) [CommRing R] [CharP R 2] (x : Fin 4 → R) (k : Fin 4) :
    (BicomplexNumbers.basis R).repr (bicomplexConjugationType3 R (∑ i, x i • BicomplexNumbers.basis R i)) k =
      (BicomplexNumbers.basis R).repr (bicomplexConjugationType1 R (∑ i, x i • BicomplexNumbers.basis R i)) k := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  rw [← correct_M001034 R x k, ← correct_M001032 R x k]
  simp only [program_M001034, program_M001032]
  all_goals fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals first | linear_combination (0) * h2 | linear_combination ((-1) * (x 2)) * h2 | linear_combination ((1) * (x 3)) * h2

-- one list of simp arguments serves every output, and the certificates of some outputs are not needed
-- when `simp` closes them
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Let `R` be a commutative ring of characteristic `2`. Then bicomplex conjugation of type 3 and
bicomplex conjugation of type 2 give values with the same coordinates at inputs with the same
coordinates. -/
theorem coords_E14 (R : Type*) [CommRing R] [CharP R 2] (x : Fin 4 → R) (k : Fin 4) :
    (BicomplexNumbers.basis R).repr (bicomplexConjugationType3 R (∑ i, x i • BicomplexNumbers.basis R i)) k =
      (BicomplexNumbers.basis R).repr (bicomplexConjugationType2 R (∑ i, x i • BicomplexNumbers.basis R i)) k := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  rw [← correct_M001034 R x k, ← correct_M001033 R x k]
  simp only [program_M001034, program_M001033]
  all_goals fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals first | linear_combination (0) * h2 | linear_combination ((-1) * (x 1)) * h2 | linear_combination ((1) * (x 3)) * h2

/-- Let `R` be a commutative ring of characteristic `2`. Then bicomplex conjugation of type 1 and
quaternion conjugation give values with the same coordinates at inputs with the same coordinates. -/
theorem main (R : Type*) [CommRing R] [CharP R 2] (x : Fin 4 → R) (k : Fin 4) :
    (BicomplexNumbers.basis R).repr (bicomplexConjugationType1 R (∑ i, x i • BicomplexNumbers.basis R i)) k =
      (Quaternions.basis R).repr (quaternionConjugation R (∑ i, x i • Quaternions.basis R i)) k :=
  coords_E09 R x k

end

end BicomplexNumbers.R013486
