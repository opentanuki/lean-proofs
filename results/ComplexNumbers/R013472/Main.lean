import Catalogue.SplitComplexNumbers
import Circuits.Support.General
import Catalogue.ComplexNumbers

/-! Over every commutative ring of characteristic `2`, split-complex squaring and complex squaring
are the same map. Each map is evaluated by a theorem that gives its coordinates as explicit
polynomials in the input coordinates, and the theorems `coords_…` compare these polynomials, which
for maps that agree only in characteristic `2` differ by multiples of `2`. -/

namespace ComplexNumbers.R013472

section

open Circuits Catalogue MvPolynomial

/-- The straight-line program_M001026 of the circuit over `R`. The inputs `a0` and `a1` are the
entries of `z`. Each further `let` is one line of the circuit file, and the result lists the outputs
`o0` and `o1`. -/
def program_M001026 (R : Type*) [CommRing R] (z : Fin 2 → R) : Fin 2 → R :=
  let a0 := z 0
  let a1 := z 1
  let m_a0_a0 := a0 * a0
  let m_a1_a1 := a1 * a1
  let o0 := m_a0_a0 + m_a1_a1
  let m_a0_a1 := a0 * a1
  let o1 := 2 * m_a0_a1
  ![o0, o1]

-- the evaluation of the map's structure constants takes many steps
set_option maxHeartbeats 2000000 in
-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `simp` closes each output whose coordinate it evaluates to the program_M001026's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
-- the coordinates of the classes of the powers of `X` serve every product, and not every map needs them
set_option linter.unusedVariables false in
-- `decide` evaluates the conditions in the structure constants of the map at numerals
/-- Let `R` be a commutative ring, and let `z` in `Fin 2 → R` be the coordinates of an element of
`SplitComplexNumbers R` in the basis `1, j`. Then output `k` of `program_M001026 R z` is the
polynomial `splitComplexSquaring R k` evaluated at `z`. -/
theorem correct_M001026 (R : Type*) [CommRing R] (z : Fin 2 → R) (k : Fin 2) :
    program_M001026 R z k = eval z (splitComplexSquaring R k) := by
  have hX0 : ∀ k, basisPowCoord (SplitComplexNumbers.basis R) 0 k = ![1, 0] k := fun k =>
    monicQuotientBasis_repr_mk_of_dvd _ _ _ _ _ _ (Dvd.intro (0) (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, map_one, map_zero, map_neg, map_ofNat]; ring)) k
  have hX1 : ∀ k, basisPowCoord (SplitComplexNumbers.basis R) 1 k = ![0, 1] k := fun k =>
    monicQuotientBasis_repr_mk_of_dvd _ _ _ _ _ _ (Dvd.intro (0) (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, map_one, map_zero, map_neg, map_ofNat]; ring)) k
  have hX2 : ∀ k, basisPowCoord (SplitComplexNumbers.basis R) 2 k = ![1, 0] k := fun k =>
    monicQuotientBasis_repr_mk_of_dvd _ _ _ _ _ _ (Dvd.intro (1) (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, map_one, map_zero, map_neg, map_ofNat]; ring)) k
  simp only [SplitComplexNumbers.basis] at hX0 hX1 hX2
  simp only [program_M001026]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [splitComplexSquaring, SplitComplexNumbers.basis,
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
    OpenTanuki.Tensor.eval, Fin.prod_univ_succ, Module.Basis.constr_apply_fintype,
    Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.smul_apply,
    Finsupp.coe_finsetSum, cross_apply, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Matrix.of_apply, Matrix.det_fin_two, Matrix.det_fin_three, SplitComplexNumbers.basis,
    OpenTanuki.vecOfMatrix, finProdFinEquiv_symm_apply, eval_diagonalPolynomial_sum,
    LinearMap.mul_apply', LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.compr₂_apply,
    LinearMap.restrictScalars_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Hypercomplex.associatorMap_apply, Hypercomplex.quaternionMap,
    Hypercomplex.structAlgLinear_apply, Hypercomplex.diagonalMap_repr,
    Hypercomplex.diagonalMap_structAlg_apply, map_sub, map_add, map_neg, Finsupp.coe_sub,
    Finsupp.coe_add, Finsupp.coe_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, StructAlg.sub_apply,
    StructAlg.add_apply, StructAlg.neg_apply, basisAddition, repr_mul_eq_structureTensor,
    Module.Basis.repr_sum_self, structureTensor_monicQuotientBasis, Nat.cast_ofNat, Fin.val_zero,
    Fin.val_one, Fin.val_two, hX0, hX1, hX2]
  all_goals ring

end

section

open Circuits Catalogue MvPolynomial

/-- The straight-line program_M001016 of the circuit over `R`. The inputs `a0` and `a1` are the
entries of `z`. Each further `let` is one line of the circuit file, and the result lists the outputs
`o0` and `o1`. -/
def program_M001016 (R : Type*) [CommRing R] (z : Fin 2 → R) : Fin 2 → R :=
  let a0 := z 0
  let a1 := z 1
  let m_a0_a0 := a0 * a0
  let m_a1_a1 := a1 * a1
  let o0 := m_a0_a0 - m_a1_a1
  let m_a0_a1 := a0 * a1
  let o1 := 2 * m_a0_a1
  ![o0, o1]

-- the evaluation of the map's structure constants takes many steps
set_option maxHeartbeats 2000000 in
-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `simp` closes each output whose coordinate it evaluates to the program_M001016's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
-- the coordinates of the classes of the powers of `X` serve every product, and not every map needs them
set_option linter.unusedVariables false in
-- `decide` evaluates the conditions in the structure constants of the map at numerals
/-- Let `R` be a commutative ring, and let `z` in `Fin 2 → R` be the coordinates of an element of
`ComplexNumbers R` in the basis `1, i`. Then output `k` of `program_M001016 R z` is the polynomial
`complexSquaring R k` evaluated at `z`. -/
theorem correct_M001016 (R : Type*) [CommRing R] (z : Fin 2 → R) (k : Fin 2) :
    program_M001016 R z k = eval z (complexSquaring R k) := by
  have hX0 : ∀ k, basisPowCoord (ComplexNumbers.basis R) 0 k = ![1, 0] k := fun k =>
    monicQuotientBasis_repr_mk_of_dvd _ _ _ _ _ _ (Dvd.intro (0) (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, map_one, map_zero, map_neg, map_ofNat]; ring)) k
  have hX1 : ∀ k, basisPowCoord (ComplexNumbers.basis R) 1 k = ![0, 1] k := fun k =>
    monicQuotientBasis_repr_mk_of_dvd _ _ _ _ _ _ (Dvd.intro (0) (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, map_one, map_zero, map_neg, map_ofNat]; ring)) k
  have hX2 : ∀ k, basisPowCoord (ComplexNumbers.basis R) 2 k = ![-1, 0] k := fun k =>
    monicQuotientBasis_repr_mk_of_dvd _ _ _ _ _ _ (Dvd.intro (1) (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, map_one, map_zero, map_neg, map_ofNat]; ring)) k
  simp only [ComplexNumbers.basis] at hX0 hX1 hX2
  simp only [program_M001016]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [complexSquaring, ComplexNumbers.basis, OpenTanuki.vecOfMatrix,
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
  all_goals conv_rhs => simp +decide [Fin.divNat, Fin.modNat, Fin.sum_univ_succ, diagonalPolynomial,
    OpenTanuki.bilinearTensor, Fin.castAdd, Fin.natAdd, Even.neg_one_pow, Odd.neg_one_pow, map_sum,
    map_smul, Module.Basis.constr_basis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    StructAlg.basis_apply, StructAlg.smul_apply, LinearMap.mk₂_apply, tensorBilin_apply,
    OpenTanuki.Tensor.eval, Fin.prod_univ_succ, Module.Basis.constr_apply_fintype,
    Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.smul_apply,
    Finsupp.coe_finsetSum, cross_apply, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Matrix.of_apply, Matrix.det_fin_two, Matrix.det_fin_three, ComplexNumbers.basis,
    OpenTanuki.vecOfMatrix, finProdFinEquiv_symm_apply, eval_diagonalPolynomial_sum,
    LinearMap.mul_apply', LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.compr₂_apply,
    LinearMap.restrictScalars_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Hypercomplex.associatorMap_apply, Hypercomplex.quaternionMap,
    Hypercomplex.structAlgLinear_apply, Hypercomplex.diagonalMap_repr,
    Hypercomplex.diagonalMap_structAlg_apply, map_sub, map_add, map_neg, Finsupp.coe_sub,
    Finsupp.coe_add, Finsupp.coe_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, StructAlg.sub_apply,
    StructAlg.add_apply, StructAlg.neg_apply, basisAddition, repr_mul_eq_structureTensor,
    Module.Basis.repr_sum_self, structureTensor_monicQuotientBasis, Nat.cast_ofNat, Fin.val_zero,
    Fin.val_one, Fin.val_two, hX0, hX1, hX2]
  all_goals ring

end

section

open Catalogue MvPolynomial

-- one list of simp arguments serves every output, and the certificates of some outputs are not needed
-- when `simp` closes them
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Let `R` be a commutative ring of characteristic `2`. Then split-complex squaring and complex
squaring give values with the same coordinates at inputs with the same coordinates. -/
theorem coords_E02 (R : Type*) [CommRing R] [CharP R 2] (z : Fin 2 → R) (k : Fin 2) :
    eval z (splitComplexSquaring R k) =
      eval z (complexSquaring R k) := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  rw [← correct_M001026 R z k, ← correct_M001016 R z k]
  simp only [program_M001026, program_M001016]
  all_goals fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals first | linear_combination ((1) * (z 1 * z 1)) * h2 | linear_combination (0) * h2

/-- Let `R` be a commutative ring of characteristic `2`. Then split-complex squaring and complex
squaring give values with the same coordinates at inputs with the same coordinates. -/
theorem main (R : Type*) [CommRing R] [CharP R 2] (z : Fin 2 → R) (k : Fin 2) :
    eval z (splitComplexSquaring R k) =
      eval z (complexSquaring R k) :=
  coords_E02 R z k

end

end ComplexNumbers.R013472
