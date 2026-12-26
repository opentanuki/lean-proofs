import Catalogue.HyperDualNumbers
import Catalogue.NaturalMaps.InvolutionsNorms
import Circuits.Support.General

/-! Over every commutative ring of characteristic `2`, the hyper-dual norm and hyper-dual squaring
are the same map. Each map is evaluated by a theorem that gives its coordinates as explicit
polynomials in the input coordinates, and the theorems `coords_…` compare these polynomials, which
for maps that agree only in characteristic `2` differ by multiples of `2`. -/

namespace HyperDualNumbers.R013485

section

open Circuits Catalogue MvPolynomial

/-- The straight-line program_M003695 of the circuit over `R`. The inputs `a0`, `a1`, `a2`, and `a3`
are the entries of `x`. Each further `let` is one line of the circuit file, and the result lists the
outputs `m_a0_a0`, `zero`, `zero`, and `o3`. -/
def program_M003695 (R : Type*) [CommRing R] (x : Fin 4 → R) : Fin 4 → R :=
  let a0 := x 0
  let a1 := x 1
  let a2 := x 2
  let a3 := x 3
  let m_a0_a0 := a0 * a0
  let zn := -a0
  let zero := a0 + zn
  let m_a0_a3 := a0 * a3
  let m_a1_a2 := a1 * a2
  let o3 := 2 * m_a0_a3 - 2 * m_a1_a2
  ![m_a0_a0, zero, zero, o3]

-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `simp` closes each output whose coordinate it evaluates to the program_M003695's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
-- `decide` evaluates the conditions in the structure constants of the map at numerals
/-- Let `R` be a commutative ring, and let `x` in `Fin 4 → R` be the coordinates of an element of
`HyperDualNumbers R` in the basis `HyperDualNumbers.basis R`. Then output `k` of
`program_M003695 R x` is the polynomial `hyperDualNorm R k` evaluated at `x`. -/
theorem correct_M003695 (R : Type*) [CommRing R] (x : Fin 4 → R) (k : Fin 4) :
    program_M003695 R x k = eval x (hyperDualNorm R k) := by
  simp only [program_M003695]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [hyperDualNorm, HyperDualNumbers.basis, HyperDualNumbers.identity,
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
    HyperDualNumbers.basis, HyperDualNumbers.tensor, HyperDualNumbers.product,
    Hypercomplex.tensorOfBilin, HyperDualNumbers.identity, OpenTanuki.vecOfMatrix,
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

/-- The straight-line program_M001043 of the circuit over `R`. The inputs `a0`, `a1`, `a2`, and `a3`
are the entries of `a`. Each further `let` is one line of the circuit file, and the result lists the
outputs `m_a0_a0`, `o1`, `o2`, and `o3`. -/
def program_M001043 (R : Type*) [CommRing R] (a : Fin 4 → R) : Fin 4 → R :=
  let a0 := a 0
  let a1 := a 1
  let a2 := a 2
  let a3 := a 3
  let m_a0_a0 := a0 * a0
  let m_a0_a1 := a0 * a1
  let o1 := 2 * m_a0_a1
  let m_a0_a2 := a0 * a2
  let o2 := 2 * m_a0_a2
  let m_a0_a3 := a0 * a3
  let m_a1_a2 := a1 * a2
  let o3 := 2 * m_a0_a3 + 2 * m_a1_a2
  ![m_a0_a0, o1, o2, o3]

-- the evaluation of the map's structure constants takes many steps
set_option maxHeartbeats 2000000 in
-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
-- `simp` closes each output whose coordinate it evaluates to the program_M001043's expression, which may
-- leave `ring` no output to close
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
-- `decide` evaluates the conditions in the structure constants of the map at numerals
/-- Let `R` be a commutative ring, and let `a` in `Fin 4 → R` be the coordinates of an element of
`HyperDualNumbers R` in the basis `HyperDualNumbers.basis R`. Then output `k` of
`program_M001043 R a` is the polynomial `hyperDualSquaring R k` evaluated at `a`. -/
theorem correct_M001043 (R : Type*) [CommRing R] (a : Fin 4 → R) (k : Fin 4) :
    program_M001043 R a k = eval a (hyperDualSquaring R k) := by
  simp only [program_M001043]
  fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals conv_rhs => simp only [hyperDualSquaring, HyperDualNumbers.basis,
    HyperDualNumbers.identity, OpenTanuki.vecOfMatrix, finProdFinEquiv_symm_apply,
    eval_diagonalPolynomial_sum, LinearMap.mul_apply', LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.compr₂_apply,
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
    Matrix.of_apply, Matrix.det_fin_two, Matrix.det_fin_three, HyperDualNumbers.basis,
    HyperDualNumbers.tensor, HyperDualNumbers.product, Hypercomplex.tensorOfBilin,
    HyperDualNumbers.identity, OpenTanuki.vecOfMatrix, finProdFinEquiv_symm_apply,
    eval_diagonalPolynomial_sum, LinearMap.mul_apply', LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.compr₂_apply,
    LinearMap.restrictScalars_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Hypercomplex.associatorMap_apply, Hypercomplex.quaternionMap,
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
/-- Let `R` be a commutative ring of characteristic `2`. Then the hyper-dual norm and hyper-dual
squaring give values with the same coordinates at inputs with the same coordinates. -/
theorem coords_E08 (R : Type*) [CommRing R] [CharP R 2] (x : Fin 4 → R) (k : Fin 4) :
    eval x (hyperDualNorm R k) =
      eval x (hyperDualSquaring R k) := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  rw [← correct_M003695 R x k, ← correct_M001043 R x k]
  simp only [program_M003695, program_M001043]
  all_goals fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  all_goals first | linear_combination (0) * h2 | linear_combination ((-1) * (x 0 * x 1)) * h2 | linear_combination ((-1) * (x 0 * x 2)) * h2 | linear_combination ((-2) * (x 1 * x 2)) * h2

/-- Let `R` be a commutative ring of characteristic `2`. Then the hyper-dual norm and hyper-dual
squaring give values with the same coordinates at inputs with the same coordinates. -/
theorem main (R : Type*) [CommRing R] [CharP R 2] (x : Fin 4 → R) (k : Fin 4) :
    eval x (hyperDualNorm R k) =
      eval x (hyperDualSquaring R k) :=
  coords_E08 R x k

end

end HyperDualNumbers.R013485
