import Catalogue.Maps.QuaternionicInnerProduct
import Catalogue.Quaternions
import OpenTanuki.Bilinear
import OpenTanuki.Tensor.Flattening

/-! Over every field, the quaternionic inner product for `n = 2` has tensor rank at least 8. The
rank of each flattening of a tensor is at most its tensor rank, and a square submatrix of size 8 of
the first flattening of the coordinate tensor has an integer inverse. The entries are products of
basis vectors, which `simp` computes from the definitions of the map and of its spaces, and `decide`
checks the integer identity of the certificate. -/

namespace Quaternions.R013723
open OpenTanuki Catalogue

/-- A square submatrix of a matrix over a field `F` whose entries are the images of an integer matrix
`A`, together with an integer matrix `B` such that `A B` is `d` times the identity and `d ≠ 0` in
`F`, shows that the matrix has rank at least the size of the submatrix. -/
theorem le_rank_of_int {ι κ F : Type*} [Fintype κ] [Field F] {q : ℕ} (M : Matrix ι κ F)
    (rows : Fin q → ι) (cols : Fin q → κ) (A B : Fin q → Fin q → ℤ) (d : ℤ)
    (hM : ∀ x z, M (rows x) (cols z) = A x z)
    (hB : ∀ x y, ∑ z, A x z * B z y = if x = y then d else 0) (hd : (d : F) ≠ 0) :
    q ≤ M.rank := by
  refine le_rank_of_mul_submatrix_eq_one M rows cols (Matrix.of fun z y => (d : F)⁻¹ * B z y) ?_
  ext x y
  have h := congrArg (fun t : ℤ => (t : F)) (hB x y)
  simp only [Int.cast_sum, Int.cast_mul] at h
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.of_apply, hM, Matrix.one_apply]
  calc ∑ z, (A x z : F) * ((d : F)⁻¹ * B z y) = (d : F)⁻¹ * ∑ z, (A x z : F) * B z y := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
    _ = if x = y then 1 else 0 := by
        rw [h]; split_ifs <;> simp [hd]

/-- The pairs of basis vectors whose products the certificates read. -/
def pairs : Fin 16 → Fin 8 × Fin 8 := ![(0, 0), (0, 4), (1, 0), (1, 4), (2, 0), (2, 4), (3, 0), (3,
    4), (4, 0), (4, 4), (5, 0), (5, 4), (6, 0), (6, 4), (7, 0), (7, 4)]

/-- The coordinates of these products, one row for each pair. -/
def W : Fin 16 → Fin 4 → ℤ := ![![1, 0, 0, 0], ![0, 0, 0, 0], ![0, (-1), 0, 0], ![0, 0, 0, 0], ![0,
    0, (-1), 0], ![0, 0, 0, 0], ![0, 0, 0, (-1)], ![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0,
    0, 0, 0], ![0, (-1), 0, 0], ![0, 0, 0, 0], ![0, 0, (-1), 0], ![0, 0, 0, 0], ![0, 0, 0, (-1)]]

-- one list of simp arguments serves every product
set_option linter.unusedSimpArgs false in
-- `simp` closes most products itself, which may leave `norm_num` nothing to do
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
-- every product is evaluated from the definitions, which takes long for many products
set_option maxHeartbeats 640000 in
/-- The products of the pairs of basis vectors, read from the definitions. -/
theorem products (F : Type*) [Field F] (t : Fin 16) :
    (fun o => bilinearTensor (Pi.basisFun F (Fin 8)) (Pi.basisFun F (Fin 8))
        (Catalogue.Quaternions.basis F) (Catalogue.quaternionicInnerProduct 2 F) (pairs t).1 (pairs
        t).2 o) = fun o => ((W t o : ℤ) : F) := by
  fin_cases t <;> funext o <;> fin_cases o <;>
    simp +decide [pairs, W, bilinearTensor, LinearMap.mul_apply', LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.flip_apply,
        LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Catalogue.StructAlg.basis_repr,
        Catalogue.StructAlg.basis_mul_basis_apply, Catalogue.StructAlg.sub_apply,
        Catalogue.StructAlg.add_apply, Catalogue.StructAlg.neg_apply,
        Catalogue.StructAlg.smul_apply, Pi.basisFun_apply, Pi.basisFun_repr, Pi.single_apply,
        Module.Basis.coe_ofEquivFun, Module.Basis.ofEquivFun_repr_apply,
        Catalogue.quaternionicInnerProduct, Catalogue.QuaternionicInnerProduct.component,
        Catalogue.quaternionConjugation, Catalogue.Quaternions.basis, OpenTanuki.Decomposition.zero,
        OpenTanuki.Tensor, QuaternionAlgebra.basisOneIJK, OpenTanuki.vecOfMatrix,
        finProdFinEquiv_symm_apply, LinearMap.restrictScalars_apply, map_sub, map_add, map_neg,
        Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
        StructAlg.sub_apply, StructAlg.add_apply, StructAlg.neg_apply, Fin.divNat, Fin.modNat,
        Fin.sum_univ_succ, diagonalPolynomial, OpenTanuki.bilinearTensor, Fin.castAdd, Fin.natAdd]
  all_goals norm_num

def c0rows : Fin 8 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6, 7]
def c0ins : Fin 8 → Fin 8 := ![0, 0, 0, 0, 4, 4, 4, 4]
def c0outs : Fin 8 → Fin 4 := ![0, 1, 2, 3, 0, 1, 2, 3]
def c0idx : Fin 8 → Fin 8 → Fin 16 := ![![0, 0, 0, 0, 1, 1, 1, 1], ![2, 2, 2, 2, 3, 3, 3, 3], ![4,
    4, 4, 4, 5, 5, 5, 5], ![6, 6, 6, 6, 7, 7, 7, 7], ![8, 8, 8, 8, 9, 9, 9, 9], ![10, 10, 10, 10,
    11, 11, 11, 11], ![12, 12, 12, 12, 13, 13, 13, 13], ![14, 14, 14, 14, 15, 15, 15, 15]]
def c0B : Fin 8 → Fin 8 → ℤ := ![![1, 0, 0, 0, 0, 0, 0, 0], ![0, (-1), 0, 0, 0, 0, 0, 0], ![0, 0,
    (-1), 0, 0, 0, 0, 0], ![0, 0, 0, (-1), 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0,
    (-1), 0, 0], ![0, 0, 0, 0, 0, 0, (-1), 0], ![0, 0, 0, 0, 0, 0, 0, (-1)]]

/-- The certificate in the first flattening, whose matrix `B` inverts the submatrix up to the factor
`1`. -/
theorem c0_le (F : Type*) [Field F] (hd : ((1 : ℤ) : F) ≠ 0) :
    8 ≤ tensorRank (bilinearTensor (Pi.basisFun F (Fin 8)) (Pi.basisFun F (Fin 8))
        (Catalogue.Quaternions.basis F) (Catalogue.quaternionicInnerProduct 2 F)) := by
  refine (le_rank_of_int _ c0rows (fun z => (c0ins z, c0outs z)) (fun x z => W (c0idx x z) (c0outs
      z)) c0B 1 (fun x z => ?_) (by decide +kernel) hd).trans (rank_flatFirst_le _)
  have hp : pairs (c0idx x z) = (c0rows x, c0ins z) := by
    revert x z; decide +kernel
  have h := congrFun (products F (c0idx x z)) (c0outs z)
  rw [hp] at h
  exact h

/-- Over every field, the quaternionic inner product for `n = 2` has tensor rank at least 8. -/
theorem main (R : Type) [Field R] :
    8 ≤ OpenTanuki.bilinearRank (Catalogue.quaternionicInnerProduct 2 R) := by
  rw [OpenTanuki.bilinearRank_eq (Pi.basisFun R (Fin 8)) (Pi.basisFun R (Fin 8))
      (Catalogue.Quaternions.basis R)]
  refine c0_le R ?_
  simp

end Quaternions.R013723