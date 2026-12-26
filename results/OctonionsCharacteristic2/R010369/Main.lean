import Catalogue.OctonionsCharacteristic2
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Bilinear
import OpenTanuki.Tensor.Flattening

/-! Over every field of characteristic 2, the octonion commutator in characteristic 2 has tensor
rank at least 7. The rank of each flattening of a tensor is at most its tensor rank, and a square
submatrix of size 7 of the third flattening of the coordinate tensor has an integer inverse. The
entries are products of basis vectors, which `simp` computes from the structure constants of the
algebra, and `decide` checks the integer identity of the certificate. -/

namespace OctonionsCharacteristic2.R010369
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
def pairs : Fin 7 → Fin 8 × Fin 8 := ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 4)]

/-- The coordinates of these products, one row for each pair. -/
def W : Fin 7 → Fin 8 → ℤ := ![![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1,
    0, 0, 0, 0], ![0, 0, 0, 0, (-1), 0, 0, 0], ![0, 0, 0, 0, 0, (-1), 0, 0], ![0, 0, 0, 0, 0, 0,
    (-1), 0], ![1, 0, 0, 0, 0, 0, 0, (-1)]]

-- one list of simp arguments serves every product
set_option linter.unusedSimpArgs false in
-- `simp` closes most products itself, which may leave `norm_num` nothing to do
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
-- every product is evaluated from the definitions, which takes long for many products
set_option maxHeartbeats 560000 in
/-- The products of the pairs of basis vectors, read from the structure constants. -/
theorem products (F : Type*) [Field F] [CharP F 2] (t : Fin 7) :
    (fun o => (fun i j k => (Catalogue.OctonionsCharacteristic2.tensor F) i j k -
        (Catalogue.OctonionsCharacteristic2.tensor F) j i k : Tensor 8 8 8 F) (pairs t).1 (pairs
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
        Catalogue.octonionCommutatorCharacteristic2, Catalogue.OctonionsCharacteristic2.basis,
        Catalogue.OctonionsCharacteristic2.tensor, Catalogue.OctonionsCharacteristic2.zornProduct,
        Catalogue.Hypercomplex.tensorOfBilin, OpenTanuki.Tensor, cross_apply, dotProduct,
        Fin.sum_univ_succ, OpenTanuki.vecOfMatrix, finProdFinEquiv_symm_apply,
        LinearMap.restrictScalars_apply, Hypercomplex.associatorMap_apply,
        Hypercomplex.quaternionMap, Hypercomplex.structAlgLinear_apply,
        Hypercomplex.diagonalMap_repr, Hypercomplex.diagonalMap_structAlg_apply, map_sub, map_add,
        map_neg, Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_neg, Pi.sub_apply, Pi.add_apply,
        Pi.neg_apply, StructAlg.sub_apply, StructAlg.add_apply, StructAlg.neg_apply, Fin.divNat,
        Fin.modNat, diagonalPolynomial, OpenTanuki.bilinearTensor, Fin.castAdd, Fin.natAdd]
  all_goals norm_num

def c0rows : Fin 7 → Fin 8 := ![1, 2, 3, 4, 5, 6, 0]
def c0cols : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def c0B : Fin 7 → Fin 7 → ℤ := ![![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0,
    0], ![0, 0, 0, (-1), 0, 0, 0], ![0, 0, 0, 0, (-1), 0, 0], ![0, 0, 0, 0, 0, (-1), 0], ![0, 0, 0,
    0, 0, 0, 1]]

/-- The certificate in the third flattening, whose matrix `B` inverts the submatrix up to the factor
`1`. -/
theorem c0_le (F : Type*) [Field F] [CharP F 2] (hd : ((1 : ℤ) : F) ≠ 0) :
    7 ≤ tensorRank ((fun i j k => (Catalogue.OctonionsCharacteristic2.tensor F) i j k -
        (Catalogue.OctonionsCharacteristic2.tensor F) j i k : Tensor 8 8 8 F)) := by
  refine (le_rank_of_int _ c0rows (fun z => pairs (c0cols z)) (fun x z => W (c0cols z) (c0rows x))
      c0B 1 (fun x z => ?_) (by decide +kernel) hd).trans (rank_flatThird_le _)
  have h := congrFun (products F (c0cols z)) (c0rows x)
  exact h

/-- Over every field of characteristic 2, the octonion commutator in characteristic 2 has tensor
rank at least 7. -/
theorem main (F : Type) [Field F] [CharP F 2] :
    7 ≤ OpenTanuki.bilinearRank (Catalogue.octonionCommutatorCharacteristic2 F) := by
  rw [show OpenTanuki.bilinearRank (Catalogue.octonionCommutatorCharacteristic2 F) = tensorRank (fun
      i j k => (Catalogue.OctonionsCharacteristic2.tensor F) i j k -
      (Catalogue.OctonionsCharacteristic2.tensor F) j i k : Tensor 8 8 8 F) from
      OpenTanuki.Phase1.bilinearRank_structAlg_commutator (Catalogue.OctonionsCharacteristic2.tensor
      F)]
  refine c0_le F ?_
  rw [Ne, CharP.intCast_eq_zero_iff F 2]
  decide

end OctonionsCharacteristic2.R010369