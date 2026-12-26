import Catalogue.CliffordAlgebras
import Catalogue.Maps.CliffordCommutator
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Bilinear
import OpenTanuki.Tensor.Flattening

/-! Over every field of characteristic other than 2, the Clifford commutator for `p = 0` and `q = 4`
has tensor rank at least 15. The rank of each flattening of a tensor is at most its tensor rank, and
a square submatrix of size 15 of the third flattening of the coordinate tensor has an integer
inverse up to the factor 2, which is nonzero in these fields. The entries are products of basis
vectors, which `simp` computes from the structure constants of the algebra, and `decide` checks the
integer identity of the certificate. -/

namespace CliffordAlgebras.R014120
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
def pairs : Fin 15 → Fin 16 × Fin 16 := ![(1, 2), (1, 3), (1, 4), (1, 5), (1, 8), (1, 9), (1, 14),
    (1, 15), (2, 3), (2, 4), (2, 8), (2, 15), (4, 8), (4, 15), (8, 15)]

/-- The coordinates of these products, one row for each pair. -/
def W : Fin 15 → Fin 16 → ℤ := ![![0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, (-2), 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0,
    0, 0, (-2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-2), 0], ![0, 2, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0], ![0, 0, 0,
    0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]]

-- one list of simp arguments serves every product
set_option linter.unusedSimpArgs false in
-- `simp` closes most products itself, which may leave `norm_num` nothing to do
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
-- every product is evaluated from the definitions, which takes long for many products
set_option maxHeartbeats 2400000 in
/-- The products of the pairs of basis vectors, read from the structure constants. -/
theorem products (F : Type*) [Field F] (t : Fin 15) :
    (fun o => (fun i j k => (Catalogue.CliffordAlgebras.tensor 0 4 F) i j k -
        (Catalogue.CliffordAlgebras.tensor 0 4 F) j i k : Tensor 16 16 16 F) (pairs t).1 (pairs t).2
        o) = fun o => ((W t o : ℤ) : F) := by
  fin_cases t <;> funext o <;> fin_cases o <;>
    simp +decide [pairs, W, bilinearTensor, LinearMap.mul_apply', LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.flip_apply,
        LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Catalogue.StructAlg.basis_repr,
        Catalogue.StructAlg.basis_mul_basis_apply, Catalogue.StructAlg.sub_apply,
        Catalogue.StructAlg.add_apply, Catalogue.StructAlg.neg_apply,
        Catalogue.StructAlg.smul_apply, Pi.basisFun_apply, Pi.basisFun_repr, Pi.single_apply,
        Module.Basis.coe_ofEquivFun, Module.Basis.ofEquivFun_repr_apply,
        Catalogue.cliffordCommutator, Catalogue.CliffordAlgebras.basis,
        Catalogue.CliffordAlgebras.tensor, Catalogue.CliffordAlgebras.sign, OpenTanuki.Tensor,
        OpenTanuki.vecOfMatrix, finProdFinEquiv_symm_apply, LinearMap.restrictScalars_apply,
        map_sub, map_add, map_neg, Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_neg, Pi.sub_apply,
        Pi.add_apply, Pi.neg_apply, StructAlg.sub_apply, StructAlg.add_apply, StructAlg.neg_apply,
        Fin.divNat, Fin.modNat, Fin.sum_univ_succ, diagonalPolynomial, OpenTanuki.bilinearTensor,
        Fin.castAdd, Fin.natAdd]
  all_goals norm_num

def c0rows : Fin 15 → Fin 16 := ![3, 2, 5, 4, 9, 8, 15, 14, 1, 6, 10, 13, 12, 11, 7]
def c0cols : Fin 15 → Fin 15 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
def c0B : Fin 15 → Fin 15 → ℤ := ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, (-1), 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0,
    (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0,
    0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0,
    0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1]]

/-- The certificate in the third flattening, whose matrix `B` inverts the submatrix up to the factor
`2`. -/
theorem c0_le (F : Type*) [Field F] (hd : ((2 : ℤ) : F) ≠ 0) :
    15 ≤ tensorRank ((fun i j k => (Catalogue.CliffordAlgebras.tensor 0 4 F) i j k -
        (Catalogue.CliffordAlgebras.tensor 0 4 F) j i k : Tensor 16 16 16 F)) := by
  refine (le_rank_of_int _ c0rows (fun z => pairs (c0cols z)) (fun x z => W (c0cols z) (c0rows x))
      c0B 2 (fun x z => ?_) (by decide +kernel) hd).trans (rank_flatThird_le _)
  have h := congrFun (products F (c0cols z)) (c0rows x)
  exact h

/-- Over every field of characteristic other than 2, the Clifford commutator for `p = 0` and `q = 4`
has tensor rank at least 15. -/
theorem main (R : Type) [Field R] (hchar2 : (2 : R) ≠ 0) :
    15 ≤ OpenTanuki.bilinearRank (Catalogue.cliffordCommutator 0 4 R) := by
  rw [show OpenTanuki.bilinearRank (Catalogue.cliffordCommutator 0 4 R) = tensorRank (fun i j k =>
      (Catalogue.CliffordAlgebras.tensor 0 4 R) i j k - (Catalogue.CliffordAlgebras.tensor 0 4 R) j
      i k : Tensor 16 16 16 R) from OpenTanuki.Phase1.bilinearRank_structAlg_commutator
      (Catalogue.CliffordAlgebras.tensor 0 4 R)]
  refine c0_le R ?_
  rw [show ((2 : ℤ) : R) = (2 : R) by norm_num]
  exact hchar2

end CliffordAlgebras.R014120