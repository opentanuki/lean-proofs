import OpenTanuki.AlgebraicGroups.Classical
import Catalogue.GeneralLinearLieAlgebras
import Catalogue.SpecialLinearLieAlgebras
import Catalogue.OrthogonalLieAlgebras
import Catalogue.Sl2LieAlgebra
import Catalogue.Sl3LieAlgebra
import Catalogue.Sl4LieAlgebra
import Catalogue.So3LieAlgebra

/-! The catalogue's general linear, special linear, and orthogonal Lie algebras, in their bases, are
the Lie algebras of the general linear group, the special linear group, and, over a field in which
`2 ≠ 0`, the orthogonal and special orthogonal groups. The special linear Lie algebra `sl_n(F)` has
dimension `n² - 1`. -/

namespace OpenTanuki.AlgebraicGroups

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

namespace MatrixAlgGroup

section CatalogueLie

open Catalogue

/-- `gl_n(R)` in its basis of matrix units is the Lie algebra of the general linear group. -/
noncomputable def generalLinearLieEquiv (n : ℕ) (R : Type u) [CommRing R] :
    GeneralLinearLieAlgebras n R ≃ₗ⁅R⁆ (generalLinear.{u, u} R n).lieAlgebra R :=
  lieEquivOfCommutators
    (StructAlg.mul_self_of_commutator _ GeneralLinearLieAlgebras.tensor_commutator
      (MatrixAlgebras.basis n R).linearIndependent)
    (StructAlg.leibniz_of_commutator _ GeneralLinearLieAlgebras.tensor_commutator
      (MatrixAlgebras.basis n R).linearIndependent)
    _ (MatrixAlgebras.basis n R) GeneralLinearLieAlgebras.tensor_commutator
    (MatrixAlgebras.basis n R).linearIndependent
    (fun _ => by rw [lieAlgebra_generalLinear]; exact LieSubalgebra.mem_top _)
    (fun X _ => ⟨_, (MatrixAlgebras.basis n R).sum_repr X⟩)

/-- The isomorphism `generalLinearLieEquiv` sends `E_{i+1, j+1}` to the matrix unit. -/
theorem generalLinearLieEquiv_basis (n : ℕ) (R : Type u) [CommRing R] (i j : Fin n) :
    ((generalLinearLieEquiv n R (GeneralLinearLieAlgebras.basis n R (finProdFinEquiv (i, j))) :
      (generalLinear.{u, u} R n).lieAlgebra R) : Matrix (Fin n) (Fin n) R) = Matrix.single i j 1 :=
  (lieEquivOfCommutators_basis _ _ _ _ _ _ _ _ _).trans (MatrixAlgebras.basis_apply n R i j)

private theorem trace_slBasis {n k : ℕ} (hk : k < n * n - 1) : (Tensor.slBasis n k).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag]
  by_cases hkm : k < (Tensor.offDiagonalPositions n).length
  · refine Finset.sum_eq_zero fun a _ => ?_
    rw [SpecialLinearLieAlgebras.slBasis_of_lt hkm, ite_eq_right_iff]
    rintro ⟨h1, h2⟩
    exact absurd (h1.symm.trans h2) (SpecialLinearLieAlgebras.offDiag_ne hkm)
  · have hm := SpecialLinearLieAlgebras.length_offDiag n
    have hi : k - (Tensor.offDiagonalPositions n).length + 1 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        simp at hk
      · have : n * n - 1 = n * n - n + (n - 1) := by
          have := Nat.le_mul_self n
          omega
        omega
    have key : ∀ a : Fin n, Tensor.slBasis n k a a =
        (if a = ⟨k - (Tensor.offDiagonalPositions n).length, by omega⟩ then 1 else 0) -
          (if a = ⟨k - (Tensor.offDiagonalPositions n).length + 1, hi⟩ then 1 else 0) := by
      intro a
      rw [SpecialLinearLieAlgebras.slBasis_of_ge (Nat.le_of_not_lt hkm)]
      simp only [Fin.ext_iff]
      split_ifs <;> omega
    rw [Finset.sum_congr rfl fun a _ => key a, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp

private theorem trace_basisMatrix (n : ℕ) (F : Type*) [Field F] (k : Fin (n * n - 1)) :
    (SpecialLinearLieAlgebras.basisMatrix n F k).trace = 0 := by
  have h := AddMonoidHom.map_trace (Int.castRingHom F) (Tensor.slBasis n k)
  rw [trace_slBasis k.2, map_zero] at h
  exact h.symm

/-- The special linear Lie algebra `sl_n(F)` has dimension `n² - 1`. -/
theorem finrank_sl (n : ℕ) (F : Type*) [Field F] :
    Module.finrank F (LieAlgebra.SpecialLinear.sl (Fin n) F) = n * n - 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin n) F F)
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hrn
  change Module.finrank F (LinearMap.ker (Matrix.traceLinearMap (Fin n) F F)) = n * n - 1
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    omega
  · have htop : LinearMap.range (Matrix.traceLinearMap (Fin n) F F) = ⊤ := by
      refine LinearMap.range_eq_top.mpr fun c => ⟨Matrix.single ⟨0, h0⟩ ⟨0, h0⟩ c, ?_⟩
      simp [Matrix.trace_single_eq_same]
    rw [htop, finrank_top, Module.finrank_self] at hrn
    omega

private theorem specialLinear_hmem (n : ℕ) (F : Type u) [Field F] (k : Fin (n * n - 1)) :
    SpecialLinearLieAlgebras.basisMatrix n F k ∈ (specialLinear.{u, u} F n).lieAlgebra F := by
  rw [lieAlgebra_specialLinear]
  exact trace_basisMatrix n F k

/-- `sl_n(F)` in the catalogue's basis is the Lie algebra of the special linear group. -/
noncomputable def specialLinearLieEquiv (n : ℕ) (F : Type u) [Field F] :
    SpecialLinearLieAlgebras n F ≃ₗ⁅F⁆ (specialLinear.{u, u} F n).lieAlgebra F :=
  lieEquivOfCommutators
    (StructAlg.mul_self_of_commutator (SpecialLinearLieAlgebras.basisMatrix n F)
      SpecialLinearLieAlgebras.slBracket_commutator
      SpecialLinearLieAlgebras.basisMatrix_linearIndependent)
    (StructAlg.leibniz_of_commutator (SpecialLinearLieAlgebras.basisMatrix n F)
      SpecialLinearLieAlgebras.slBracket_commutator
      SpecialLinearLieAlgebras.basisMatrix_linearIndependent)
    _ (SpecialLinearLieAlgebras.basisMatrix n F) SpecialLinearLieAlgebras.slBracket_commutator
    SpecialLinearLieAlgebras.basisMatrix_linearIndependent (specialLinear_hmem n F)
    (exists_sum_eq_of_finrank _ _ SpecialLinearLieAlgebras.basisMatrix_linearIndependent
      (specialLinear_hmem n F) (by
        rw [← finrank_sl n F, lieAlgebra_specialLinear]
        rfl))

/-- The isomorphism `specialLinearLieEquiv` sends the `k`-th basis element of `sl_n(F)` to the
`k`-th basis matrix. -/
theorem specialLinearLieEquiv_basis (n : ℕ) (F : Type u) [Field F] (k : Fin (n * n - 1)) :
    ((specialLinearLieEquiv n F (SpecialLinearLieAlgebras.basis n F k) :
      (specialLinear.{u, u} F n).lieAlgebra F) : Matrix (Fin n) (Fin n) F) =
        SpecialLinearLieAlgebras.basisMatrix n F k :=
  lieEquivOfCommutators_basis _ _ _ _ _ _ _ _ _

private theorem orthogonal_hmem (n : ℕ) (F : Type u) [Field F] (k : Fin (n * (n - 1) / 2)) :
    OrthogonalLieAlgebras.basisMatrix n F k ∈
      (formIsometry.{u, u} (1 : Matrix (Fin n) (Fin n) F)).lieAlgebra F := by
  rw [lieAlgebra_formIsometry_one, LieAlgebra.Orthogonal.mem_so]
  exact OrthogonalLieAlgebras.basisMatrix_transpose k

private theorem orthogonal_hspan (n : ℕ) (F : Type u) [Field F] (h2 : (2 : F) ≠ 0)
    (X : Matrix (Fin n) (Fin n) F)
    (hX : X ∈ (formIsometry.{u, u} (1 : Matrix (Fin n) (Fin n) F)).lieAlgebra F) :
    ∃ c : Fin (n * (n - 1) / 2) → F, ∑ a, c a • OrthogonalLieAlgebras.basisMatrix n F a = X := by
  rw [lieAlgebra_formIsometry_one, LieAlgebra.Orthogonal.mem_so] at hX
  refine ⟨OrthogonalLieAlgebras.coord n F X, OrthogonalLieAlgebras.sum_coord_smul_basisMatrix X hX
    fun i => ?_⟩
  have hi := congrFun (congrFun hX i) i
  rw [Matrix.transpose_apply, Matrix.neg_apply, eq_neg_iff_add_eq_zero, ← two_mul] at hi
  exact (mul_eq_zero.mp hi).resolve_left h2

/-- Over a field in which `2 ≠ 0`, `so_n(F)` in the catalogue's basis is the Lie algebra of the
orthogonal group `O_n`. -/
noncomputable def orthogonalLieEquiv (n : ℕ) (F : Type u) [Field F] (h2 : (2 : F) ≠ 0) :
    OrthogonalLieAlgebras n F ≃ₗ⁅F⁆
      (formIsometry.{u, u} (1 : Matrix (Fin n) (Fin n) F)).lieAlgebra F :=
  lieEquivOfCommutators
    (StructAlg.mul_self_of_commutator (OrthogonalLieAlgebras.basisMatrix n F)
      OrthogonalLieAlgebras.tensor_commutator OrthogonalLieAlgebras.basisMatrix_linearIndependent)
    (StructAlg.leibniz_of_commutator (OrthogonalLieAlgebras.basisMatrix n F)
      OrthogonalLieAlgebras.tensor_commutator OrthogonalLieAlgebras.basisMatrix_linearIndependent)
    _ (OrthogonalLieAlgebras.basisMatrix n F) OrthogonalLieAlgebras.tensor_commutator
    OrthogonalLieAlgebras.basisMatrix_linearIndependent (orthogonal_hmem n F)
    (orthogonal_hspan n F h2)

/-- The isomorphism `orthogonalLieEquiv` sends the basis element `A_ij` to `E_ij - E_ji`. -/
theorem orthogonalLieEquiv_basis (n : ℕ) (F : Type u) [Field F] (h2 : (2 : F) ≠ 0)
    (k : Fin (n * (n - 1) / 2)) :
    ((orthogonalLieEquiv n F h2 (OrthogonalLieAlgebras.basis n F k) :
      (formIsometry.{u, u} (1 : Matrix (Fin n) (Fin n) F)).lieAlgebra F) :
        Matrix (Fin n) (Fin n) F) = OrthogonalLieAlgebras.basisMatrix n F k :=
  lieEquivOfCommutators_basis _ _ _ _ _ _ _ _ _

private theorem special_orthogonal_eq (n : ℕ) (F : Type u) [Field F] (h2 : (2 : F) ≠ 0) :
    (specialFormIsometry.{u, u} (1 : Matrix (Fin n) (Fin n) F)).lieAlgebra F =
      (formIsometry.{u, u} (1 : Matrix (Fin n) (Fin n) F)).lieAlgebra F :=
  lieAlgebra_specialFormIsometry_eq (1 : Matrix (Fin n) (Fin n) F) F
    (by rw [Matrix.det_one]; exact isUnit_one) (mul_right_injective₀ h2)

/-- Over a field in which `2 ≠ 0`, `so_n(F)` in the catalogue's basis is the Lie algebra of the
special orthogonal group `SO_n`. -/
noncomputable def specialOrthogonalLieEquiv (n : ℕ) (F : Type u) [Field F] (h2 : (2 : F) ≠ 0) :
    OrthogonalLieAlgebras n F ≃ₗ⁅F⁆
      (specialFormIsometry.{u, u} (1 : Matrix (Fin n) (Fin n) F)).lieAlgebra F :=
  lieEquivOfCommutators
    (StructAlg.mul_self_of_commutator (OrthogonalLieAlgebras.basisMatrix n F)
      OrthogonalLieAlgebras.tensor_commutator OrthogonalLieAlgebras.basisMatrix_linearIndependent)
    (StructAlg.leibniz_of_commutator (OrthogonalLieAlgebras.basisMatrix n F)
      OrthogonalLieAlgebras.tensor_commutator OrthogonalLieAlgebras.basisMatrix_linearIndependent)
    _ (OrthogonalLieAlgebras.basisMatrix n F) OrthogonalLieAlgebras.tensor_commutator
    OrthogonalLieAlgebras.basisMatrix_linearIndependent
    (fun k => (special_orthogonal_eq n F h2).symm ▸ orthogonal_hmem n F k)
    (fun X hX => orthogonal_hspan n F h2 X ((special_orthogonal_eq n F h2) ▸ hX))

/-- The Lie algebra of `GL_n` over `R` is `gl_n(R)`. -/
noncomputable def lieAlgebraEquiv_generalLinear (n : ℕ) (R : Type u) [CommRing R] :
    (generalLinear.{u, u} R n).lieAlgebra R ≃ₗ⁅R⁆ GeneralLinearLieAlgebras n R :=
  (generalLinearLieEquiv n R).symm

/-- The Lie algebra of `SL_n` over `F` is `sl_n(F)`. -/
noncomputable def lieAlgebraEquiv_specialLinear (n : ℕ) (F : Type u) [Field F] :
    (specialLinear.{u, u} F n).lieAlgebra F ≃ₗ⁅F⁆ SpecialLinearLieAlgebras n F :=
  (specialLinearLieEquiv n F).symm

/-- The Lie algebra of `SL_2` over `F` is `sl_2(F)`. -/
noncomputable def lieAlgebraEquiv_specialLinear_two (F : Type u) [Field F] :
    (specialLinear.{u, u} F 2).lieAlgebra F ≃ₗ⁅F⁆ Sl2LieAlgebra F :=
  lieAlgebraEquiv_specialLinear 2 F

/-- The Lie algebra of `SL_3` over `F` is `sl_3(F)`. -/
noncomputable def lieAlgebraEquiv_specialLinear_three (F : Type u) [Field F] :
    (specialLinear.{u, u} F 3).lieAlgebra F ≃ₗ⁅F⁆ Sl3LieAlgebra F :=
  lieAlgebraEquiv_specialLinear 3 F

/-- The Lie algebra of `SL_4` over `F` is `sl_4(F)`. -/
noncomputable def lieAlgebraEquiv_specialLinear_four (F : Type u) [Field F] :
    (specialLinear.{u, u} F 4).lieAlgebra F ≃ₗ⁅F⁆ Sl4LieAlgebra F :=
  lieAlgebraEquiv_specialLinear 4 F

/-- The Lie algebra of `O_n` over a field `F` with `2 ≠ 0` is `so_n(F)`. -/
noncomputable def lieAlgebraEquiv_orthogonal (n : ℕ) (F : Type u) [Field F] (h2 : (2 : F) ≠ 0) :
    (formIsometry.{u, u} (1 : Matrix (Fin n) (Fin n) F)).lieAlgebra F ≃ₗ⁅F⁆
      OrthogonalLieAlgebras n F :=
  (orthogonalLieEquiv n F h2).symm

/-- The Lie algebra of `SO_n` over a field `F` with `2 ≠ 0` is `so_n(F)`. -/
noncomputable def lieAlgebraEquiv_specialOrthogonal (n : ℕ) (F : Type u) [Field F]
    (h2 : (2 : F) ≠ 0) :
    (specialFormIsometry.{u, u} (1 : Matrix (Fin n) (Fin n) F)).lieAlgebra F ≃ₗ⁅F⁆
      OrthogonalLieAlgebras n F :=
  (specialOrthogonalLieEquiv n F h2).symm

/-- The integer matrices `[e_a]×` of the basis `L_1, L_2, L_3` of `so(3)`, with `[u]× v = u × v`. -/
def so3Matrix : Fin 3 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![!![0, 0, 0; 0, 0, -1; 0, 1, 0], !![0, 0, 1; 0, 0, 0; -1, 0, 0], !![0, -1, 0; 1, 0, 0; 0, 0, 0]]

theorem so3Matrix_commutator (a b : Fin 3) :
    ∑ c, So3LieAlgebra.tensor ℤ a b c • so3Matrix c = so3Matrix a * so3Matrix b -
      so3Matrix b * so3Matrix a := by
  revert a b
  decide

private theorem so3_tensor_cast {R : Type*} [CommRing R] (a b c : Fin 3) :
    So3LieAlgebra.tensor R a b c = (So3LieAlgebra.tensor ℤ a b c : R) := by
  simp only [So3LieAlgebra.tensor]
  split_ifs <;> simp

private theorem so3_mem {R : Type u} [CommRing R] (h2 : IsLeftRegular (2 : R))
    (X : Matrix (Fin 3) (Fin 3) R) :
    X ∈ (specialFormIsometry.{u, u} (1 : Matrix (Fin 3) (Fin 3) R)).lieAlgebra R ↔ Xᵀ = -X := by
  rw [lieAlgebra_specialFormIsometry_eq _ R (by rw [Matrix.det_one]; exact isUnit_one) h2,
    lieAlgebra_formIsometry_one, LieAlgebra.Orthogonal.mem_so]

private theorem so3_hspan {R : Type u} [CommRing R] (h2 : IsLeftRegular (2 : R))
    (X : Matrix (Fin 3) (Fin 3) R)
    (hX : X ∈ (specialFormIsometry.{u, u} (1 : Matrix (Fin 3) (Fin 3) R)).lieAlgebra R) :
    ∃ c : Fin 3 → R, ∑ a, c a • (so3Matrix a).map (Int.cast : ℤ → R) = X := by
  rw [so3_mem h2] at hX
  have hs : ∀ i j, X j i = -X i j := fun i j => congrFun (congrFun hX i) j
  have hd : ∀ i, X i i = 0 := fun i => h2 (by
    change 2 * X i i = 2 * 0
    rw [mul_zero, two_mul]
    nth_rw 2 [hs i i]
    exact add_neg_cancel _)
  refine ⟨![X 2 1, X 0 2, X 1 0], ?_⟩
  have e10 := hs 0 1
  have e20 := hs 0 2
  have e21 := hs 1 2
  have d0 := hd 0
  have d1 := hd 1
  have d2 := hd 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so3Matrix, Fin.sum_univ_succ, e10, e20, e21, d0, d1, d2]

private theorem so3_entries {R : Type*} [CommRing R] (a b : Fin 3) :
    (so3Matrix a).map (Int.cast : ℤ → R) (![2, 0, 1] b) (![1, 2, 0] b) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [so3Matrix]

/-- When `2` is not a zero divisor in `R`, `so(3)_R` in its basis `L_a` is the Lie algebra of
`SO(3)`, sending `L_a` to the alternating matrix `[e_a]×`. -/
noncomputable def so3LieEquiv (R : Type u) [CommRing R] (h2 : IsLeftRegular (2 : R)) :
    So3LieAlgebra R ≃ₗ⁅R⁆
      (specialFormIsometry.{u, u} (1 : Matrix (Fin 3) (Fin 3) R)).lieAlgebra R :=
  lieEquivOfCommutators So3LieAlgebra.mul_self So3LieAlgebra.leibniz _
    (fun c => (so3Matrix c).map (Int.cast : ℤ → R))
    (commutator_map_intCast _ so3_tensor_cast so3Matrix so3Matrix_commutator)
    (linearIndependent_of_entries _ (fun b => (![2, 0, 1] b, ![1, 2, 0] b)) so3_entries)
    (fun c => (so3_mem h2 _).mpr (by
      ext i j
      fin_cases c <;> fin_cases i <;> fin_cases j <;> simp [so3Matrix]))
    (so3_hspan h2)

/-- The isomorphism `so3LieEquiv` sends `L_a` to the alternating matrix `[e_a]×`. -/
theorem so3LieEquiv_basis (R : Type u) [CommRing R] (h2 : IsLeftRegular (2 : R)) (c : Fin 3) :
    ((so3LieEquiv R h2 (So3LieAlgebra.basis R c) :
      (specialFormIsometry.{u, u} (1 : Matrix (Fin 3) (Fin 3) R)).lieAlgebra R) :
        Matrix (Fin 3) (Fin 3) R) = (so3Matrix c).map (Int.cast : ℤ → R) :=
  lieEquivOfCommutators_basis _ _ _ _ _ _ _ _ _

/-- The Lie algebra of `SO(3)` over a commutative ring `R` in which `2` is not a zero divisor is
`so(3)_R`, with `L_a` the alternating matrix `[e_a]×`. -/
noncomputable def lieAlgebraEquiv_specialOrthogonal_three (R : Type u) [CommRing R]
    (h2 : IsLeftRegular (2 : R)) :
    (specialFormIsometry.{u, u} (1 : Matrix (Fin 3) (Fin 3) R)).lieAlgebra R ≃ₗ⁅R⁆
      So3LieAlgebra R :=
  (so3LieEquiv R h2).symm

/-- The inverse of `lieAlgebraEquiv_specialOrthogonal_three` sends the basis element `L_a` of
`so(3)_R` to the alternating matrix `[e_a]×`. -/
theorem lieAlgebraEquiv_specialOrthogonal_three_basis (R : Type u) [CommRing R]
    (h2 : IsLeftRegular (2 : R)) (c : Fin 3) :
    (((lieAlgebraEquiv_specialOrthogonal_three R h2).symm (So3LieAlgebra.basis R c) :
      (specialFormIsometry.{u, u} (1 : Matrix (Fin 3) (Fin 3) R)).lieAlgebra R) :
        Matrix (Fin 3) (Fin 3) R) = (so3Matrix c).map (Int.cast : ℤ → R) :=
  so3LieEquiv_basis R h2 c

end CatalogueLie

end MatrixAlgGroup

end OpenTanuki.AlgebraicGroups
