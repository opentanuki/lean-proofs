import Catalogue.UpperTriangularMatrixAlgebras
import OpenTanuki.Catalogue.IntegerCertificate
import OpenTanuki.Algebra.RadicalRank
import OpenTanuki.Algebra.NaiveBounds
import Mathlib.Analysis.Complex.Basic

/-! Multiplication of upper triangular `2 × 2` matrices has tensor rank `4` over every field. The four products `x_00 y_00`, `x_00 y_01`, `x_01 y_11` and `x_11 y_11` give the upper bound. For the lower bound, the diagonal is an algebra homomorphism onto `F × F` whose kernel, the strictly upper triangular matrices, is a two-sided ideal of square zero and dimension one; passing to the quotient by a nilpotent ideal lowers the rank by at least twice its dimension, and the quotient `F × F` has rank at least `2`. -/

namespace UpperTriangularMatrixAlgebras.R003797
open OpenTanuki Catalogue Module

/-- The positions `(i, j)`, `i ≤ j`, of the basis matrix units in row-major order. -/
def pos : Fin 3 → Fin 2 × Fin 2 := ![(0, 0), (0, 1), (1, 1)]

theorem pos_le : ∀ i, (pos i).1 ≤ (pos i).2 := by decide

theorem coord_pos : ∀ i, upperCoord 2 (pos i).1 (pos i).2 (pos_le i) = i := by decide

theorem pos_coord : ∀ a c (h : a ≤ c), pos (upperCoord 2 a c h) = (a, c) := by decide

/-- The structure constants `E_ij E_kl = δ_jk E_il` over the integers. -/
def tableZ : Tensor 3 3 3 ℤ := fun i j o =>
  if (pos i).2 = (pos j).1 ∧ (pos i).1 = (pos o).1 ∧ (pos j).2 = (pos o).2 then 1 else 0

/-- The structure tensor in the basis of matrix units is the image of the integer table. -/
theorem structure_eq (R : Type*) [CommRing R] (i j o : Fin (2 * (2 + 1) / 2)) :
    structureTensor (UpperTriangularMatrixAlgebras.basis 2 R) i j o = (tableZ i j o : R) := by
  obtain ⟨a, c, h, rfl⟩ : ∃ a c h, upperCoord 2 a c h = i := ⟨_, _, _, coord_pos i⟩
  obtain ⟨a', c', h', rfl⟩ : ∃ a c h, upperCoord 2 a c h = j := ⟨_, _, _, coord_pos j⟩
  obtain ⟨a'', c'', h'', rfl⟩ : ∃ a c h, upperCoord 2 a c h = o := ⟨_, _, _, coord_pos o⟩
  rw [structureTensor_apply, UpperTriangularMatrixAlgebras.basis_mul_basis]
  simp only [tableZ, pos_coord]
  by_cases hjk : c = a'
  · subst hjk
    by_cases ho : a = a'' ∧ c' = c''
    · obtain ⟨rfl, rfl⟩ := ho
      simp
    · have hne : upperCoord 2 a c' (h.trans h') ≠ upperCoord 2 a'' c'' h'' := by
        intro e
        have := congrArg pos e
        rw [pos_coord, pos_coord] at this
        exact ho (Prod.mk.inj this)
      rw [ite_eq_right (fun h3 => ho ⟨h3.2.1, h3.2.2⟩)]
      simp [hne]
  · rw [ite_eq_right (fun h3 => hjk h3.1)]
    simp [hjk]

/-- The left factors of the decomposition. -/
def leftZ : Fin 4 → Fin 3 → ℤ :=
  ![![1, 0, 0],
    ![1, 0, 0],
    ![0, 1, 0],
    ![0, 0, 1]]

/-- The right factors of the decomposition. -/
def rightZ : Fin 4 → Fin 3 → ℤ :=
  ![![1, 0, 0],
    ![0, 1, 0],
    ![0, 0, 1],
    ![0, 0, 1]]

/-- The output factors of the decomposition. -/
def outZ : Fin 4 → Fin 3 → ℤ :=
  ![![1, 0, 0],
    ![0, 1, 0],
    ![0, 1, 0],
    ![0, 0, 1]]

set_option maxHeartbeats 4000000 in
/-- The integer decomposition with `4` terms. -/
theorem decomp (i j o : Fin 3) : tableZ i j o = ∑ t, leftZ t i * rightZ t j * outZ t o := by
  revert i j o
  decide +kernel

/-- Over every field the rank is at most `4`. -/
theorem rank_le (F : Type) [Field F] :
    bilinearRank (upperTriangularMatrixMultiplication 2 F) ≤ 4 := by
  have e : bilinearRank (upperTriangularMatrixMultiplication 2 F) =
      tensorRank (structureTensor (UpperTriangularMatrixAlgebras.basis 2 F)) :=
    algebraRank_eq _
  have hT : structureTensor (UpperTriangularMatrixAlgebras.basis 2 F) =
      fun i j o => (tableZ i j o : F) := by
    funext i j o
    exact structure_eq F i j o
  rw [e, hT]
  exact tensorRank_le_of_int F tableZ leftZ rightZ outZ decomp

theorem low_zero (F : Type) [Field F] (x : UpperTriangularMatrixAlgebras 2 F) : x.1 1 0 = 0 :=
  x.2 (show (0 : Fin 2) < 1 by decide)

/-- The diagonal of an upper triangular `2 × 2` matrix. -/
def diag (F : Type) [Field F] : UpperTriangularMatrixAlgebras 2 F →ₐ[F] F × F where
  toFun x := (x.1 0 0, x.1 1 1)
  map_one' := by simp
  map_mul' x y := by
    have hx := low_zero F x
    have hy := low_zero F y
    simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
  map_zero' := by simp
  map_add' x y := by simp
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one]
    exact Prod.ext (by simp) (by simp)

theorem diag_apply (F : Type) [Field F] (x : UpperTriangularMatrixAlgebras 2 F) :
    diag F x = (x.1 0 0, x.1 1 1) := rfl

theorem diag_surjective (F : Type) [Field F] : Function.Surjective (diag F) := by
  intro p
  refine ⟨⟨!![p.1, 0; 0, p.2], ?_⟩, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · rw [diag_apply]
    exact Prod.ext rfl rfl

theorem ker_sq (F : Type) [Field F] : RingHom.ker (diag F) * RingHom.ker (diag F) = ⊥ := by
  refine le_bot_iff.mp (Ideal.mul_le.mpr fun x hx y hy => ?_)
  rw [RingHom.mem_ker] at hx hy
  have hx' : diag F x = 0 := hx
  have hy' : diag F y = 0 := hy
  rw [diag_apply, Prod.mk_eq_zero] at hx' hy'
  rw [Ideal.mem_bot]
  apply Subtype.ext
  have hx0 := low_zero F x
  have hy0 := low_zero F y
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hx'.1, hx'.2, hy'.1, hy'.2, hx0, hy0]

theorem lower (F : Type) [Field F] : 4 ≤ algebraRank F (UpperTriangularMatrixAlgebras 2 F) := by
  let I := RingHom.ker (diag F)
  have hnil : IsNilpotent I := ⟨2, by
    have h2 : I ^ 2 = I * I := by
      rw [Submodule.pow_succ, Submodule.pow_one]
    rw [h2]
    exact ker_sq F⟩
  have h := algebraRank_quotient_add_two_finrank_le F I hnil
  let e := Ideal.quotientKerAlgEquivOfSurjective (diag_surjective F)
  have hq : finrank F (UpperTriangularMatrixAlgebras 2 F ⧸ I) = 2 := by
    rw [e.toLinearEquiv.finrank_eq]
    simp
  have hdim : finrank F (UpperTriangularMatrixAlgebras 2 F) = 3 := by
    rw [finrank_eq_of_basis (UpperTriangularMatrixAlgebras.basis 2 F)]
  have hI : finrank F (I.restrictScalars F) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (diag F).toLinearMap
    have hr : LinearMap.range (diag F).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr (diag_surjective F)
    have hk : LinearMap.ker (diag F).toLinearMap = I.restrictScalars F := by
      ext x
      simp [I, RingHom.mem_ker]
    rw [hr, finrank_top, hk, hdim] at hrn
    simp at hrn
    omega
  have hq2 := finrank_le_algebraRank F (UpperTriangularMatrixAlgebras 2 F ⧸ I)
  omega

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 3) :
    OpenTanuki.bilinearRank (Catalogue.upperTriangularMatrixMultiplication 2 R) = 4 := by
  have _hc := hcard
  exact le_antisymm (rank_le R) (lower R)

end UpperTriangularMatrixAlgebras.R003797