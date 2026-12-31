import Catalogue.UpperTriangularMatrixAlgebras
import OpenTanuki.Catalogue.IntegerCertificate
import Mathlib.Analysis.Complex.Basic
import OpenTanuki.Bilinear.Quantities

/-! Border rank is at most tensor rank, so the following bound on the tensor rank bounds the border rank. Multiplication of upper triangular `4 × 4` matrices has tensor rank at most `19` over every
field. All products `x_ij y_jk`, `i ≤ j ≤ k`, are computed one by one except those of the block of rows `0, 1`, inner indices `1, 2` and columns `2, 3`, which form a `2 × 2` matrix product and take Strassen's seven products. -/

namespace UpperTriangularMatrixAlgebras.R003817
open OpenTanuki Catalogue Module

/-- The positions `(i, j)`, `i ≤ j`, of the basis matrix units in row-major order. -/
def pos : Fin 10 → Fin 4 × Fin 4 := ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)]

theorem pos_le : ∀ i, (pos i).1 ≤ (pos i).2 := by decide

theorem coord_pos : ∀ i, upperCoord 4 (pos i).1 (pos i).2 (pos_le i) = i := by decide

theorem pos_coord : ∀ a c (h : a ≤ c), pos (upperCoord 4 a c h) = (a, c) := by decide

/-- The structure constants `E_ij E_kl = δ_jk E_il` over the integers. -/
def tableZ : Tensor 10 10 10 ℤ := fun i j o =>
  if (pos i).2 = (pos j).1 ∧ (pos i).1 = (pos o).1 ∧ (pos j).2 = (pos o).2 then 1 else 0

/-- The structure tensor in the basis of matrix units is the image of the integer table. -/
theorem structure_eq (R : Type*) [CommRing R] (i j o : Fin (4 * (4 + 1) / 2)) :
    structureTensor (UpperTriangularMatrixAlgebras.basis 4 R) i j o = (tableZ i j o : R) := by
  obtain ⟨a, c, h, rfl⟩ : ∃ a c h, upperCoord 4 a c h = i := ⟨_, _, _, coord_pos i⟩
  obtain ⟨a', c', h', rfl⟩ : ∃ a c h, upperCoord 4 a c h = j := ⟨_, _, _, coord_pos j⟩
  obtain ⟨a'', c'', h'', rfl⟩ : ∃ a c h, upperCoord 4 a c h = o := ⟨_, _, _, coord_pos o⟩
  rw [structureTensor_apply, UpperTriangularMatrixAlgebras.basis_mul_basis]
  simp only [tableZ, pos_coord]
  by_cases hjk : c = a'
  · subst hjk
    by_cases ho : a = a'' ∧ c' = c''
    · obtain ⟨rfl, rfl⟩ := ho
      simp
    · have hne : upperCoord 4 a c' (h.trans h') ≠ upperCoord 4 a'' c'' h'' := by
        intro e
        have := congrArg pos e
        rw [pos_coord, pos_coord] at this
        exact ho (Prod.mk.inj this)
      rw [ite_eq_right (fun h3 => ho ⟨h3.2.1, h3.2.2⟩)]
      simp [hne]
  · rw [ite_eq_right (fun h3 => hjk h3.1)]
    simp [hjk]

/-- The left factors of the decomposition. -/
def leftZ : Fin 19 → Fin 10 → ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, -1, 0, 0, 0, 0]]

/-- The right factors of the decomposition. -/
def rightZ : Fin 19 → Fin 10 → ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 1, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, -1, 0],
    ![0, 0, 0, 0, 0, -1, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0]]

/-- The output factors of the decomposition. -/
def outZ : Fin 19 → Fin 10 → ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 1, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, -1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0]]

set_option maxHeartbeats 4000000 in
/-- The integer decomposition with `19` terms. -/
theorem decomp (i j o : Fin 10) : tableZ i j o = ∑ t, leftZ t i * rightZ t j * outZ t o := by
  revert i j o
  decide +kernel

/-- Over every field the rank is at most `19`. -/
theorem rank_le (F : Type) [Field F] :
    bilinearRank (upperTriangularMatrixMultiplication 4 F) ≤ 19 := by
  have e : bilinearRank (upperTriangularMatrixMultiplication 4 F) =
      tensorRank (structureTensor (UpperTriangularMatrixAlgebras.basis 4 F)) :=
    algebraRank_eq _
  have hT : structureTensor (UpperTriangularMatrixAlgebras.basis 4 F) =
      fun i j o => (tableZ i j o : F) := by
    funext i j o
    exact structure_eq F i j o
  rw [e, hT]
  exact tensorRank_le_of_int F tableZ leftZ rightZ outZ decomp

theorem rank_main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    OpenTanuki.bilinearRank (Catalogue.upperTriangularMatrixMultiplication 4 R) ≤ 19 := by
  have _hc := hcard
  exact rank_le R

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    OpenTanuki.bilinearBorderRank (Catalogue.upperTriangularMatrixMultiplication 4 R) ≤ 19 := by
  exact (OpenTanuki.bilinearBorderRank_le_bilinearRank _).trans ((rank_main R hcard))

end UpperTriangularMatrixAlgebras.R003817