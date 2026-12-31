import Catalogue.Maps.SkewLittleCoppersmithWinogradTensors
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Complex.Basic
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.KoszulCertificate
import OpenTanuki.Catalogue.StructuredMatMul
import OpenTanuki.Tensor.Power
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.KoszulCertificate
import OpenTanuki.Catalogue.StructuredMatMul
import OpenTanuki.Tensor.Power

/-! The skew little Coppersmith-Winograd tensor for `q = 2`, the product
`(x₁y₂ - x₂y₁, x₀y₁ + x₁y₀, x₀y₂ + x₂y₀)` on `ℂ³`, has tensor rank `5`. Its Koszul flattening
`A ⊗ B* → Λ²A ⊗ C` is an invertible `9 × 9` matrix, so its border rank is at least `9/2`, and
five products of linear forms compute it. -/

namespace SkewLittleCoppersmithWinogradTensors.R003716
open OpenTanuki Catalogue SparseDecomposition

/-- The tensor as an integer table. -/
def Tz : Tensor ((2 + 1) ^ 1) ((2 + 1) ^ 1) ((2 + 1) ^ 1) ℤ :=
  (skewLittleCoppersmithWinogradTensor 2 ℤ).kronPow 1

theorem tensor_eq : (skewLittleCoppersmithWinogradTensor 2 ℂ).kronPow 1 = fun i j o => (Tz i j o : ℂ) := by
  have h := Tensor.kronPow_map (Int.castRingHom ℂ) (skewLittleCoppersmithWinogradTensor 2 ℤ) 1
  have e : (fun i j o => (Int.castRingHom ℂ) (skewLittleCoppersmithWinogradTensor 2 ℤ i j o)) =
      skewLittleCoppersmithWinogradTensor 2 ℂ := by
    funext i j o
    simp only [skewLittleCoppersmithWinogradTensor, eq_intCast]
    split_ifs <;> simp
  rw [e] at h
  rw [← h]
  rfl

def termsPart0 : List (Term 3 3 3 ℤ) := [
  ⟨[(0, 1), (1, 1), (2, 1)], [(0, 1), (1, 1), (2, 1)], [(0, 1), (2, 1)]⟩,
  ⟨[(0, 1), (1, 1)], [(0, 1), (1, 1)], [(0, -1), (1, 1), (2, -1)]⟩,
  ⟨[(0, 1), (1, -1)], [(0, 1), (1, -1)], [(0, -1), (1, -1), (2, 1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1)], [(0, 1), (1, -1), (2, -1)], [(0, 1), (2, -1)]⟩,
  ⟨[(2, -1)], [(1, 2), (2, 1)], [(0, 2)]⟩
]

def terms : List (Term 3 3 3 ℤ) :=
  termsPart0

/-- `2` times the integer tensor, listed slice by slice. -/
def target : Fin 3 → Slice 3 3 ℤ :=
  StructuredMatMul.denseSlices fun i j o => 2 * Tz i j o

theorem slice0 : checkSlice terms 0 (target 0) = true := by
  decide +kernel

theorem slice1 : checkSlice terms 1 (target 1) = true := by
  decide +kernel

theorem slice2 : checkSlice terms 2 (target 2) = true := by
  decide +kernel

theorem checked : check terms target = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact slice0
  · exact slice1
  · exact slice2

theorem length_terms : terms.length = 5 := by
  decide +kernel

/-- The identity restriction of the first mode. -/
def Mid : Fin 3 → Fin ((2 + 1) ^ 1) → ℤ := fun i x => if (i : ℕ) = x then 1 else 0

def rowsK : Fin 9 → Fin 3 × Fin ((2 + 1) ^ 1) := ![((⟨0, by norm_num⟩ : Fin 3), (⟨0, by norm_num⟩ : Fin ((2 + 1) ^ 1))), ((⟨0, by norm_num⟩ : Fin 3), (⟨1, by norm_num⟩ : Fin ((2 + 1) ^ 1))), ((⟨0, by norm_num⟩ : Fin 3), (⟨2, by norm_num⟩ : Fin ((2 + 1) ^ 1))), ((⟨1, by norm_num⟩ : Fin 3), (⟨0, by norm_num⟩ : Fin ((2 + 1) ^ 1))), ((⟨1, by norm_num⟩ : Fin 3), (⟨1, by norm_num⟩ : Fin ((2 + 1) ^ 1))), ((⟨1, by norm_num⟩ : Fin 3), (⟨2, by norm_num⟩ : Fin ((2 + 1) ^ 1))), ((⟨2, by norm_num⟩ : Fin 3), (⟨0, by norm_num⟩ : Fin ((2 + 1) ^ 1))), ((⟨2, by norm_num⟩ : Fin 3), (⟨1, by norm_num⟩ : Fin ((2 + 1) ^ 1))), ((⟨2, by norm_num⟩ : Fin 3), (⟨2, by norm_num⟩ : Fin ((2 + 1) ^ 1)))]

def colsK : Fin 9 → (Fin 3 × Fin 3) × Fin ((2 + 1) ^ 1) := ![(((⟨0, by norm_num⟩ : Fin 3), (⟨1, by norm_num⟩ : Fin 3)), (⟨0, by norm_num⟩ : Fin ((2 + 1) ^ 1))), (((⟨0, by norm_num⟩ : Fin 3), (⟨1, by norm_num⟩ : Fin 3)), (⟨1, by norm_num⟩ : Fin ((2 + 1) ^ 1))), (((⟨0, by norm_num⟩ : Fin 3), (⟨1, by norm_num⟩ : Fin 3)), (⟨2, by norm_num⟩ : Fin ((2 + 1) ^ 1))), (((⟨0, by norm_num⟩ : Fin 3), (⟨2, by norm_num⟩ : Fin 3)), (⟨0, by norm_num⟩ : Fin ((2 + 1) ^ 1))), (((⟨0, by norm_num⟩ : Fin 3), (⟨2, by norm_num⟩ : Fin 3)), (⟨1, by norm_num⟩ : Fin ((2 + 1) ^ 1))), (((⟨0, by norm_num⟩ : Fin 3), (⟨2, by norm_num⟩ : Fin 3)), (⟨2, by norm_num⟩ : Fin ((2 + 1) ^ 1))), (((⟨1, by norm_num⟩ : Fin 3), (⟨2, by norm_num⟩ : Fin 3)), (⟨0, by norm_num⟩ : Fin ((2 + 1) ^ 1))), (((⟨1, by norm_num⟩ : Fin 3), (⟨2, by norm_num⟩ : Fin 3)), (⟨1, by norm_num⟩ : Fin ((2 + 1) ^ 1))), (((⟨1, by norm_num⟩ : Fin 3), (⟨2, by norm_num⟩ : Fin 3)), (⟨2, by norm_num⟩ : Fin ((2 + 1) ^ 1)))]

def BK : Fin 9 → Fin 9 → ℤ := ![![0, 0, -2, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 1, 0, 0, 0, -1],
    ![0, 0, 0, 0, 0, 2, 0, 0, 0],
    ![0, 2, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 2, 0],
    ![-1, 0, 0, 0, -1, 0, 0, 0, 1],
    ![1, 0, 0, 0, 1, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 2, 0, 0],
    ![0, 0, 0, -2, 0, 0, 0, 0, 0]]

theorem hBK : ∀ x y, ∑ z, koszulRestrictedEntry Tz Mid (rowsK x) (colsK z) * BK z y =
    if x = y then (-2 : ℤ) else 0 := by
  decide +kernel

theorem main (_hq : Even 2) :
    OpenTanuki.bilinearRank (Catalogue.skewLittleCoppersmithWinogradTensors 2 1 _hq ℂ) = 5 := by
  rw [Catalogue.skewLittleCoppersmithWinogradTensors, Phase1.bilinearRank_tensorBilin, tensor_eq]
  apply le_antisymm
  · have h := StructuredMatMul.tensorRank_le_of_check Tz 2 terms checked ℂ (by norm_num)
    rwa [length_terms] at h
  · have h := le_borderRank_of_int_koszul ℂ Tz Mid rowsK colsK BK (-2) hBK (by norm_num)
    have h2 := borderRank_le_tensorRank (fun i j o => (Tz i j o : ℂ))
    omega

end SkewLittleCoppersmithWinogradTensors.R003716