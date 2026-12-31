import Catalogue.EvenExteriorAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Complex.Basic
import Catalogue.Properties.EvenExteriorAlgebras
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Catalogue.StructuredMatMul

/-! Multiplication in the even exterior algebra `Λ^even(ℂ^4)` has tensor rank `15`. The algebra is
local of dimension `8`, so the Alder-Strassen theorem gives at least `2 · 8 - 1`. For the upper bound,
each pair of complementary blades `e_S`, `e_T` of degree two takes four products of the forms
`x_∅ ± x_S ± x_T` and `y_∅ ± y_S ± y_T`, and three more products give the coefficients of `e_∅` and of the
top blade. -/

namespace EvenExteriorAlgebras.R003633
open OpenTanuki Catalogue SparseDecomposition Module

def termsPart0 : List (Term 8 8 8 ℤ) := [
  ⟨[(0, 1), (1, 1), (6, 1)], [(0, 1), (1, 1), (6, 1)], [(1, 1), (6, 1), (7, 1)]⟩,
  ⟨[(0, 1), (1, -1), (6, -1)], [(0, 1), (1, -1), (6, -1)], [(1, -1), (6, -1), (7, 1)]⟩,
  ⟨[(0, 1), (1, 1), (6, -1)], [(0, 1), (1, 1), (6, -1)], [(1, 1), (6, -1), (7, -1)]⟩,
  ⟨[(0, 1), (1, -1), (6, 1)], [(0, 1), (1, -1), (6, 1)], [(1, -1), (6, 1), (7, -1)]⟩,
  ⟨[(0, 1), (2, 1), (5, 1)], [(0, 1), (2, 1), (5, 1)], [(2, 1), (5, 1), (7, -1)]⟩,
  ⟨[(0, 1), (2, -1), (5, -1)], [(0, 1), (2, -1), (5, -1)], [(2, -1), (5, -1), (7, -1)]⟩,
  ⟨[(0, 1), (2, 1), (5, -1)], [(0, 1), (2, 1), (5, -1)], [(2, 1), (5, -1), (7, 1)]⟩,
  ⟨[(0, 1), (2, -1), (5, 1)], [(0, 1), (2, -1), (5, 1)], [(2, -1), (5, 1), (7, 1)]⟩,
  ⟨[(0, 1), (3, 1), (4, 1)], [(0, 1), (3, 1), (4, 1)], [(3, 1), (4, 1), (7, 1)]⟩,
  ⟨[(0, 1), (3, -1), (4, -1)], [(0, 1), (3, -1), (4, -1)], [(3, -1), (4, -1), (7, 1)]⟩,
  ⟨[(0, 1), (3, 1), (4, -1)], [(0, 1), (3, 1), (4, -1)], [(3, 1), (4, -1), (7, -1)]⟩,
  ⟨[(0, 1), (3, -1), (4, 1)], [(0, 1), (3, -1), (4, 1)], [(3, -1), (4, 1), (7, -1)]⟩,
  ⟨[(0, 1)], [(0, 1)], [(0, 4), (7, -4)]⟩,
  ⟨[(0, 1), (7, 1)], [(0, 1), (7, 1)], [(7, 4)]⟩,
  ⟨[(7, 1)], [(7, 1)], [(7, -4)]⟩
]

def terms : List (Term 8 8 8 ℤ) :=
  termsPart0

/-- `4` times the integer tensor, listed slice by slice. -/
def target : Fin 8 → Slice 8 8 ℤ :=
  StructuredMatMul.denseSlices fun i j o => 4 * (EvenExteriorAlgebras.tensor 4 ℤ) i j o

theorem slice0 : checkSlice terms 0 (target 0) = true := by
  decide +kernel

theorem slice1 : checkSlice terms 1 (target 1) = true := by
  decide +kernel

theorem slice2 : checkSlice terms 2 (target 2) = true := by
  decide +kernel

theorem slice3 : checkSlice terms 3 (target 3) = true := by
  decide +kernel

theorem slice4 : checkSlice terms 4 (target 4) = true := by
  decide +kernel

theorem slice5 : checkSlice terms 5 (target 5) = true := by
  decide +kernel

theorem slice6 : checkSlice terms 6 (target 6) = true := by
  decide +kernel

theorem slice7 : checkSlice terms 7 (target 7) = true := by
  decide +kernel

theorem checked : check terms target = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3
  · exact slice4
  · exact slice5
  · exact slice6
  · exact slice7

theorem length_terms : terms.length = 15 := by
  decide +kernel

theorem tensor_cast (F : Type) [Field F] (a b c : Fin (2 ^ (4 - 1))) :
    EvenExteriorAlgebras.tensor 4 F a b c = (EvenExteriorAlgebras.tensor 4 ℤ a b c : F) := by
  simp only [EvenExteriorAlgebras.tensor]
  split_ifs <;> simp

theorem upper : OpenTanuki.bilinearRank (Catalogue.evenExteriorProduct 4 ℂ) ≤ 15 := by
  have h := StructuredMatMul.tensorRank_le_of_check (EvenExteriorAlgebras.tensor 4 ℤ) 4 terms checked ℂ (by norm_num)
  have e : (fun i j o => (((EvenExteriorAlgebras.tensor 4 ℤ) i j o : ℤ) : ℂ)) = EvenExteriorAlgebras.tensor 4 ℂ := by
    funext a b c
    exact (tensor_cast ℂ a b c).symm
  rw [e, length_terms] at h
  exact (Phase1.algebraRank_structAlg _).trans_le h

theorem lower : 15 ≤ OpenTanuki.bilinearRank (Catalogue.evenExteriorProduct 4 ℂ) := by
  have : IsLocalRing (EvenExteriorAlgebras 4 ℂ) := Catalogue.EvenExteriorAlgebras.isLocal 4 ℂ
  have h := algebraRank_alderStrassen_local ℂ (EvenExteriorAlgebras 4 ℂ)
  rw [finrank_eq_of_basis (Catalogue.EvenExteriorAlgebras.basis 4 ℂ)] at h
  exact h

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.evenExteriorProduct 4 ℂ) = 15 := by
  exact le_antisymm upper lower

end EvenExteriorAlgebras.R003633