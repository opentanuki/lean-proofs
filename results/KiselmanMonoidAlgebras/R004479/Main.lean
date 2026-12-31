import Catalogue.KiselmanMonoidAlgebras
import OpenTanuki.Algebra.AlderStrassen
import OpenTanuki.Standard.GroupAlgebra
import OpenTanuki.Standard.MonoidAlgebraBounds
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Analysis.Complex.Polynomial.Basic
import Catalogue.Properties.Support.UnprovedAlgebrasRook
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Tensor.KroneckerTransform
import OpenTanuki.Tensor.SparseDecomposition
import OpenTanuki.Bilinear.Quantities

namespace KiselmanMonoidAlgebras.R004479
open OpenTanuki Catalogue
open Module

/-- The multiplication table of Kiselman's monoid `K_3` on its canonical words, listed in
lexicographic order. -/
def kisTable : Fin 18 → Fin 18 → Fin 18 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17],
    ![1, 1, 2, 3, 4, 5, 2, 7, 8, 9, 3, 11, 12, 4, 14, 15, 5, 17],
    ![2, 7, 7, 8, 8, 9, 2, 7, 8, 9, 3, 11, 12, 3, 11, 12, 5, 17],
    ![3, 11, 12, 12, 11, 12, 5, 17, 17, 17, 5, 17, 17, 3, 11, 12, 5, 17],
    ![4, 14, 15, 15, 14, 15, 5, 17, 17, 17, 5, 17, 17, 4, 14, 15, 5, 17],
    ![5, 17, 17, 17, 17, 17, 5, 17, 17, 17, 5, 17, 17, 5, 17, 17, 5, 17],
    ![6, 7, 7, 8, 8, 9, 6, 7, 8, 9, 10, 11, 12, 10, 11, 12, 16, 17],
    ![7, 7, 7, 8, 8, 9, 7, 7, 8, 9, 8, 11, 12, 8, 11, 12, 9, 17],
    ![8, 11, 12, 12, 11, 12, 9, 17, 17, 17, 9, 17, 17, 8, 11, 12, 9, 17],
    ![9, 17, 17, 17, 17, 17, 9, 17, 17, 17, 9, 17, 17, 9, 17, 17, 9, 17],
    ![10, 11, 12, 12, 11, 12, 16, 17, 17, 17, 16, 17, 17, 10, 11, 12, 16, 17],
    ![11, 11, 12, 12, 11, 12, 12, 17, 17, 17, 12, 17, 17, 11, 11, 12, 12, 17],
    ![12, 17, 17, 17, 17, 17, 12, 17, 17, 17, 12, 17, 17, 12, 17, 17, 12, 17],
    ![13, 14, 15, 15, 14, 15, 16, 17, 17, 17, 16, 17, 17, 13, 14, 15, 16, 17],
    ![14, 14, 15, 15, 14, 15, 15, 17, 17, 17, 15, 17, 17, 14, 14, 15, 15, 17],
    ![15, 17, 17, 17, 17, 17, 15, 17, 17, 17, 15, 17, 17, 15, 17, 17, 15, 17],
    ![16, 17, 17, 17, 17, 17, 16, 17, 17, 17, 16, 17, 17, 16, 17, 17, 16, 17],
    ![17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17]]

/-- Kiselman's monoid `K_3` given by its multiplication table. -/
def kisMonoid : ListMonoid (Fin 18) where
  elems := List.finRange 18
  mul := kisTable
  one := 0
  nodup := List.nodup_finRange 18
  one_mem := List.mem_finRange 0
  mul_mem := fun _ _ _ _ => List.mem_finRange _
  one_mul := by decide
  mul_one := by decide
  mul_assoc := by decide

theorem kisMonoid_length : kisMonoid.elems.length = 18 := List.length_finRange

/-- The squares of the elements of `K_3`. -/
def kisSq : Fin 18 → Fin 18 := ![0, 1, 7, 12, 14, 17, 6, 7, 17, 17, 16, 17, 17, 13, 14, 17, 16, 17]

/-- The cubes of the elements of `K_3`, which are idempotent. -/
def kisCube : Fin 18 → Fin 18 := ![0, 1, 7, 17, 14, 17, 6, 7, 17, 17, 16, 17, 17, 13, 14, 17, 16, 17]

/-- The eight idempotents of `K_3`. -/
def kisIdem : Fin 8 → Fin 18 := ![0, 1, 6, 7, 13, 14, 16, 17]

theorem kisTable_get (i : Fin 18) :
    kisMonoid.elems.get (finCongr kisMonoid_length.symm i) = i := by
  apply Fin.ext
  simp [kisMonoid]
  rfl

theorem kisWords_length : (KiselmanMonoidAlgebras.elems 3).length = 18 := by decide

/-- The table agrees with the products of the canonical words. -/
theorem kisTable_words : ∀ i j : Fin 18,
    KiselmanMonoidAlgebras.mul ((KiselmanMonoidAlgebras.elems 3).get (finCongr kisWords_length.symm i))
      ((KiselmanMonoidAlgebras.elems 3).get (finCongr kisWords_length.symm j)) =
      (KiselmanMonoidAlgebras.elems 3).get (finCongr kisWords_length.symm (kisTable i j)) := by
  decide +kernel

/-- The catalogue tensor of `ℂ[K_3]` is the table tensor relabeled. -/
theorem kis_tensor_reindex :
    (KiselmanMonoidAlgebras.tensor 3 ℂ).reindex (finCongr kisWords_length.symm)
      (finCongr kisWords_length.symm) (finCongr kisWords_length.symm) =
      fun i j k : Fin 18 => if kisTable i j = k then (1 : ℂ) else 0 := by
  funext i j k
  simp only [Tensor.reindex, KiselmanMonoidAlgebras.tensor, listMonoidTensor]
  rw [kisTable_words i j]
  have hnd : (KiselmanMonoidAlgebras.elems 3).Nodup := by decide
  by_cases h : kisTable i j = k
  · simp [h]
  · have h' : (KiselmanMonoidAlgebras.elems 3).get (finCongr kisWords_length.symm (kisTable i j)) ≠
        (KiselmanMonoidAlgebras.elems 3).get (finCongr kisWords_length.symm k) := by
      intro h''
      exact h (by simpa using (hnd.get_inj_iff).mp h'')
    simp only [h', h, ite_false]

/-- A decomposition of `ℚ[K_3]` with thirty terms, through the Peirce decomposition
`ℚ[K_3] ≅ ℚ × ℚ × ℚQ` for a quiver `Q` with six vertices, eight arrows, and two paths of length
two. -/
private def kisTerms : List (SparseDecomposition.Term 18 18 18 ℚ) := [
  ⟨[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (14, 1), (15, 1), (16, 1), (17, 1)],
    [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (14, 1), (15, 1), (16, 1), (17, 1)],
    [(17, 1)]⟩,
  ⟨[(0, 1)],
    [(0, 1)],
    [(0, 1), (1, -1), (2, 1), (3, -1), (4, 1), (6, -1), (10, 1), (13, -1)]⟩,
  ⟨[(0, 1), (1, 1)],
    [(0, 1), (1, 1)],
    [(1, 1), (2, -2), (3, 8/3), (4, -4/3), (5, -8/15), (7, 1), (8, -4/3), (9, 8/15), (11, -1/3), (12, 2/15), (14, 1/3), (15, -2/15)]⟩,
  ⟨[(0, 1), (1, 1)],
    [(1, 1), (2, 1/2), (6, -1/2)],
    [(2, 2), (3, -4), (5, 2), (7, -2), (8, 4), (9, -2)]⟩,
  ⟨[(0, 1), (1, 1)],
    [(1, 1), (4, 3/4), (13, -1/4)],
    [(3, 4/3), (4, 4/3), (5, -8/3), (8, -8/3), (9, 8/3), (11, 4/3), (12, -4/3), (14, -4/3), (15, 4/3)]⟩,
  ⟨[(0, 1), (1, 1)],
    [(2, 1), (3, 1/2), (4, -1/2), (6, -1), (10, -1/2), (13, 1/2)],
    [(3, 2), (5, -2), (8, -2), (9, 2)]⟩,
  ⟨[(0, 1), (1, 1)],
    [(1, 1), (2, 5/6), (3, 5/6), (4, 5/6), (5, 5/6), (6, -1/6), (10, -1/6), (13, -1/6), (16, -1/6)],
    [(5, 6/5), (9, -6/5), (12, 6/5), (15, -6/5)]⟩,
  ⟨[(0, 1), (6, 1)],
    [(0, 1), (6, 1)],
    [(2, 1), (3, -2), (5, 1), (6, 1), (7, -2), (8, 4), (9, -2), (10, -2), (16, 1)]⟩,
  ⟨[(0, 1), (6, 1)],
    [(6, 1), (10, 1/2), (13, -1/2)],
    [(3, 2), (5, -2), (8, -4), (9, 4), (10, 2), (16, -2)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (6, 1), (7, 1)],
    [(0, 1), (1, 1), (2, 1), (6, 1), (7, 1)],
    [(7, 1), (8, -4), (9, 8/3), (11, 2), (12, -4/3), (17, -1/3)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (6, 1), (7, 1)],
    [(1, 1), (2, 1), (3, 1/4), (4, 1/4), (6, 1), (7, 1), (8, 1/4), (10, 1/4), (13, -3/4)],
    [(8, 4), (9, -4), (11, -4), (12, 4)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (6, 1), (7, 1)],
    [(2, 1), (3, 1/2), (4, -1/2), (6, 1), (7, 1), (8, 1/2), (10, 1/2), (11, 1/2), (13, -1/2), (14, -1/2)],
    [(11, 2), (12, -4), (17, 2)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (6, 1), (7, 1)],
    [(1, 1), (3, 1/4), (4, 5/4), (5, 3/4), (6, -1), (7, -1), (8, -3/4), (9, -1/4), (10, -3/4), (11, -1), (12, -1/2), (13, 1/4), (14, 1), (15, 1/2), (16, -1/4)],
    [(9, 4/3), (12, -8/3), (17, 4/3)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (6, 1), (7, 1)],
    [(2, 1), (3, 1/2), (4, -1/2), (6, 1), (7, 2), (8, 3/2), (9, 1), (10, 1/2), (11, 1), (12, 1/2), (13, -1/2), (14, -1), (15, -1/2)],
    [(9, 4/3), (12, -2/3), (17, -2/3)]⟩,
  ⟨[(0, 1), (13, 1)],
    [(0, 1), (13, 1)],
    [(3, 1/3), (4, 1/3), (5, -2/3), (8, 4/3), (9, -4/3), (10, 1), (11, -8/3), (12, 8/3), (13, 1), (14, -4/3), (15, 4/3), (16, -2)]⟩,
  ⟨[(0, 1), (1, 1), (4, 1), (13, 1), (14, 1)],
    [(0, 1), (1, 1), (4, 1), (13, 1), (14, 1)],
    [(11, 1), (12, -2), (14, 1), (15, -2), (17, 2)]⟩,
  ⟨[(0, 1), (1, 1), (4, 1), (13, 1), (14, 1)],
    [(1, 1), (2, 1/2), (3, 1/2), (4, 1), (5, 1/2), (6, -1/2), (10, -1/2), (14, 1), (15, 1/2), (16, -1/2)],
    [(12, 2), (15, 2), (17, -4)]⟩,
  ⟨[(0, 1), (6, 1), (10, 1), (13, 1), (16, 1)],
    [(0, 1), (6, 1), (10, 1), (13, 1), (16, 1)],
    [(5, 1/5), (9, 2/15), (12, 8/15), (15, 4/5), (16, 1), (17, -8/3)]⟩,
  ⟨[(1, 1), (2, 1/2), (6, -1/2)],
    [(0, 1), (6, 1)],
    [(2, 2), (3, -4), (5, 2), (7, -2), (8, 4), (9, -2)]⟩,
  ⟨[(1, 1), (2, 1/2), (6, -1/2)],
    [(6, 1), (10, 1/2), (13, -1/2)],
    [(3, 4), (5, -4), (8, -4), (9, 4)]⟩,
  ⟨[(1, 1), (4, 3/4), (13, -1/4)],
    [(0, 1), (13, 1)],
    [(3, 4/3), (4, 4/3), (5, -8/3), (8, -8/3), (9, 8/3), (11, 4/3), (12, -4/3), (14, -4/3), (15, 4/3)]⟩,
  ⟨[(2, 1), (3, 1/2), (4, -1/2), (6, -1), (10, -1/2), (13, 1/2)],
    [(0, 1), (13, 1)],
    [(3, 2), (5, -2), (8, -2), (9, 2)]⟩,
  ⟨[(1, 1), (2, 5/6), (3, 5/6), (4, 5/6), (5, 5/6), (6, -1/6), (10, -1/6), (13, -1/6), (16, -1/6)],
    [(0, 1), (6, 1), (10, 1), (13, 1), (16, 1)],
    [(5, 6/5), (9, -6/5), (12, 6/5), (15, -6/5)]⟩,
  ⟨[(6, 1), (10, 1/2), (13, -1/2)],
    [(0, 1), (13, 1)],
    [(3, 2), (5, -2), (8, -4), (9, 4), (10, 2), (16, -2)]⟩,
  ⟨[(1, 1), (2, 1), (3, 1/4), (4, 1/4), (6, 1), (7, 1), (8, 1/4), (10, 1/4), (13, -3/4)],
    [(0, 1), (13, 1)],
    [(8, 4), (9, -4), (11, -4), (12, 4)]⟩,
  ⟨[(2, 1), (3, 1/2), (4, -1/2), (6, 1), (7, 1), (8, 1/2), (10, 1/2), (11, 1/2), (13, -1/2), (14, -1/2)],
    [(0, 1), (1, 1), (4, 1), (13, 1), (14, 1)],
    [(11, 2), (12, -4), (17, 2)]⟩,
  ⟨[(2, 1), (3, 1/2), (4, -1/2), (6, 1), (7, 1), (8, 1/2), (10, 1/2), (11, 1/2), (13, -1/2), (14, -1/2)],
    [(1, 1), (2, 1/2), (3, 1/2), (4, 1), (5, 1/2), (6, -1/2), (10, -1/2), (14, 1), (15, 1/2), (16, -1/2)],
    [(12, 4), (17, -4)]⟩,
  ⟨[(1, 1), (3, 1/4), (4, 5/4), (5, 3/4), (6, -1), (7, -1), (8, -3/4), (9, -1/4), (10, -3/4), (11, -1), (12, -1/2), (13, 1/4), (14, 1), (15, 1/2), (16, -1/4)],
    [(0, 1), (6, 1), (10, 1), (13, 1), (16, 1)],
    [(9, 4/3), (12, -8/3), (17, 4/3)]⟩,
  ⟨[(2, 1), (3, 1/2), (4, -1/2), (6, 1), (7, 2), (8, 3/2), (9, 1), (10, 1/2), (11, 1), (12, 1/2), (13, -1/2), (14, -1), (15, -1/2)],
    [(0, 1), (6, 1), (10, 1), (13, 1), (16, 1)],
    [(9, 4/3), (12, -2/3), (17, -2/3)]⟩,
  ⟨[(1, 1), (2, 1/2), (3, 1/2), (4, 1), (5, 1/2), (6, -1/2), (10, -1/2), (14, 1), (15, 1/2), (16, -1/2)],
    [(0, 1), (6, 1), (10, 1), (13, 1), (16, 1)],
    [(12, 2), (15, 2), (17, -4)]⟩
]

/-- The structure constants of `ℚ[K_3]` as sparse slices. -/
private def kisTarget : Fin 18 → SparseDecomposition.Slice 18 18 ℚ :=
  fun i => (List.finRange 18).map fun j => ((j, kisTable i j), (1 : ℚ))

private theorem kisRow0 : ∀ j o : Fin 18,
    SparseDecomposition.toTensor kisTarget 0 j o = if kisTable 0 j = o then 1 else 0 := by
  decide +kernel
private theorem kisRow1 : ∀ j o : Fin 18,
    SparseDecomposition.toTensor kisTarget 1 j o = if kisTable 1 j = o then 1 else 0 := by
  decide +kernel
private theorem kisRow2 : ∀ j o : Fin 18,
    SparseDecomposition.toTensor kisTarget 2 j o = if kisTable 2 j = o then 1 else 0 := by
  decide +kernel
private theorem kisRow3 : ∀ j o : Fin 18,
    SparseDecomposition.toTensor kisTarget 3 j o = if kisTable 3 j = o then 1 else 0 := by
  decide +kernel
private theorem kisRow4 : ∀ j o : Fin 18,
    SparseDecomposition.toTensor kisTarget 4 j o = if kisTable 4 j = o then 1 else 0 := by
  decide +kernel
private theorem kisRow5 : ∀ j o : Fin 18,
    SparseDecomposition.toTensor kisTarget 5 j o = if kisTable 5 j = o then 1 else 0 := by
  decide +kernel
private theorem kisRow6 : ∀ j o : Fin 18,
    SparseDecomposition.toTensor kisTarget 6 j o = if kisTable 6 j = o then 1 else 0 := by
  decide +kernel
private theorem kisRow7 : ∀ j o : Fin 18,
    SparseDecomposition.toTensor kisTarget 7 j o = if kisTable 7 j = o then 1 else 0 := by
  decide +kernel
private theorem kisRow8 : ∀ j o : Fin 18,
    SparseDecomposition.toTensor kisTarget 8 j o = if kisTable 8 j = o then 1 else 0 := by
  decide +kernel
private theorem kisRow9 : ∀ j o : Fin 18,
    SparseDecomposition.toTensor kisTarget 9 j o = if kisTable 9 j = o then 1 else 0 := by
  decide +kernel
private theorem kisRow10 : ∀ j o : Fin 18,
    SparseDecomposition.toTensor kisTarget 10 j o = if kisTable 10 j = o then 1 else 0 := by
  decide +kernel
private theorem kisRow11 : ∀ j o : Fin 18,
    SparseDecomposition.toTensor kisTarget 11 j o = if kisTable 11 j = o then 1 else 0 := by
  decide +kernel
private theorem kisRow12 : ∀ j o : Fin 18,
    SparseDecomposition.toTensor kisTarget 12 j o = if kisTable 12 j = o then 1 else 0 := by
  decide +kernel
private theorem kisRow13 : ∀ j o : Fin 18,
    SparseDecomposition.toTensor kisTarget 13 j o = if kisTable 13 j = o then 1 else 0 := by
  decide +kernel
private theorem kisRow14 : ∀ j o : Fin 18,
    SparseDecomposition.toTensor kisTarget 14 j o = if kisTable 14 j = o then 1 else 0 := by
  decide +kernel
private theorem kisRow15 : ∀ j o : Fin 18,
    SparseDecomposition.toTensor kisTarget 15 j o = if kisTable 15 j = o then 1 else 0 := by
  decide +kernel
private theorem kisRow16 : ∀ j o : Fin 18,
    SparseDecomposition.toTensor kisTarget 16 j o = if kisTable 16 j = o then 1 else 0 := by
  decide +kernel
private theorem kisRow17 : ∀ j o : Fin 18,
    SparseDecomposition.toTensor kisTarget 17 j o = if kisTable 17 j = o then 1 else 0 := by
  decide +kernel

theorem kisTarget_tensor (i j o : Fin 18) :
    SparseDecomposition.toTensor kisTarget i j o = if kisTable i j = o then 1 else 0 := by
  fin_cases i
  · exact kisRow0 j o
  · exact kisRow1 j o
  · exact kisRow2 j o
  · exact kisRow3 j o
  · exact kisRow4 j o
  · exact kisRow5 j o
  · exact kisRow6 j o
  · exact kisRow7 j o
  · exact kisRow8 j o
  · exact kisRow9 j o
  · exact kisRow10 j o
  · exact kisRow11 j o
  · exact kisRow12 j o
  · exact kisRow13 j o
  · exact kisRow14 j o
  · exact kisRow15 j o
  · exact kisRow16 j o
  · exact kisRow17 j o

private theorem kisSlice0 :
    SparseDecomposition.checkSlice kisTerms 0 (kisTarget 0) = true := by
  decide +kernel
private theorem kisSlice1 :
    SparseDecomposition.checkSlice kisTerms 1 (kisTarget 1) = true := by
  decide +kernel
private theorem kisSlice2 :
    SparseDecomposition.checkSlice kisTerms 2 (kisTarget 2) = true := by
  decide +kernel
private theorem kisSlice3 :
    SparseDecomposition.checkSlice kisTerms 3 (kisTarget 3) = true := by
  decide +kernel
private theorem kisSlice4 :
    SparseDecomposition.checkSlice kisTerms 4 (kisTarget 4) = true := by
  decide +kernel
private theorem kisSlice5 :
    SparseDecomposition.checkSlice kisTerms 5 (kisTarget 5) = true := by
  decide +kernel
private theorem kisSlice6 :
    SparseDecomposition.checkSlice kisTerms 6 (kisTarget 6) = true := by
  decide +kernel
private theorem kisSlice7 :
    SparseDecomposition.checkSlice kisTerms 7 (kisTarget 7) = true := by
  decide +kernel
private theorem kisSlice8 :
    SparseDecomposition.checkSlice kisTerms 8 (kisTarget 8) = true := by
  decide +kernel
private theorem kisSlice9 :
    SparseDecomposition.checkSlice kisTerms 9 (kisTarget 9) = true := by
  decide +kernel
private theorem kisSlice10 :
    SparseDecomposition.checkSlice kisTerms 10 (kisTarget 10) = true := by
  decide +kernel
private theorem kisSlice11 :
    SparseDecomposition.checkSlice kisTerms 11 (kisTarget 11) = true := by
  decide +kernel
private theorem kisSlice12 :
    SparseDecomposition.checkSlice kisTerms 12 (kisTarget 12) = true := by
  decide +kernel
private theorem kisSlice13 :
    SparseDecomposition.checkSlice kisTerms 13 (kisTarget 13) = true := by
  decide +kernel
private theorem kisSlice14 :
    SparseDecomposition.checkSlice kisTerms 14 (kisTarget 14) = true := by
  decide +kernel
private theorem kisSlice15 :
    SparseDecomposition.checkSlice kisTerms 15 (kisTarget 15) = true := by
  decide +kernel
private theorem kisSlice16 :
    SparseDecomposition.checkSlice kisTerms 16 (kisTarget 16) = true := by
  decide +kernel
private theorem kisSlice17 :
    SparseDecomposition.checkSlice kisTerms 17 (kisTarget 17) = true := by
  decide +kernel

private theorem kisChecked (i : Fin 18) :
    SparseDecomposition.checkSlice kisTerms i (kisTarget i) = true := by
  fin_cases i
  · exact kisSlice0
  · exact kisSlice1
  · exact kisSlice2
  · exact kisSlice3
  · exact kisSlice4
  · exact kisSlice5
  · exact kisSlice6
  · exact kisSlice7
  · exact kisSlice8
  · exact kisSlice9
  · exact kisSlice10
  · exact kisSlice11
  · exact kisSlice12
  · exact kisSlice13
  · exact kisSlice14
  · exact kisSlice15
  · exact kisSlice16
  · exact kisSlice17

theorem rank_main  :
    OpenTanuki.bilinearRank (Catalogue.kiselmanMonoidMultiplication 3 ℂ) ≤ 30 := by
  have hdec : tensorRank (SparseDecomposition.toTensor kisTarget) ≤ 30 := by
    have h := tensorRank_le (SparseDecomposition.ofCheckedSlices kisTerms kisTarget kisChecked)
    have count : kisTerms.length = 30 := by decide +kernel
    rwa [count] at h
  have hmap := tensorRank_map_le (Rat.castHom ℂ) (SparseDecomposition.toTensor kisTarget)
  have hT : (fun i j k : Fin 18 => if kisTable i j = k then (1 : ℂ) else 0) =
      fun i j k => Rat.castHom ℂ (SparseDecomposition.toTensor kisTarget i j k) := by
    funext i j k
    rw [kisTarget_tensor]
    split_ifs <;> simp
  show algebraRank ℂ (KiselmanMonoidAlgebras 3 ℂ) ≤ 30
  rw [OpenTanuki.Phase1.algebraRank_structAlg, ← tensorRank_reindex_eq
    (KiselmanMonoidAlgebras.tensor 3 ℂ) (finCongr kisWords_length.symm)
    (finCongr kisWords_length.symm) (finCongr kisWords_length.symm), kis_tensor_reindex, hT]
  exact hmap.trans hdec

theorem main  :
    OpenTanuki.bilinearBorderRank (Catalogue.kiselmanMonoidMultiplication 3 ℂ) ≤ 30 := by
  exact (OpenTanuki.bilinearBorderRank_le_bilinearRank _).trans ((rank_main ))

end KiselmanMonoidAlgebras.R004479