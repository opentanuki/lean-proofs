import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.FominKirillovE3Deformations

/-! Over every field `F` and for all `α₁, α₂ ∈ F`, the commutator `x y - y x` of the deformation
`D_3(α₁, α₂)` of the Fomin-Kirillov algebra `E_3` has tensor rank at least `5`. The first flattening
of the commutator tensor has a `5 × 5` triangular submatrix whose entries below the diagonal have no
terms in the table and whose diagonal entries are `1` or `-1`, whatever the parameters, so it has
rank at least `5`. The table entries are checked by `decide`. -/

namespace FominKirillovE3Deformations.R008110

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- The rows of a triangular submatrix of the first flattening of the commutator tensor. -/
def rows : Fin 5 → Fin 12 := ![1, 4, 2, 3, 6]

/-- The columns of the triangular submatrix, as pairs of indices of the second and third modes. -/
def cols : Fin 5 → Fin 12 × Fin 12 := ![(6, 9), (3, 10), (3, 7), (2, 9), (1, 9)]

/-- The terms of the table that contribute to the structure constant at `(i, j, k)`. -/
def termsAt (i j k : Fin 12) : List (List ℕ) :=
  (FominKirillovE3Deformations.terms i j).filter fun t => t.head? = some (k : ℕ)

/-- The terms at the diagonal entries of the submatrix, in the first product. -/
def diagLeft : Fin 5 → List (List ℕ) := ![[[9, 0, 0, 0, 1]], [], [], [[9, 0, 0, 0, 1]], []]

/-- The terms at the diagonal entries of the submatrix, in the reversed product. -/
def diagRight : Fin 5 → List (List ℕ) := ![[], [[10, 0, 0, 1, 1]], [[7, 0, 0, 1, 1]], [], [[9, 0, 0, 0, 1]]]

/-- Over every field `F` and for all `α₁, α₂ ∈ F`, the commutator of `D_3(α₁, α₂)` has tensor rank
at least `5`. -/
theorem main (F : Type*) [Field F] (α₁ α₂ : F) :
    5 ≤ bilinearRank (fominKirillovE3DeformationCommutator F α₁ α₂) := by
  have hT : ∀ i j k, FominKirillovE3Deformations.tensor F α₁ α₂ i j k =
      ((termsAt i j k).map fun t => (-1 : F) ^ t.getD 3 0 * (t.getD 4 0 : F) * α₁ ^ t.getD 1 0 *
        α₂ ^ t.getD 2 0).sum := fun _ _ _ => rfl
  have hlow : ∀ a b : Fin 5, b < a → termsAt (rows a) (cols b).1 (cols b).2 = [] ∧
      termsAt (cols b).1 (rows a) (cols b).2 = [] := by
    decide +kernel
  have hdiag : ∀ a : Fin 5, termsAt (rows a) (cols a).1 (cols a).2 = diagLeft a ∧
      termsAt (cols a).1 (rows a) (cols a).2 = diagRight a := by
    decide +kernel
  show 5 ≤ bilinearRank (LinearMap.mul F (FominKirillovE3Deformations F α₁ α₂) -
    (LinearMap.mul F (FominKirillovE3Deformations F α₁ α₂)).flip)
  rw [bilinearRank_structAlg_commutator]
  refine le_tensorRank_of_triangular_first _ rows cols (fun a b hab => ?_) (fun a => ?_)
  · rw [hT, hT, (hlow a b hab).1, (hlow a b hab).2]
    simp
  · rw [hT, hT, (hdiag a).1, (hdiag a).2]
    fin_cases a <;> simp [diagLeft, diagRight]

end FominKirillovE3Deformations.R008110
