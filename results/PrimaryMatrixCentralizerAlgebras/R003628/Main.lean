import OpenTanuki.Catalogue.StructureConstants
import OpenTanuki.Catalogue.KoszulRestriction
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the centralizer of a nilpotent matrix with Jordan
type `(2, 1)` has border rank at least seven. The centralizer is the endomorphism algebra of
`ℂ[t]/(t²) ⊕ ℂ`, with basis `φ⁰₁₁, φ¹₁₁, φ¹₁₂, φ⁰₂₁, φ⁰₂₂`, where `φᵏᵢⱼ` sends the `j`th generator
to `tᵏ` times the `i`th one. Restricting the first factor to three elements gives a degree-one
Koszul flattening of rank thirteen. -/

namespace PrimaryMatrixCentralizerAlgebras.R003628

open OpenTanuki

/-- The nonzero products `φᵏᵢⱼ φˡⱼₜ = φᵏ⁺ˡᵢₜ` of basis elements, each listed as the indices of the
two factors, the index of the product, and its coefficient. -/
def products : List (ℕ × ℕ × ℕ × ℤ) :=
  [(0, 0, 0, 1), (0, 1, 1, 1), (0, 2, 2, 1), (1, 0, 1, 1), (2, 3, 1, 1), (2, 4, 2, 1), (3, 0, 3, 1), (4, 3, 3, 1), (4, 4, 4, 1)]

/-- The structure constants of the centralizer in the basis `φ⁰₁₁, φ¹₁₁, φ¹₁₂, φ⁰₂₁, φ⁰₂₂`. -/
def c : Fin 5 → Fin 5 → Fin 5 → ℤ := fun i j k =>
  ((products.filter fun p => p.1 = i.val ∧ p.2.1 = j.val ∧ p.2.2.1 = k.val).map
    fun p => p.2.2.2).sum

/-- Three elements of the algebra, given by their coordinates. -/
def P : Matrix (Fin 3) (Fin 5) ℤ :=
  !![0, 0, -1, 1, -1;
    0, -1, 0, 1, 1;
    1, 0, 1, 0, 1]

/-- The restriction of the first mode to these three elements. -/
def restricted : Tensor 3 5 5 ℤ :=
  ![![![0, 0, 0, 1, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, -1, 0, -1, 0], ![0, 0, -1, 0, -1]],
    ![![0, -1, 0, 1, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]],
    ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 1, 0, 1, 0], ![0, 0, 1, 0, 1]]]

/-- A square submatrix of size thirteen of the Koszul flattening of the restriction, with a
scaled inverse. -/
theorem koszul_minor : (Tensor.koszulFirst restricted).submatrix
    ![(0, 0), (1, 4), (0, 3), (0, 4), (1, 3), (0, 1), (0, 2), (1, 0), (2, 4), (2, 0), (1, 1), (1, 2), (2, 3)]
    ![((0, 1), 1), ((0, 1), 2), ((0, 1), 3), ((0, 1), 4), ((0, 2), 0), ((0, 2), 1), ((0, 2), 2), ((0, 2), 3), ((0, 2), 4), ((1, 2), 0), ((1, 2), 1), ((1, 2), 2), ((1, 2), 3)] *
    !![0, 0, -2, 0, 2, 0, 0, 0, 0, 0, -2, 0, 2;
    0, 2, 0, -2, 0, 0, 0, 0, 2, 0, 0, -2, 0;
    0, 0, 2, 0, 0, -1, 0, 0, 0, 1, -1, 0, -1;
    0, 0, 0, 2, 0, 0, 0, 0, -2, 0, 0, 0, 0;
    2, 0, -4, 0, 2, 1, 0, 0, 0, -1, -1, 0, 3;
    0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 1, 0, 1;
    0, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0;
    0, 0, 2, 0, 0, -1, 0, 2, 0, 1, -1, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 1, 0, -1] = 2 • 1 := by
  decide +kernel

/-- Over the complex numbers, the border rank is at least seven. -/
theorem main : 7 ≤ borderRank (Tensor.structureConstants (R := ℂ) c) := by
  have h := le_borderRank_of_restricted_koszul (F := ℂ) (fun i j o => c i j o) P restricted
    (by decide +kernel) _ _ _ _ koszul_minor (by norm_num)
  change 13 ≤ (3 - 1) * borderRank (Tensor.structureConstants (R := ℂ) c) at h
  omega

end PrimaryMatrixCentralizerAlgebras.R003628
