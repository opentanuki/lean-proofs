import OpenTanuki.Catalogue.StructureConstants
import OpenTanuki.Catalogue.KoszulRestriction
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the exterior algebra `Λ(ℂ^2)` has border rank at
least five. Restricting the first factor to `1`, `e₁`, and `e₂` gives a degree-one Koszul
flattening of rank 9. -/

namespace ExteriorAlgebras.R003388

open OpenTanuki

/-- The number of pairs `(s, t)` with `s > t`, `s` in the set `S`, and `t` in the set `T`, for
subsets of `{0, …, n − 1}` encoded by their bits. -/
def inversions (n S T : ℕ) : ℕ :=
  ((List.range n).map fun s =>
    if S.testBit s then ((List.range s).filter fun t => T.testBit t).length else 0).sum

/-- The structure constants of the exterior algebra of `Rⁿ` in the basis `e_S`, indexed by the
integer whose bits are the elements of `S`: `e_S e_T = (-1)^N(S, T) e_(S ∪ T)` for disjoint
`S` and `T`, and `e_S e_T = 0` otherwise. -/
def c (n : ℕ) : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → ℤ := fun S T U =>
  if S.val &&& T.val = 0 ∧ U.val = S.val ||| T.val then (-1) ^ inversions n S T else 0

/-- The rows of `1`, `e₁`, and `e₂`. -/
def P : Matrix (Fin 3) (Fin 4) ℤ :=
  !![1, 0, 0, 0;
    0, 1, 0, 0;
    0, 0, 1, 0]

/-- The restriction of the first mode to `1`, `e₁`, and `e₂`. -/
def restricted : Tensor 3 4 4 ℤ :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]],
    ![![0, 0, 1, 0], ![0, 0, 0, -1], ![0, 0, 0, 0], ![0, 0, 0, 0]]]

/-- A square submatrix of size 9 of the Koszul flattening of the restriction, with a scaled inverse. -/
theorem koszul_minor : (Tensor.koszulFirst restricted).submatrix
    ![(1, 0), (0, 0), (1, 2), (0, 2), (2, 0), (2, 1), (1, 1), (0, 1), (2, 2)]
    ![((0, 1), 0), ((0, 1), 1), ((0, 1), 2), ((0, 1), 3), ((0, 2), 0), ((0, 2), 1), ((0, 2), 2), ((0, 2), 3), ((1, 2), 3)] *
    !![-2, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, -1, 0, 1;
    0, 0, -2, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 2, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -2, 0, 0, 0, 0;
    0, 0, 0, 0, 0, -2, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 1, 0, -1;
    0, 0, 0, 0, 0, 0, 0, -2, 0;
    0, -1, 0, 0, 0, 0, -1, 0, -1] = 2 • 1 := by
  decide +kernel

/-- Over the complex numbers, the border rank is at least five. -/
theorem main : 5 ≤ borderRank (Tensor.structureConstants (R := ℂ) (c 2)) := by
  have h := le_borderRank_of_restricted_koszul (F := ℂ) (fun i j o => c 2 i j o) P restricted
    (by decide +kernel) _ _ _ _ koszul_minor (by norm_num)
  change 9 ≤ (3 - 1) * borderRank (Tensor.structureConstants (R := ℂ) (c 2)) at h
  omega

end ExteriorAlgebras.R003388
