import Catalogue.FreeNilpotentLieAlgebras
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.IntegerCertificate
import OpenTanuki.Catalogue.KoszulCertificate
import Mathlib.Analysis.Complex.Basic

/-! Over the complex numbers, the bracket of the free nilpotent Lie algebra `𝔣_{2,3}` with the Hall basis
`x, y, [x, y], [x, [x, y]], [y, [x, y]]` has tensor rank `5`. In the coordinates `a_1, a_2, a_3` of
`x, y, [x, y]` the bracket has the coordinates `a_1 b_2 - a_2 b_1`, `a_1 b_3 - a_3 b_1` and `a_2 b_3 - a_3 b_2`,
a cross product, and five products of linear forms suffice. Restricting the first factor to `x`, `y` and
`[x, y]` gives a Koszul flattening with a `9 × 9` submatrix whose integer inverse has the scale `-2`, so the
border rank is at least `5`. -/

namespace FreeNilpotentLieAlgebras.R004822
open OpenTanuki OpenTanuki.Phase1 Catalogue

/-- The Hall element of index `k`. -/
def ix (k : Fin 5) : Fin (FreeNilpotentLieAlgebras.hallList 2 3).length := Fin.cast (by decide) k

/-- The left factors of the decomposition. -/
def leftZ : Fin 5 → Fin (FreeNilpotentLieAlgebras.hallList 2 3).length → ℤ := ![![1, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![-1, 0, 0, 0, 0], ![0, 1, 1, 0, 0], ![0, 1, 0, 0, 0]]

/-- The right factors of the decomposition. -/
def rightZ : Fin 5 → Fin (FreeNilpotentLieAlgebras.hallList 2 3).length → ℤ := ![![0, 0, -1, 0, 0], ![-1, -1, 0, 0, 0], ![0, 1, 1, 0, 0], ![-1, 0, 0, 0, 0], ![-1, 0, 1, 0, 0]]

/-- The output factors of the decomposition. -/
def outZ : Fin 5 → Fin (FreeNilpotentLieAlgebras.hallList 2 3).length → ℤ := ![![0, 0, 1, -1, 0], ![0, 0, 0, 0, 1], ![0, 0, -1, 0, 0], ![0, 0, 0, 1, -1], ![0, 0, 1, -1, 1]]

/-- The restriction of the first factor to `x`, `y` and `[x, y]`. -/
def formsZ : Fin 3 → Fin (FreeNilpotentLieAlgebras.hallList 2 3).length → ℤ := ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0]]

/-- The rows of the Koszul minor. -/
def rowsZ : Fin 9 → Fin 3 × Fin (FreeNilpotentLieAlgebras.hallList 2 3).length := ![(0, ix 1), (2, ix 0), (1, ix 0), (2, ix 1), (0, ix 2), (1, ix 2), (0, ix 0), (2, ix 2), (1, ix 1)]

/-- The columns of the Koszul minor. -/
def colsZ : Fin 9 → (Fin 3 × Fin 3) × Fin (FreeNilpotentLieAlgebras.hallList 2 3).length := ![((0, 1), ix 3), ((1, 2), ix 4), ((0, 2), ix 2), ((1, 2), ix 2), ((0, 2), ix 4), ((1, 2), ix 3), ((0, 1), ix 4), ((0, 1), ix 2), ((0, 2), ix 3)]

/-- The inverse of the Koszul minor up to the scale `-2`. -/
def invZ : Fin 9 → Fin 9 → ℤ := ![![0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 1, 1], ![0, 0, 0, 2, 0, 0, 0, 0, 0], ![0, -2, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -2, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, -1, 1], ![0, 0, 0, 0, 0, 0, 1, 1, -1]]

/-- The structure constants over `ℂ` are the images of the integer ones. -/
theorem tensor_cast (a b c : Fin (FreeNilpotentLieAlgebras.hallList 2 3).length) :
    FreeNilpotentLieAlgebras.tensor 2 3 ℂ a b c =
      ((FreeNilpotentLieAlgebras.tensor 2 3 ℤ a b c : ℤ) : ℂ) := by
  simp [FreeNilpotentLieAlgebras.tensor, Int.cast_list_sum, List.map_map, Function.comp_def]

theorem tensor_eq : FreeNilpotentLieAlgebras.tensor 2 3 ℂ =
    fun a b c => ((FreeNilpotentLieAlgebras.tensor 2 3 ℤ a b c : ℤ) : ℂ) := by
  funext a b c
  exact tensor_cast a b c

set_option maxHeartbeats 4000000 in
theorem decomp : ∀ a b c, FreeNilpotentLieAlgebras.tensor 2 3 ℤ a b c =
    ∑ t, leftZ t a * rightZ t b * outZ t c := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem koszul : ∀ x y, ∑ z, koszulRestrictedEntry (FreeNilpotentLieAlgebras.tensor 2 3 ℤ) formsZ
    (rowsZ x) (colsZ z) * invZ z y = if x = y then -2 else 0 := by
  decide +kernel

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.freeNilpotentLieBracket 2 3 ℂ) = 5 := by
  have e : OpenTanuki.bilinearRank (Catalogue.freeNilpotentLieBracket 2 3 ℂ) =
      tensorRank (FreeNilpotentLieAlgebras.tensor 2 3 ℂ) := algebraRank_structAlg _
  rw [e, tensor_eq]
  have hup := tensorRank_le_of_int ℂ _ leftZ rightZ outZ decomp
  have hlow := le_borderRank_of_int_koszul ℂ (FreeNilpotentLieAlgebras.tensor 2 3 ℤ) formsZ rowsZ colsZ
    invZ (-2) koszul (by norm_num)
  have hb := borderRank_le_tensorRank
    (fun a b c => ((FreeNilpotentLieAlgebras.tensor 2 3 ℤ a b c : ℤ) : ℂ))
  change 9 ≤ 2 * _ at hlow
  omega

end FreeNilpotentLieAlgebras.R004822