import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.Gametic
import Catalogue.MendelianGameticAlgebras

/-! Over every field in which `2` is invertible, multiplication in the Mendelian gametic algebra
with `n ≥ 2` alleles has tensor rank at least `n`. Its structure constants are the library tensor
`Tensor.gametic`, whose first flattening has a diagonal minor of size `n`
(`Tensor.le_borderRank_gametic`); this bounds the border rank, and hence the tensor rank. -/

namespace MendelianGameticAlgebras.R007096

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F` in which `2` is invertible, multiplication in the gametic algebra with `n ≥
2` alleles has tensor rank at least `n`. -/
theorem main (n : ℕ) (hn : 2 ≤ n) (F : Type*) [Field F] [Invertible (2 : F)] :
    n ≤ bilinearRank (mendelianGameticMultiplication n F) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h := Tensor.le_borderRank_gametic (F := F) (isUnit_of_invertible (2 : F)).ne_zero m
  exact (h.trans (borderRank_le_tensorRank _)).trans_eq (algebraRank_structAlg _).symm

end MendelianGameticAlgebras.R007096
