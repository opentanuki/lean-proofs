import SpecialLinearLieAlgebras.R004993.Main
import OpenTanuki.Border.Basic

/-! Over every field, the bracket of `𝔰𝔩_3` has border rank at most `29`, since its tensor rank is
at most `29`. -/

namespace SpecialLinearLieAlgebras.R004994

open OpenTanuki

/-- Over every field, the border rank of the bracket of `𝔰𝔩_3` is at most `29`. -/
theorem main (F : Type*) [Field F] :
    borderRank (fun a b c => (R004993.bracketTensor a b c : F) : Tensor 8 8 8 F) ≤ 29 :=
  (borderRank_le_tensorRank _).trans (R004993.main F)

end SpecialLinearLieAlgebras.R004994
