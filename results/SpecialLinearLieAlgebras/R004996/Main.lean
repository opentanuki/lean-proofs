import SpecialLinearLieAlgebras.R004995.Main
import OpenTanuki.Border.Basic

/-! Over every field, the bracket of `𝔰𝔩_4` has border rank at most `75`, since its tensor rank is
at most `75`. -/

namespace SpecialLinearLieAlgebras.R004996

open OpenTanuki

/-- Over every field, the border rank of the bracket of `𝔰𝔩_4` is at most `75`. -/
theorem main (F : Type*) [Field F] :
    borderRank (fun a b c => (R004995.bracketTensor a b c : F) : Tensor 15 15 15 F) ≤ 75 :=
  (borderRank_le_tensorRank _).trans (R004995.main F)

end SpecialLinearLieAlgebras.R004996
