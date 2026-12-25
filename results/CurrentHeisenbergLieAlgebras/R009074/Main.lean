import OpenTanuki.Algebra.NaiveBounds
import Catalogue.RankHelpers.CurrentHeisenbergLieAlgebras
/-! Over every field `F`, the Lie bracket of the current Heisenberg Lie algebra
`𝔥_{2m+1}(F) ⊗ F[t]/(t^2)` has tensor rank at least `4 m`. An element `x` with `[x, y] = 0` for
every `y` has no component along the basis elements `x_i t^s` and `y_i t^s`, because the bracket
with the partner `y_i` or `x_i` has the coordinate `± x_a` at `z t^s`. So the kernel of the
flattening `x ↦ [x, ·]` lies in the span of `z` and `z t`, and the rank is at least
`(4 m + 2) - 2`. -/

namespace CurrentHeisenbergLieAlgebras.R009074

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the bracket of `𝔥_{2m+1}(F) ⊗ F[t]/(t^2)` has tensor rank at
least `4 m`. -/
theorem main (m : ℕ) (F : Type*) [Field F] :
    4 * m ≤ bilinearRank (currentHeisenbergLieBracket m F) := by
  exact CurrentHeisenbergLieAlgebras.le_bilinearRank_bracket m F

end CurrentHeisenbergLieAlgebras.R009074
