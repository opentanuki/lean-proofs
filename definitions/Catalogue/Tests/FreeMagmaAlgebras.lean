import Catalogue.FreeMagmaAlgebras

/-! Checks of the definitions of the free magmas and their algebras against the records O000630
and O000631: the degree of a word with three letters, and the difference of the two bracketings of
a word of degree three. -/

namespace Catalogue.Tests.FreeMagmaAlgebras

open Catalogue

/-- The word `(x_1x_2)x_1` of `M_2` has degree three. -/
example : FreeMagma.length ((FreeMagma.of 0 * FreeMagma.of 1) * FreeMagma.of 0 : FreeMagmas 2) = 3 := by
  decide

/-- The bracketings `(x_1x_1)x_1` and `x_1(x_1x_1)` of `M_1` are different words. -/
example : ((FreeMagma.of 0 * FreeMagma.of 0) * FreeMagma.of 0 : FreeMagmas 1) ≠
    FreeMagma.of 0 * (FreeMagma.of 0 * FreeMagma.of 0) := by
  decide

end Catalogue.Tests.FreeMagmaAlgebras
