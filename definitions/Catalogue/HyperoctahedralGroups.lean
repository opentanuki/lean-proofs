import Catalogue.CyclicGroups
import Catalogue.WreathProductGroupAlgebras

/-! O000719 (Hyperoctahedral groups). The hyperoctahedral group `W(B_n)` is the wreath product
`C_2 ≀ S_n` of the signed permutations, so in Lean it is the wreath product
`Catalogue.WreathProduct (CyclicGroups 2) n` of record O000360, with the sign `-1` of `C_2` written
as `Multiplicative.ofAdd 1`. -/

namespace Catalogue

/-- The hyperoctahedral group `W(B_n) = C_2 ≀ S_n` of the signed permutations of `n` letters. -/
abbrev HyperoctahedralGroups (n : ℕ) : Type := WreathProduct (CyclicGroups 2) n

end Catalogue
