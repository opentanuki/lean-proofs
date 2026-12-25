import Catalogue.RankHelpers.ResidueFieldTransfer
import Catalogue.IntegersModuloN

/-! For every `n ≥ 2`, modular multiplication `(a, b) ↦ a b mod n`, a bilinear map of rank
one modules over `ℤ/n`, has tensor rank at least `1`. The ring is unital with the basis `1`, and
`ℤ/n` is a field only for prime `n`, so the bound comes from reducing modulo a maximal ideal,
where the product of the identity with itself is not zero. -/

namespace IntegersModuloN.R009050

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- For every `n ≥ 2`, multiplication in `ℤ/n` has tensor rank at least `1` over `ℤ/n`. -/
theorem main (n : ℕ) [Fact (1 < n)] : 1 ≤ bilinearRank (modularMultiplication n) := by
  exact le_algebraRank_of_left_unit (IntegersModuloN.basis n) 1 one_mul

end IntegersModuloN.R009050
