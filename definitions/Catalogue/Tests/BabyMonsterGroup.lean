import Catalogue.BabyMonsterGroup

/-! Checks of the definition of O000543 (Baby Monster group): the recorded order of the Baby Monster
agrees with its factorization `2^41 · 3^13 · 5^6 · 7^2 · 11 · 13 · 17 · 19 · 23 · 31 · 47`. -/

namespace Catalogue.Tests.BabyMonsterGroup

/-- The order `|𝔹|` used in the definition has the factorization of the record. -/
example : Catalogue.BabyMonsterGroup.order =
    2 ^ 41 * 3 ^ 13 * 5 ^ 6 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 47 := by
  decide +kernel

end Catalogue.Tests.BabyMonsterGroup
