import Catalogue.SplitSimpleLieAlgebras
import Catalogue.Properties.Support.Lie

/-! Properties of the split simple Lie algebras `𝔤_Φ(F)` that the record O000202 asserts, for the
Cartan types whose structure constants are checked in Lean.

* For every Cartan type `Φ` whose brackets pass the computational check `SplitSimpleLie.lieCheck`
  of the Lie identities on basis elements, the bracket of `𝔤_Φ(F)` is a Lie bracket
  (`isLie_of_lieCheck`). The check passes for `A_1`, `A_2`, `A_3`, `B_2`, `B_3`, `C_3`, and `G_2`
  (`isLie`). For the other types the check is not carried out in Lean, and simplicity is not proved
  here. -/

namespace Catalogue

open OpenTanuki Properties

namespace SplitSimpleLieAlgebras

/-- For every Cartan type whose brackets pass the check of the Lie identities, the bracket of
`𝔤_Φ(F)` is a Lie bracket. -/
theorem isLie_of_lieCheck {t : CartanType}
    (h : SplitSimpleLie.lieCheck (dim t) (bracketBasis t) = true) (F : Type*) [Field F]
    [CharZero F] : IsLie (SplitSimpleLieAlgebras t F) :=
  isLie_of_leibniz (mul_self_of_lieCheck h) (leibniz_of_lieCheck h)

/-- For the Cartan types `A_1`, `A_2`, `A_3`, `B_2`, `B_3`, `C_3`, and `G_2`, over every field of
characteristic zero, the bracket of `𝔤_Φ(F)` is a Lie bracket. -/
theorem isLie (t : CartanType)
    (ht : t = .A 1 ∨ t = .A 2 ∨ t = .A 3 ∨ t = .B 2 ∨ t = .B 3 ∨ t = .C 3 ∨ t = .G2)
    (F : Type*) [Field F] [CharZero F] : IsLie (SplitSimpleLieAlgebras t F) := by
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [isLie_of_lieCheck lieCheck_A1 F, isLie_of_lieCheck lieCheck_A2 F,
    isLie_of_lieCheck lieCheck_A3 F, isLie_of_lieCheck lieCheck_B2 F,
    isLie_of_lieCheck lieCheck_B3 F, isLie_of_lieCheck lieCheck_C3 F,
    isLie_of_lieCheck lieCheck_G2 F]

end SplitSimpleLieAlgebras

end Catalogue
