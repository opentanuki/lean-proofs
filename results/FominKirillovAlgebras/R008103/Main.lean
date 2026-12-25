import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.FominKirillovAlgebras

/-! Over every field `F`, multiplication in the Fomin-Kirillov algebra `E_3` has tensor rank at most
`57`: one product for each of the `57` pairs of basis elements with a nonzero product, a number that
`decide` counts over the integers. -/

namespace FominKirillovAlgebras.R008103

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- The structure constants of `E_3` over the integers. -/
def Tz : Tensor 12 12 12 ℤ := FominKirillovAlgebras.intTensor

/-- Over every field `F`, multiplication in the Fomin-Kirillov algebra `E_3` has tensor rank at most
`57`. -/
theorem main (F : Type*) [Field F] :
    bilinearRank (fominKirillovMultiplication F) ≤ 57 := by
  have hT : ∀ a b c, FominKirillovAlgebras.tensor F a b c = (Tz a b c : F) :=
    fun _ _ _ => rfl
  have hcard : (Finset.univ.filter fun p : Fin 12 × Fin 12 => ∃ o, Tz p.1 p.2 o ≠ 0).card =
      57 := by
    decide +kernel
  rw [← hcard]
  show algebraRank F (FominKirillovAlgebras F) ≤ _
  rw [algebraRank_structAlg]
  exact tensorRank_le_card_int_support _ Tz fun a b c h => by rw [hT, h, Int.cast_zero]

end FominKirillovAlgebras.R008103
