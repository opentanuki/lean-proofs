import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.FominKirillovAlgebras

/-! Over every field `F`, the commutator `x y - y x` of the Fomin-Kirillov algebra `E_3` has tensor
rank at most `36`: one product for each of the `36` pairs of basis elements that do not commute, a
number that `decide` counts over the integers. -/

namespace FominKirillovAlgebras.R008104

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- The structure constants of `E_3` over the integers. -/
def Tz : Tensor 12 12 12 ℤ := FominKirillovAlgebras.intTensor

/-- The structure constants of the commutator over the integers. -/
def Cz : Tensor 12 12 12 ℤ := fun i j k => Tz i j k - Tz j i k

/-- Over every field `F`, the commutator `x y - y x` of the Fomin-Kirillov algebra `E_3` has tensor
rank at most `36`. -/
theorem main (F : Type*) [Field F] :
    bilinearRank (fominKirillovCommutator F) ≤ 36 := by
  have hT : ∀ a b c, FominKirillovAlgebras.tensor F a b c = (Tz a b c : F) :=
    fun _ _ _ => rfl
  have hcard : (Finset.univ.filter fun p : Fin 12 × Fin 12 => ∃ o, Cz p.1 p.2 o ≠ 0).card =
      36 := by
    decide +kernel
  rw [← hcard]
  show bilinearRank (LinearMap.mul F (FominKirillovAlgebras F) - (LinearMap.mul F (FominKirillovAlgebras F)).flip) ≤ _
  rw [bilinearRank_structAlg_commutator]
  exact tensorRank_le_card_int_support _ Cz fun a b c h => by
    rw [commutator_cast hT, show Tz a b c - Tz b a c = Cz a b c from rfl, h, Int.cast_zero]

end FominKirillovAlgebras.R008104
