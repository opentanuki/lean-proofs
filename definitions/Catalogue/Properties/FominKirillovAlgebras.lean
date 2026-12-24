import Catalogue.FominKirillovAlgebras
import Catalogue.Properties.Support.LocalQuiverHopf

/-! The properties of the Fomin-Kirillov algebra `E_3` that the record O000273 asserts for
`n ∈ {3, 4, 5}`, proved for `n = 3`, the case that `Catalogue.FominKirillovAlgebras` defines, and
its commutativity.

* `E_3` is associative (`isAssociative`) and unital, with the empty word as identity
  (`isUnital`), over every field `F`.
* `E_3` is local over every field `F` (`isLocal`): the length of the basis words is a weight that
  the product does not lower, checked on the integer structure constants by evaluation
  (`intTensor_weight`), and the empty word is the only word of length `0`.
* `E_3` is not commutative over any field `F` (`not_isCommutative`): `ab` is a basis word, while
  `ba` is another. -/

namespace Catalogue

open OpenTanuki Finset Properties Properties.LocalQuiverHopf HopfQuiverLocal

namespace FominKirillovAlgebras

/-- `E_3` is associative over every field `F`. -/
theorem isAssociative (F : Type*) [Field F] : IsAssociative (FominKirillovAlgebras F) :=
  isAssociative_ring

/-- `E_3` is unital, with the empty word as identity, over every field `F`. -/
theorem isUnital (F : Type*) [Field F] : Properties.IsUnital (FominKirillovAlgebras F) :=
  isUnital_ring

/-- The length of the `i`-th basis word. -/
def wordLength (i : Fin 12) : ℕ := (words.getD i []).length

/-- The integer structure constants do not lower the length of words: `intTensor i j k ≠ 0`
forces `|w_i| + |w_j| ≤ |w_k|`, checked by evaluation. -/
theorem intTensor_weight :
    ∀ i j k : Fin 12, intTensor i j k ≠ 0 → wordLength i + wordLength j ≤ wordLength k := by
  decide +kernel

/-- `E_3` is local over every field `F`: the words of positive length span a nilpotent ideal whose
quotient is `F`. -/
theorem isLocal (F : Type*) [Field F] : IsLocal (FominKirillovAlgebras F) :=
  isLocal_of_weight_field _ _ _ _ 0 (fun k => by
      show ((if k = 0 then 1 else 0 : ℤ) : F) = _
      split_ifs <;> simp)
    wordLength (by decide) (fun i j k h => intTensor_weight i j k fun h0 => h (by
      show ((intTensor i j k : ℤ) : F) = 0
      rw [h0, Int.cast_zero]))

/-- `E_3` is not commutative over any field `F`: the product `ab` is the basis word `ab`, while
`ba` is the basis word `ba`. -/
theorem not_isCommutative (F : Type*) [Field F] : ¬IsCommutative (FominKirillovAlgebras F) :=
  not_isCommutative_of_tensor (i := 1) (j := 2) (k := 4) (by
    show ((intTensor 1 2 4 : ℤ) : F) ≠ ((intTensor 2 1 4 : ℤ) : F)
    rw [show intTensor 1 2 4 = 1 from rfl, show intTensor 2 1 4 = 0 from rfl, Int.cast_one,
      Int.cast_zero]
    exact one_ne_zero)

end FominKirillovAlgebras

end Catalogue
