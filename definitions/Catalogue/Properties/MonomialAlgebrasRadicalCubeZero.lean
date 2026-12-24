import Catalogue.MonomialAlgebrasRadicalCubeZero
import Catalogue.Properties.Support.LocalQuiverHopf

/-! The properties of the monomial algebras with radical cube zero `M(r, S)` that the record
O000271 asserts.

* `M(r, S)` is associative, with an identity and without one, over every field `F`
  (`isAssociative`).
* The unital `M(r, S)` is local over every field `F` (`isLocal`): with the weights `0` for `1`,
  `1` for the letters, and `2` for the words, the product does not lower weights, and `1` is the
  only basis element of weight `0`.
* The nonunital `M(r, S)` is nilpotent (`isNilpotentAlgebra`): with the same weights, all
  positive, every product of three elements vanishes. -/

namespace Catalogue

open OpenTanuki Finset Properties Properties.LocalQuiverHopf HopfQuiverLocal

namespace MonomialAlgebrasRadicalCubeZero

/-- `M(r, S)` is associative over every field `F`, with an identity and without one. -/
theorem isAssociative (r s : ℕ) (S : Fin s ↪ Fin r × Fin r) (unital : Bool) (F : Type*)
    [Field F] : IsAssociative (MonomialAlgebrasRadicalCubeZero r s S unital F) :=
  isAssociative_iff.2 (StructAlg.mul_assoc_of_isAssoc tensor_assoc)

/-- The weight of a basis element: `0` for `1`, `1` for a letter, and `2` for a word. -/
def weight {r s : ℕ} {unital : Bool} : Index r s unital → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 2

/-- The product does not lower weights: a product `pq = t` of basis elements has
`w(p) + w(q) ≤ w(t)`. -/
theorem weight_le {r s : ℕ} {unital : Bool} {S : Fin s ↪ Fin r × Fin r}
    (p q t : Index r s unital) (h : IsProduct S p q t) : weight p + weight q ≤ weight t := by
  rcases p with (_ | _) | _ <;> rcases q with (_ | _) | _ <;> rcases t with (_ | _) | _ <;>
    simp only [IsProduct, reduceCtorEq, Sum.inl.injEq] at h <;> simp [weight]

/-- The unital `M(r, S)` is local over every field `F`: the letters and words span a nilpotent
ideal whose quotient is `F`. -/
theorem isLocal (r s : ℕ) (S : Fin s ↪ Fin r × Fin r) (F : Type*) [Field F] :
    IsLocal (MonomialAlgebrasRadicalCubeZero r s S true F) := by
  have hz : ∀ z : Fin (if true then 1 else 0), (z : ℕ) = 0 := fun z => by
    have := z.isLt; simp only [ite_true] at this; omega
  let u : Fin (if true then 1 else 0) := ⟨0, by simp⟩
  have hi₀ : ((indexEquiv r s true).symm (.inl (.inl u)) : ℕ) = 0 := by
    simp [indexEquiv, u]
  have hw : ∀ k, weight (indexEquiv r s true k) = 0 ↔ k = (indexEquiv r s true).symm (.inl (.inl u)) := by
    intro k
    rw [Equiv.eq_symm_apply]
    rcases indexEquiv r s true k with (z | j) | w
    · exact ⟨fun _ => congrArg (fun z => Sum.inl (Sum.inl z)) (Fin.ext ((hz z).trans (hz u).symm)),
        fun _ => rfl⟩
    · exact ⟨fun h => absurd h one_ne_zero, fun h => by cases h⟩
    · exact ⟨fun h => absurd h two_ne_zero, fun h => by cases h⟩
  refine isLocal_of_weight_field _ _ _ _ ((indexEquiv r s true).symm (.inl (.inl u)))
    (fun k => ?_) (fun a => weight (indexEquiv r s true a)) hw (fun a b c h => ?_)
  · show (if (k : ℕ) = 0 then (1 : F) else 0) = _
    congr 1
    rw [eq_iff_iff, Fin.ext_iff, hi₀]
  · simp only [tensor, numbered, relTensor, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at h
    exact weight_le _ _ _ h

/-- The nonunital `M(r, S)` is nilpotent over every field `F`: every product of three elements, in
either bracketing, vanishes. -/
theorem isNilpotentAlgebra (r s : ℕ) (S : Fin s ↪ Fin r × Fin r) (F : Type*) [Field F] :
    IsNilpotentAlgebra (MonomialAlgebrasRadicalCubeZero r s S false F) := by
  have hz : ∀ z : Fin (if false then 1 else 0), False := fun z => by
    have := z.isLt; simp only [Bool.false_eq_true, ite_false] at this; omega
  refine StructAlg.isNilpotentAlgebra_of_weight (fun a => weight (indexEquiv r s false a))
    (fun a => ?_) (fun a b c h => ?_) 2 (fun a => ?_)
  · rcases indexEquiv r s false a with (z | _) | _
    · exact (hz z).elim
    all_goals simp only [weight]; omega
  · simp only [tensor, numbered, relTensor, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at h
    exact weight_le _ _ _ h
  · rcases indexEquiv r s false a with (z | _) | _ <;> simp only [weight] <;> omega

end MonomialAlgebrasRadicalCubeZero

end Catalogue
