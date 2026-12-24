import Catalogue.ReesMatrixSemigroups
import Catalogue.Properties.Support.MagmasSemigroupsQuandles

/-! The properties of the Rees matrix semigroups `𝓜[G; I, Λ; P]` that the record O000641 asserts,
with `I = Fin m` and `Λ = Fin n`.

* `𝓜[G; I, Λ; P]` is associative (`isAssociative`): both bracketings of a product of three
  triples are `(i, g p_{λ j} h p_{μ k} f, ν)`.
* For the trivial group it is idempotent (`isIdempotent`), and for `m = n = 1` it is unital, with
  identity `(1, p_{11}⁻¹, 1)` (`isUnital`).
* For `m ≥ 2` and `n ≥ 1` it is not commutative (`not_isCommutative`): the products of
  `(1, g, 1)` and `(2, h, 1)` in the two orders have the first entries `1` and `2`. -/

namespace Catalogue.ReesMatrixSemigroups

open Properties

variable {G : Type*} [Group G] {m n : ℕ}

/-- The Rees matrix semigroup `𝓜[G; I, Λ; P]` is associative: both bracketings of
`(i, g, λ)(j, h, μ)(k, f, ν)` equal `(i, g p_{λ j} h p_{μ k} f, ν)`. -/
theorem isAssociative (P : Matrix (Fin n) (Fin m) G) :
    IsAssociative (ReesMatrixSemigroups G m n P) :=
  isAssociative_iff.2 fun x y z => by simp only [mul_def, mul_assoc]

/-- For the trivial group `G`, the Rees matrix semigroup `𝓜[G; I, Λ; P]` is idempotent:
`(i, 1, λ)(i, 1, λ) = (i, 1, λ)`. -/
theorem isIdempotent [Subsingleton G] (P : Matrix (Fin n) (Fin m) G) :
    IsIdempotent (ReesMatrixSemigroups G m n P) := fun x => by
  rw [mul_def]
  ext
  · rfl
  · exact Subsingleton.elim _ _
  · rfl

/-- For `m = n = 1`, the Rees matrix semigroup `𝓜[G; I, Λ; P]` is unital: `(1, p_{11}⁻¹, 1)` is
the identity, the image of the identity of `G` under the isomorphism `g ↦ (1, g p_{11}⁻¹, 1)`. -/
theorem isUnital (P : Matrix (Fin 1) (Fin 1) G) :
    Properties.IsUnital (ReesMatrixSemigroups G 1 1 P) :=
  isUnital_of_one ⟨0, (P 0 0)⁻¹, 0⟩ fun x => by
    obtain ⟨i, g, l⟩ := x
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : l = 0 := Subsingleton.elim _ _
    simp [mul_def]

/-- For `m ≥ 2` and `n ≥ 1`, the Rees matrix semigroup `𝓜[G; I, Λ; P]` is not commutative: the
products of `(1, 1, 1)` and `(2, 1, 1)` in the two orders have the first entries `1` and `2`. -/
theorem not_isCommutative (hm : 2 ≤ m) (hn : 0 < n) (P : Matrix (Fin n) (Fin m) G) :
    ¬ IsCommutative (ReesMatrixSemigroups G m n P) :=
  not_isCommutative_of (x := ⟨⟨0, by omega⟩, 1, ⟨0, hn⟩⟩) (y := ⟨⟨1, hm⟩, 1, ⟨0, hn⟩⟩) fun h => by
    simpa [mul_def] using congrArg ReesMatrixSemigroups.i h

end Catalogue.ReesMatrixSemigroups
