import Catalogue.RectangularBands
import Catalogue.Properties.Support.MagmasSemigroupsQuandles

/-! The properties of the rectangular bands `I × Λ` that the record O000643 asserts, with
`I = Fin m` and `Λ = Fin n`: associativity and idempotence (`isAssociative`, `isIdempotent`), and,
for `m ≥ 2` and `n ≥ 1`, neither commutativity nor a two-sided identity (`not_isCommutative`,
`not_isUnital`), and by the mirror argument the same for `m ≥ 1` and `n ≥ 2`
(`not_isCommutative_of_two_le_right`, `not_isUnital_of_two_le_right`). -/

namespace Catalogue.RectangularBands

open Properties

variable {m n : ℕ}

/-- The rectangular band `I × Λ` is associative: both bracketings of `(i, λ)(j, μ)(k, ν)` equal
`(i, ν)`. -/
theorem isAssociative (m n : ℕ) : IsAssociative (RectangularBands m n) :=
  isAssociative_iff.2 fun _ _ _ => rfl

/-- The rectangular band `I × Λ` is idempotent: `(i, λ)(i, λ) = (i, λ)`. -/
theorem isIdempotent (m n : ℕ) : IsIdempotent (RectangularBands m n) := fun _ => rfl

/-- For `m ≥ 2` and `n ≥ 1`, the rectangular band `I × Λ` is not commutative:
`(1, 1)(2, 1) = (1, 1)` and `(2, 1)(1, 1) = (2, 1)`. -/
theorem not_isCommutative (hm : 2 ≤ m) (hn : 0 < n) : ¬ IsCommutative (RectangularBands m n) :=
  not_isCommutative_of (x := ⟨⟨0, by omega⟩, ⟨0, hn⟩⟩) (y := ⟨⟨1, hm⟩, ⟨0, hn⟩⟩) fun h => by
    simpa [mul_def] using congrArg RectangularBands.i h

/-- For `m ≥ 2` and `n ≥ 1`, the rectangular band `I × Λ` is not unital: an identity `(j, μ)`
would satisfy `(j, μ)(i, λ) = (j, λ) = (i, λ)` for an `i ≠ j`. -/
theorem not_isUnital (hm : 2 ≤ m) (hn : 0 < n) : ¬ Properties.IsUnital (RectangularBands m n) :=
  not_isUnital_of fun u => by
    obtain ⟨i, hi⟩ : ∃ i : Fin m, i ≠ u.i :=
      if h : u.i = ⟨0, by omega⟩ then ⟨⟨1, hm⟩, by rw [h]; simp [Fin.ext_iff]⟩
      else ⟨⟨0, by omega⟩, Ne.symm h⟩
    exact ⟨⟨i, ⟨0, hn⟩⟩, Or.inl fun h => hi (by simpa [mul_def] using (congrArg RectangularBands.i h).symm)⟩

/-- For `m ≥ 1` and `n ≥ 2`, the rectangular band `I × Λ` is not commutative:
`(1, 1)(1, 2) = (1, 2)` and `(1, 2)(1, 1) = (1, 1)`. -/
theorem not_isCommutative_of_two_le_right (hm : 0 < m) (hn : 2 ≤ n) :
    ¬ IsCommutative (RectangularBands m n) :=
  not_isCommutative_of (x := ⟨⟨0, hm⟩, ⟨0, by omega⟩⟩) (y := ⟨⟨0, hm⟩, ⟨1, hn⟩⟩) fun h => by
    simpa [mul_def] using congrArg RectangularBands.l h

/-- For `m ≥ 1` and `n ≥ 2`, the rectangular band `I × Λ` is not unital: an identity `(j, μ)`
would satisfy `(i, λ)(j, μ) = (i, μ) = (i, λ)` for a `λ ≠ μ`. -/
theorem not_isUnital_of_two_le_right (hm : 0 < m) (hn : 2 ≤ n) :
    ¬ Properties.IsUnital (RectangularBands m n) :=
  not_isUnital_of fun u => by
    obtain ⟨l, hl⟩ : ∃ l : Fin n, l ≠ u.l :=
      if h : u.l = ⟨0, by omega⟩ then ⟨⟨1, hn⟩, by rw [h]; simp [Fin.ext_iff]⟩
      else ⟨⟨0, by omega⟩, Ne.symm h⟩
    exact ⟨⟨⟨0, hm⟩, l⟩, Or.inr fun h => hl (by simpa [mul_def] using (congrArg RectangularBands.l h).symm)⟩

end Catalogue.RectangularBands
