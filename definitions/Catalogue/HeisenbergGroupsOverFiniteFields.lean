import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.LinearCombination

/-! O000712 (Heisenberg groups over finite fields). The Heisenberg group `H_{2n+1}(q)` is the set of
the triples `(a, b, c)` with `a, b ∈ 𝔽_q^n` and `c ∈ 𝔽_q`, with the product
`(a, b, c)(a', b', c') := (a + a', b + b', c + c' + a · b')`. In Lean the triples have entries in a
commutative ring `K`, which is the record's group for the field `K = 𝔽_q`, and `a · b'` is Mathlib's
`dotProduct`. -/

namespace Catalogue

/-- The element `(a, b, c)` of the Heisenberg group `H_{2n+1}(K)`, with `a, b : Fin n → K` and
`c : K`. -/
@[ext]
structure HeisenbergGroupsOverFiniteFields (n : ℕ) (K : Type*) where
  /-- The first vector `a ∈ K^n`. -/
  a : Fin n → K
  /-- The second vector `b ∈ K^n`. -/
  b : Fin n → K
  /-- The central coordinate `c ∈ K`. -/
  c : K

namespace HeisenbergGroupsOverFiniteFields

variable {n : ℕ} {K : Type*} [CommRing K]

/-- The product `(a, b, c)(a', b', c') := (a + a', b + b', c + c' + a · b')`. -/
instance : Mul (HeisenbergGroupsOverFiniteFields n K) :=
  ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a ⬝ᵥ y.b⟩⟩

/-- The identity `(0, 0, 0)`. -/
instance : One (HeisenbergGroupsOverFiniteFields n K) := ⟨⟨0, 0, 0⟩⟩

/-- The inverse `(a, b, c)⁻¹ := (-a, -b, -c + a · b)`. -/
instance : Inv (HeisenbergGroupsOverFiniteFields n K) := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a ⬝ᵥ x.b⟩⟩

/-- The coordinates of a product. -/
theorem mul_def (x y : HeisenbergGroupsOverFiniteFields n K) :
    x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a ⬝ᵥ y.b⟩ := rfl

/-- The Heisenberg group over a commutative ring is a group. -/
instance : Group (HeisenbergGroupsOverFiniteFields n K) :=
  Group.ofLeftAxioms
    (fun x y z => by
      simp only [mul_def, HeisenbergGroupsOverFiniteFields.mk.injEq, add_assoc, true_and]
      rw [add_dotProduct, dotProduct_add]
      ring)
    (fun x => by
      show (⟨0 + x.a, 0 + x.b, 0 + x.c + (0 : Fin n → K) ⬝ᵥ x.b⟩ : HeisenbergGroupsOverFiniteFields n K) = x
      ext <;> simp)
    (fun x => by
      show (⟨-x.a + x.a, -x.b + x.b, -x.c + x.a ⬝ᵥ x.b + x.c + (-x.a) ⬝ᵥ x.b⟩ :
        HeisenbergGroupsOverFiniteFields n K) = ⟨0, 0, 0⟩
      ext <;> simp only [neg_dotProduct, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] <;> ring)

/-- The Heisenberg group over a finite ring is finite, with the triples `(a, b, c)` as its
elements. -/
def equivProd : HeisenbergGroupsOverFiniteFields n K ≃ (Fin n → K) × (Fin n → K) × K where
  toFun x := (x.a, x.b, x.c)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equality is decided coordinatewise, through the triples `(a, b, c)`. -/
instance [DecidableEq K] : DecidableEq (HeisenbergGroupsOverFiniteFields n K) := fun x y =>
  decidable_of_iff (equivProd x = equivProd y) equivProd.injective.eq_iff

instance [Fintype K] [DecidableEq K] : Fintype (HeisenbergGroupsOverFiniteFields n K) :=
  Fintype.ofEquiv _ equivProd.symm

end HeisenbergGroupsOverFiniteFields

end Catalogue
