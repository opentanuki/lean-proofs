import Catalogue.HeisenbergGroupsOverFiniteFields
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod

/-! The Heisenberg group `H_{2n+1}(q)` over a finite field `K` with `q` elements is the set of
triples `(a, b, c) ∈ K^n × K^n × K` with a twisted product, so it is finite of order
`q^{2n+1}`. -/

namespace Catalogue.HeisenbergGroupsOverFiniteFields

/-- The Heisenberg group over a finite field is finite, since its elements are the triples
`(a, b, c) ∈ K^n × K^n × K`. -/
instance instFinite (n : ℕ) (K : Type) [Field K] [Finite K] :
    Finite (HeisenbergGroupsOverFiniteFields n K) :=
  Finite.of_equiv _ equivProd.symm

/-- Let `K` be a finite field with `q` elements. Then the Heisenberg group `H_{2n+1}(q)` has
`q^{2n+1}` elements. -/
theorem natCard_eq (n : ℕ) (K : Type) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q) :
    Nat.card (HeisenbergGroupsOverFiniteFields n K) = q ^ (2 * n + 1) := by
  rw [Nat.card_congr equivProd, Nat.card_prod, Nat.card_prod, Nat.card_fun,
    Nat.card_eq_fintype_card, hq, Nat.card_fin]
  ring

open Matrix in
/-- The commutator of two elements `x = (a, b, c)` and `y = (a', b', c')` of `H_{2n+1}(K)` is the
central element `x⁻¹ y⁻¹ x y = (0, 0, a · b' - a' · b)`. -/
theorem commutator_eq {n : ℕ} {K : Type} [Field K] (x y : HeisenbergGroupsOverFiniteFields n K) :
    x⁻¹ * y⁻¹ * x * y = ⟨0, 0, x.a ⬝ᵥ y.b - y.a ⬝ᵥ x.b⟩ := by
  have hx : x⁻¹ = ⟨-x.a, -x.b, -x.c + x.a ⬝ᵥ x.b⟩ := rfl
  have hy : y⁻¹ = ⟨-y.a, -y.b, -y.c + y.a ⬝ᵥ y.b⟩ := rfl
  rw [hx, hy]
  ext
  · simp only [mul_def, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
    ring
  · simp only [mul_def, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
    ring
  · simp only [mul_def, add_dotProduct, neg_dotProduct, dotProduct_neg]
    rw [dotProduct_comm y.a x.b]
    ring

open Matrix in
/-- Let `K` be a finite field with `q` elements and `n ≥ 1`. Then the commutators of `H_{2n+1}(q)`
are exactly its `q` central elements `(0, 0, c)`, so there are `q` distinct commutators. -/
theorem card_commutators (n : ℕ) (hn : 1 ≤ n) (K : Type) [Field K] [Fintype K] [DecidableEq K]
    {q : ℕ} (hq : Fintype.card K = q) :
    (Finset.univ.image fun p : HeisenbergGroupsOverFiniteFields n K ×
      HeisenbergGroupsOverFiniteFields n K => p.1⁻¹ * p.2⁻¹ * p.1 * p.2).card = q := by
  have himage : (Finset.univ.image fun p : HeisenbergGroupsOverFiniteFields n K ×
      HeisenbergGroupsOverFiniteFields n K => p.1⁻¹ * p.2⁻¹ * p.1 * p.2) =
      Finset.univ.image fun c : K => (⟨0, 0, c⟩ : HeisenbergGroupsOverFiniteFields n K) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨x, y, rfl⟩
      exact ⟨_, (commutator_eq x y).symm⟩
    · rintro ⟨c, rfl⟩
      refine ⟨⟨Pi.single ⟨0, hn⟩ 1, 0, 0⟩, ⟨0, Pi.single ⟨0, hn⟩ c, 0⟩, ?_⟩
      rw [commutator_eq]
      simp
  rw [himage, Finset.card_image_of_injective _ fun c c' h => by
    simpa using congrArg HeisenbergGroupsOverFiniteFields.c h, Finset.card_univ, hq]

end Catalogue.HeisenbergGroupsOverFiniteFields
