import Catalogue.HeisenbergGroupsOverFiniteFields
import Catalogue.Properties.Support.GroupFamilies
import Mathlib.FieldTheory.Finite.Basic

/-! The properties of the Heisenberg groups `H_{2n+1}(q)`, for `n ≥ 1`, that the record O000712
asserts: `H_{2n+1}(q)` is neither abelian nor cyclic, is nilpotent of class two and hence solvable,
is a `p`-group for the characteristic `p` of `𝔽_q` and hence supersolvable, and is neither simple nor
perfect. In Lean `H_{2n+1}(K)` is the group of triples `(a, b, c)` over a commutative ring `K`; the
statements hold over every nontrivial commutative ring `K` (nilpotency over every commutative ring),
except the `p`-group property and supersolvability, which hold for every finite field `K`. Its
center contains the triples `(0, 0, c)`, every commutator is such a triple, and the projection
`(a, b, c) ↦ (a, b)` is a homomorphism onto the abelian group `K^{2n}`. -/

namespace Catalogue.HeisenbergGroupsOverFiniteFields

open Catalogue.Properties Catalogue.Properties.GroupFamilies

variable (n : ℕ) (K : Type*) [CommRing K]

/-- The central element `z ≔ (0, 0, 1)`. -/
def z : HeisenbergGroupsOverFiniteFields n K := ⟨0, 0, 1⟩

/-- The triples `(0, 0, c)` are central. -/
theorem central_mem_center (c : K) : (⟨0, 0, c⟩ : HeisenbergGroupsOverFiniteFields n K) ∈
    Subgroup.center (HeisenbergGroupsOverFiniteFields n K) := by
  rw [Subgroup.mem_center_iff]
  intro g
  simp only [mul_def, zero_add, add_zero, dotProduct_zero, zero_dotProduct]
  congr 1; ring

/-- The commutator of `(a, b, c)` and `(a', b', c')` is the central triple
`(0, 0, a · b' - a' · b)`. -/
theorem commutator_eq (x y : HeisenbergGroupsOverFiniteFields n K) :
    x * y * x⁻¹ * y⁻¹ = ⟨0, 0, x.a ⬝ᵥ y.b - y.a ⬝ᵥ x.b⟩ := by
  have hinv : ∀ w : HeisenbergGroupsOverFiniteFields n K, w⁻¹ = ⟨-w.a, -w.b, -w.c + w.a ⬝ᵥ w.b⟩ :=
    fun _ => rfl
  rw [hinv, hinv, mul_def, mul_def, mul_def]
  refine HeisenbergGroupsOverFiniteFields.ext ?_ ?_ ?_
  · dsimp only; abel
  · dsimp only; abel
  · dsimp only
    simp only [add_dotProduct, neg_dotProduct, dotProduct_neg]
    abel

/-- The projection `(a, b, c) ↦ (a, b)` onto `K^n × K^n`, written multiplicatively. -/
def proj : HeisenbergGroupsOverFiniteFields n K →* Multiplicative ((Fin n → K) × (Fin n → K)) where
  toFun x := Multiplicative.ofAdd (x.a, x.b)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Let `K` be a commutative ring and `n ≥ 1`. Then `H_{2n+1}(K)` is nilpotent, since its commutators
are central. -/
theorem isNilpotentGroup (_hn : 1 ≤ n) : IsNilpotentGroup (HeisenbergGroupsOverFiniteFields n K) :=
  isNilpotentGroup_of_commutator_mem_center fun x y => by
    rw [commutator_eq]; exact central_mem_center n K _

/-- Let `K` be a commutative ring and `n ≥ 1`. Then `H_{2n+1}(K)` is solvable. -/
theorem isSolvableGroup (hn : 1 ≤ n) : IsSolvableGroup (HeisenbergGroupsOverFiniteFields n K) :=
  IsNilpotentGroup.isSolvableGroup (isNilpotentGroup n K hn)

/-- Let `K` be a finite commutative ring with `p^f` elements. Then `H_{2n+1}(K)` has order
`p^{f(2n+1)}`, so it is a `p`-group. -/
theorem isPGroup_of_card [Fintype K] [DecidableEq K] (p f : ℕ) (hK : Fintype.card K = p ^ f) :
    IsPGroup p (HeisenbergGroupsOverFiniteFields n K) := by
  refine IsPGroup.of_card (n := f * (2 * n + 1)) ?_
  rw [Nat.card_congr equivProd, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, hK, Fintype.card_fin]
  ring

variable [Nontrivial K]

/-- Let `n ≥ 1` and let `K` be a nontrivial commutative ring. Then `(e_1, 0, 0)` and `(0, e_1, 0)`
do not commute, since their products in the two orders have central coordinates `1` and `0`. -/
theorem mul_ne (hn : 1 ≤ n) :
    (⟨Pi.single ⟨0, hn⟩ 1, 0, 0⟩ : HeisenbergGroupsOverFiniteFields n K) * ⟨0, Pi.single ⟨0, hn⟩ 1, 0⟩ ≠
      ⟨0, Pi.single ⟨0, hn⟩ 1, 0⟩ * ⟨Pi.single ⟨0, hn⟩ 1, 0, 0⟩ := by
  intro h
  have := congrArg HeisenbergGroupsOverFiniteFields.c h
  simp [mul_def] at this

/-- Let `n ≥ 1` and let `K` be a nontrivial commutative ring. Then `H_{2n+1}(K)` is not abelian. -/
theorem not_isCommutative (hn : 1 ≤ n) : ¬ IsCommutative (HeisenbergGroupsOverFiniteFields n K) :=
  not_isCommutative_of_mul_ne (mul_ne n K hn)

/-- Let `n ≥ 1` and let `K` be a nontrivial commutative ring. Then `H_{2n+1}(K)` is not cyclic. -/
theorem not_isCyclicGroup (hn : 1 ≤ n) : ¬ IsCyclicGroup (HeisenbergGroupsOverFiniteFields n K) :=
  not_isCyclicGroup_of_not_isCommutative (not_isCommutative n K hn)

/-- Let `n ≥ 1` and let `K` be a nontrivial commutative ring. Then `H_{2n+1}(K)` is not simple: the
central element `(0, 0, 1) ≠ 1` generates a proper nontrivial normal subgroup. -/
theorem not_isSimpleGroup (hn : 1 ≤ n) : ¬ IsSimpleGroup (HeisenbergGroupsOverFiniteFields n K) :=
  not_isSimpleGroup_of_mem_center (central_mem_center n K 1)
    (fun h => one_ne_zero (congrArg HeisenbergGroupsOverFiniteFields.c h))
    (not_isCommutative n K hn)

/-- Let `n ≥ 1` and let `K` be a nontrivial commutative ring. Then `H_{2n+1}(K)` is not perfect, since
the projection `(a, b, c) ↦ (a, b)` maps it onto the nontrivial abelian group `K^{2n}`. -/
theorem not_isPerfectGroup (hn : 1 ≤ n) : ¬ IsPerfectGroup (HeisenbergGroupsOverFiniteFields n K) :=
  not_isPerfectGroup_of_hom (proj n K) mul_comm (g := ⟨Pi.single ⟨0, hn⟩ 1, 0, 0⟩) (fun h => by
    have := congrArg (fun x => (Multiplicative.toAdd x).1 ⟨0, hn⟩) h
    simp [proj] at this)

/-- Let `K` be a finite field of characteristic `p` and `n ≥ 1`. Then `H_{2n+1}(K)` has order
`|K|^{2n+1}`, a power of `p`, so it is a `p`-group. -/
theorem isPGroup (_hn : 1 ≤ n) (K : Type*) [Field K] [Fintype K] [DecidableEq K] (p : ℕ) [CharP K p] :
    IsPGroup p (HeisenbergGroupsOverFiniteFields n K) := by
  obtain ⟨f, -, hK⟩ := FiniteField.card K p
  exact isPGroup_of_card n K p f hK

/-- Let `K` be a finite field and `n ≥ 1`. Then `H_{2n+1}(K)` is supersolvable, since it is a finite
`p`-group for the characteristic `p` of `K`. -/
theorem isSupersolvableGroup (_hn : 1 ≤ n) (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    IsSupersolvableGroup (HeisenbergGroupsOverFiniteFields n K) := by
  obtain ⟨p, -, f, hp, hK⟩ := FiniteField.card' K
  have : Fact p.Prime := ⟨hp⟩
  exact isSupersolvableGroup_of_isPGroup (isPGroup_of_card n K p f hK)

end Catalogue.HeisenbergGroupsOverFiniteFields
