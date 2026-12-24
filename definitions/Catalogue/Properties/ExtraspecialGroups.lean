import Catalogue.ExtraspecialGroups
import Catalogue.Properties.Support.GroupFamilies

/-! The properties of the extraspecial groups `p^{1+2n}_±`, for a prime `p` and `n ≥ 1`, that the
record O000711 asserts: the group is neither abelian nor cyclic, is a `p`-group of order `p^{2n+1}`,
is nilpotent, solvable, and supersolvable, and is neither simple nor perfect. In Lean an element is
a triple `(a, b, c)` with `a, b ∈ 𝔽_p^n` and `c ∈ 𝔽_p`, and the sign is the Boolean `minus`. The
triples `(0, 0, c)` are central, and the projection `(a, b, c) ↦ (a, b)` is a homomorphism onto the
abelian group `𝔽_p^{2n}`. -/

namespace Catalogue.ExtraspecialGroups

open Catalogue.Properties Catalogue.Properties.GroupFamilies

variable (p n : ℕ) (minus : Bool)

/-- A prime is not zero. -/
theorem neZero_prime [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩

attribute [local instance] neZero_prime

variable [hp : Fact p.Prime]

/-- The correction `δ_±(a, b, 0, 0)` vanishes. -/
theorem delta_zero_right (a b : Fin n → ZMod p) : delta p n minus a b 0 0 = 0 := by
  unfold delta carry
  split_ifs with h1 h2 h3 h4 <;> simp_all
  have := ZMod.val_lt (a ⟨0, h2⟩)
  omega

/-- The triples `(0, 0, c)` are central. -/
theorem central_mem_center (c : ZMod p) : (⟨0, 0, c⟩ : ExtraspecialGroups p n minus) ∈
    Subgroup.center (ExtraspecialGroups p n minus) := by
  rw [Subgroup.mem_center_iff]
  intro g
  rw [mul_def, mul_def]
  refine ExtraspecialGroups.ext ?_ ?_ ?_
  · dsimp only; abel
  · dsimp only; abel
  · dsimp only
    rw [delta_zero_left, delta_zero_right, dotProduct_zero, zero_dotProduct]
    ring

/-- Let `n ≥ 1`. Then `(e_1, 0, 0)` and `(0, e_1, 0)` do not commute, since their products in the two
orders have central coordinates `1` and `0`. -/
theorem mul_ne (hn : 1 ≤ n) :
    (⟨Pi.single ⟨0, hn⟩ 1, 0, 0⟩ : ExtraspecialGroups p n minus) * ⟨0, Pi.single ⟨0, hn⟩ 1, 0⟩ ≠
      ⟨0, Pi.single ⟨0, hn⟩ 1, 0⟩ * ⟨Pi.single ⟨0, hn⟩ 1, 0, 0⟩ := by
  intro h
  have hc := congrArg ExtraspecialGroups.c h
  have h2 := hp.out.two_le
  have : Fact (1 < p) := ⟨by omega⟩
  rw [mul_def, mul_def] at hc
  dsimp only at hc
  unfold delta carry at hc
  split_ifs at hc <;> simp_all [ZMod.val_one] <;> omega

/-- Let `p` be a prime and `n ≥ 1`. Then `p^{1+2n}_±` is not abelian. -/
theorem not_isCommutative (hn : 1 ≤ n) : ¬ IsCommutative (ExtraspecialGroups p n minus) :=
  not_isCommutative_of_mul_ne (mul_ne p n minus hn)

/-- Let `p` be a prime and `n ≥ 1`. Then `p^{1+2n}_±` is not cyclic. -/
theorem not_isCyclicGroup (hn : 1 ≤ n) : ¬ IsCyclicGroup (ExtraspecialGroups p n minus) :=
  not_isCyclicGroup_of_not_isCommutative (not_isCommutative p n minus hn)

/-- Let `p` be a prime. Then `p^{1+2n}_±` has order `p^{2n+1}`. -/
theorem natCard : Nat.card (ExtraspecialGroups p n minus) = p ^ (2 * n + 1) := by
  rw [Nat.card_congr equivProd, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]
  ring

/-- Let `p` be a prime and `n ≥ 1`. Then `p^{1+2n}_±` is a `p`-group. -/
theorem isPGroup (_hn : 1 ≤ n) : IsPGroup p (ExtraspecialGroups p n minus) :=
  IsPGroup.of_card (natCard p n minus)

/-- Let `p` be a prime and `n ≥ 1`. Then `p^{1+2n}_±` is nilpotent, since it is a finite `p`-group. -/
theorem isNilpotentGroup (hn : 1 ≤ n) : IsNilpotentGroup (ExtraspecialGroups p n minus) :=
  isNilpotentGroup_of_isPGroup (isPGroup p n minus hn)

/-- Let `p` be a prime and `n ≥ 1`. Then `p^{1+2n}_±` is solvable. -/
theorem isSolvableGroup (hn : 1 ≤ n) : IsSolvableGroup (ExtraspecialGroups p n minus) :=
  IsNilpotentGroup.isSolvableGroup (isNilpotentGroup p n minus hn)

/-- Let `p` be a prime and `n ≥ 1`. Then `p^{1+2n}_±` is supersolvable, since it is a finite
`p`-group. -/
theorem isSupersolvableGroup (hn : 1 ≤ n) : IsSupersolvableGroup (ExtraspecialGroups p n minus) :=
  isSupersolvableGroup_of_isPGroup (isPGroup p n minus hn)

/-- Let `p` be a prime and `n ≥ 1`. Then `p^{1+2n}_±` is not simple: the central element
`(0, 0, 1) ≠ 1` generates a proper nontrivial normal subgroup. -/
theorem not_isSimpleGroup (hn : 1 ≤ n) : ¬ IsSimpleGroup (ExtraspecialGroups p n minus) := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  exact not_isSimpleGroup_of_mem_center (central_mem_center p n minus 1)
    (fun h => one_ne_zero (congrArg ExtraspecialGroups.c h)) (not_isCommutative p n minus hn)

/-- The projection `(a, b, c) ↦ (a, b)` onto `𝔽_p^n × 𝔽_p^n`, written multiplicatively. -/
def proj : ExtraspecialGroups p n minus →* Multiplicative ((Fin n → ZMod p) × (Fin n → ZMod p)) where
  toFun x := Multiplicative.ofAdd (x.a, x.b)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Let `p` be a prime and `n ≥ 1`. Then `p^{1+2n}_±` is not perfect, since the projection
`(a, b, c) ↦ (a, b)` maps it onto the nontrivial abelian group `𝔽_p^{2n}`. -/
theorem not_isPerfectGroup (hn : 1 ≤ n) : ¬ IsPerfectGroup (ExtraspecialGroups p n minus) := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  exact not_isPerfectGroup_of_hom (proj p n minus) mul_comm (g := ⟨Pi.single ⟨0, hn⟩ 1, 0, 0⟩)
    (fun h => by
      have := congrArg (fun x => (Multiplicative.toAdd x).1 ⟨0, hn⟩) h
      simp [proj] at this)

end Catalogue.ExtraspecialGroups
