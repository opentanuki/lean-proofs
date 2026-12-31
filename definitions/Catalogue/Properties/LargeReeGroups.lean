import Catalogue.LargeReeGroups
import Catalogue.LargeReeGroupAlgebras
import Catalogue.Properties.ChevalleyGroupsF4
import Catalogue.Properties.Support.ExceptionalAutomorphisms
import Catalogue.Properties.Support.SteinbergTwist
import Catalogue.Properties.Support.UnprovedSimpleGroups

/-! The group properties that the record O000517 asserts of all the groups `{}^2F_4(q)`, `q = 2^{2n+1}`, and the
noncommutativity of their group algebras (record O000561), which hold without knowing which
automorphisms are admissible.

Two words `a` and `b` in the simple root elements `x_{±α_i}(c)` of `F_4` have the same values as
their images under the substitution of the automorphism, checked over `𝔽_2`, so every admissible
automorphism fixes them and they lie in `{}^2F_4(q)` for every `n`. They satisfy `a^2 = b^3 = (ab)^5 = 1`
with `a ≠ 1`; since the exponent sums `(2, 0)`, `(0, 3)`, `(5, 5)` of these relations span `ℤ^2`, the
subgroup `⟨a, b⟩` is perfect and nontrivial. So `{}^2F_4(q)` is not solvable (`not_isSolvableGroup`),
hence not nilpotent, not abelian, not cyclic, and its group algebra over a nonzero commutative ring is
not commutative. -/

namespace Catalogue.Properties.LargeReeGroups

open Catalogue.SimpleGroupsLieType Catalogue.Properties.ChevalleyRootElements
  Catalogue.Properties.ChevalleyCommutators Catalogue.Properties.ExceptionalAutomorphisms
  Catalogue.Properties.SteinbergTwist Catalogue.Properties.UnprovedSimpleGroups
  Catalogue.SimpleGroupsData

/-- The substitution of the indices of the simple root elements and their negatives. -/
def tau (i : ℕ) : ℕ := if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else if i = 3 then 2 else if i = 24 then 25 else if i = 25 then 24 else if i = 26 then 27 else if i = 27 then 26 else i

/-- The word `a`. -/
def wa : List (ℕ × ℤ) := [(0, 1), (1, 1), (24, 1), (25, 1), (0, 1), (1, 1)]

/-- The word `b`. -/
def wb : List (ℕ × ℤ) := [(27, 1), (2, 1), (26, 1), (27, 1), (3, 1), (26, 1), (27, 1), (2, 1), (26, 1), (27, 1), (3, 1), (26, 1), (27, 1), (2, 1), (26, 1), (0, 1), (1, 1), (24, 1), (25, 1), (26, 1), (2, 1), (27, 1), (26, 1), (3, 1), (27, 1), (26, 1), (2, 1), (27, 1), (26, 1), (3, 1), (27, 1), (26, 1), (2, 1), (27, 1)]

theorem idx_a : IndicesOk F4.data [(0, 1, 2), (1, 0, 1), (2, 3, 2), (3, 2, 1)] tau wa = true := by decide +kernel

theorem idx_b : IndicesOk F4.data [(0, 1, 2), (1, 0, 1), (2, 3, 2), (3, 2, 1)] tau wb = true := by decide +kernel

theorem lt_a : ∀ x ∈ wa, x.1 < 2 * F4.data.npos := by decide +kernel

theorem lt_b : ∀ x ∈ wb, x.1 < 2 * F4.data.npos := by decide +kernel

theorem lt_ta : ∀ x ∈ tauWord tau wa, x.1 < 2 * F4.data.npos := by decide +kernel

theorem lt_tb : ∀ x ∈ tauWord tau wb, x.1 < 2 * F4.data.npos := by decide +kernel

/-- The word `a` and its image under the substitution have the same value over `𝔽_2`. -/
theorem fix_a : checkEqT F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (monos wa) (monos (tauWord tau wa)) = true := by
  decide +kernel

/-- The word `b` and its image under the substitution have the same value over `𝔽_2`. -/
theorem fix_b : checkEqT F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (monos wb) (monos (tauWord tau wb)) = true := by
  decide +kernel

/-- The value of `a` is not `1`: its entry `(0, 0)` differs from that of the identity modulo `2`. -/
theorem ne_a : (entryAt (applyAllT F4.data.dim ChevalleyGroupsF4Tables.tabs (monos wa) [(0, [[1]])]) 0 -
    if (0 : ℕ) = 0 then 1 else 0) % (2 : ℤ) ≠ 0 := by decide +kernel

theorem lt_monos_a : ∀ f ∈ monos wa, f.1 < ChevalleyGroupsF4Tables.tabs.length := by decide +kernel

/-- The relation `a^2 = 1` holds over `𝔽_2`. -/
theorem rel_a : checkEqT F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (monos (wa ++ wa)) [] = true := by
  decide +kernel

/-- The relation `b^3 = 1` holds over `𝔽_2`. -/
theorem rel_b : checkEqT F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (monos (wb ++ wb ++ wb)) [] = true := by
  decide +kernel

/-- The relation `(ab)^5 = 1` holds over `𝔽_2`. -/
theorem rel_ab : checkEqT F4.data.dim ChevalleyGroupsF4Tables.tabs 2
    (monos (List.flatten (List.replicate 5 (wa ++ wb)))) [] = true := by
  decide +kernel

section Elements

variable (n : ℕ)

theorem hθ (w : List (ℕ × ℤ)) : ∀ x ∈ w, ∀ e ∈ [(0, 1, 2), (1, 0, 1), (2, 3, 2), (3, 2, 1)],
    (fun t : GaloisField 2 (2 * n + 1) => t ^ 2 ^ n) (x.2 : GaloisField 2 (2 * n + 1)) ^ e.2.2 = (x.2 : GaloisField 2 (2 * n + 1)) := by
  intro x _ e he
  have h1 : ((x.2 : ℤ) : GaloisField 2 (2 * n + 1)) ^ 2 ^ n = x.2 := intCast_pow_eq 2 _ n x.2
  have h2 : ((x.2 : ℤ) : GaloisField 2 (2 * n + 1)) ^ 2 = x.2 := by
    simpa using intCast_pow_eq 2 (GaloisField 2 (2 * n + 1)) 1 x.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [h1, h2]

theorem hm : ((2 : ℕ) : GaloisField 2 (2 * n + 1)) = 0 := CharP.cast_eq_zero _ 2

theorem hinvK : ∀ i < 2 * F4.data.npos, HasInverses F4.data (GaloisField 2 (2 * n + 1)) i :=
  ChevalleyGroupsF4.hasInverses _

theorem heq_a : wordElt F4.data (GaloisField 2 (2 * n + 1)) (hinvK n) wa =
    wordElt F4.data (GaloisField 2 (2 * n + 1)) (hinvK n) (tauWord tau wa) :=
  wordElt_eq ChevalleyGroupsF4.tablesFor _ (hm n) lt_a lt_ta fix_a

theorem heq_b : wordElt F4.data (GaloisField 2 (2 * n + 1)) (hinvK n) wb =
    wordElt F4.data (GaloisField 2 (2 * n + 1)) (hinvK n) (tauWord tau wb) :=
  wordElt_eq ChevalleyGroupsF4.tablesFor _ (hm n) lt_b lt_tb fix_b

/-- The element `a` of `{}^2F_4(q)`. -/
noncomputable def a : LargeReeGroups n := fixedElt (hinvK n) [(0, 1, 2), (1, 0, 1), (2, 3, 2), (3, 2, 1)] (fun t : GaloisField 2 (2 * n + 1) => t ^ 2 ^ n) tau wa idx_a lt_a lt_ta (hθ n wa) (heq_a n)

/-- The element `b` of `{}^2F_4(q)`. -/
noncomputable def b : LargeReeGroups n := fixedElt (hinvK n) [(0, 1, 2), (1, 0, 1), (2, 3, 2), (3, 2, 1)] (fun t : GaloisField 2 (2 * n + 1) => t ^ 2 ^ n) tau wb idx_b lt_b lt_tb (hθ n wb) (heq_b n)

theorem val_a : ((a n : LargeReeGroups n) : GL (Fin F4.data.dim) (GaloisField 2 (2 * n + 1))) =
    (wordElt F4.data (GaloisField 2 (2 * n + 1)) (hinvK n) wa : GL (Fin F4.data.dim) (GaloisField 2 (2 * n + 1))) := rfl

theorem val_b : ((b n : LargeReeGroups n) : GL (Fin F4.data.dim) (GaloisField 2 (2 * n + 1))) =
    (wordElt F4.data (GaloisField 2 (2 * n + 1)) (hinvK n) wb : GL (Fin F4.data.dim) (GaloisField 2 (2 * n + 1))) := rfl

theorem a_ne_one : a n ≠ 1 := by
  intro e
  have h := congrArg (fun x : LargeReeGroups n =>
    ((x : GL (Fin F4.data.dim) (GaloisField 2 (2 * n + 1))) : Matrix (Fin F4.data.dim) (Fin F4.data.dim) (GaloisField 2 (2 * n + 1)))) e
  simp only [val_a] at h
  rw [wordElt_val _ wa lt_a 0 0] at h
  exact rootProdM_ne_one ChevalleyGroupsF4.tablesFor 2 (monos wa) lt_monos_a ⟨0, by decide⟩ ⟨0, by decide⟩ ne_a h

/-- The relations `a^2 = b^3 = (ab)^5 = 1`. -/
def rels : List (GenWord 2) :=
  [GenWord.pow (GenWord.gen 0) 2, GenWord.pow (GenWord.gen 1) 3,
    GenWord.pow (GenWord.mul (GenWord.gen 0) (GenWord.gen 1)) 5]

theorem rels_span : SpansUnitVectors rels ![[-7, -5, 3], [-5, -3, 2]] := by decide

theorem pow_val (w : List (ℕ × ℤ)) (k : ℕ) :
    wordElt F4.data (GaloisField 2 (2 * n + 1)) (hinvK n) (List.flatten (List.replicate k w)) =
      wordElt F4.data (GaloisField 2 (2 * n + 1)) (hinvK n) w ^ k := by
  induction k with
  | zero => simp [wordElt]
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, wordElt_append, ih, pow_succ']

theorem rels_eval : ∀ r ∈ rels, r.eval ![a n, b n] = 1 := by
  have ea := wordElt_eq ChevalleyGroupsF4.tablesFor (hinvK n) (hm n) (by decide +kernel) (by decide +kernel) rel_a
  have eb := wordElt_eq ChevalleyGroupsF4.tablesFor (hinvK n) (hm n) (by decide +kernel) (by decide +kernel) rel_b
  have eab := wordElt_eq ChevalleyGroupsF4.tablesFor (hinvK n) (hm n) (by decide +kernel) (by decide +kernel) rel_ab
  rw [pow_val] at eab
  simp only [wordElt_append, wordElt_nil] at ea eb eab
  have ca := congrArg (fun x : ↥(F4.data.group (GaloisField 2 (2 * n + 1))) => (x : GL (Fin F4.data.dim) (GaloisField 2 (2 * n + 1)))) ea
  have cb := congrArg (fun x : ↥(F4.data.group (GaloisField 2 (2 * n + 1))) => (x : GL (Fin F4.data.dim) (GaloisField 2 (2 * n + 1)))) eb
  have cab := congrArg (fun x : ↥(F4.data.group (GaloisField 2 (2 * n + 1))) => (x : GL (Fin F4.data.dim) (GaloisField 2 (2 * n + 1)))) eab
  simp only [Subgroup.coe_mul, Subgroup.coe_pow, OneMemClass.coe_one] at ca cb cab
  intro r hr
  simp only [rels, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> apply Subtype.ext <;>
    simp only [GenWord.eval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Subgroup.coe_pow, Subgroup.coe_mul, OneMemClass.coe_one, val_a, val_b]
  · rw [pow_two]; exact ca
  · rw [pow_three, ← mul_assoc]; exact cb
  · exact cab

end Elements

/-- Let `q = 2^{2n+1}`. Then `{}^2F_4(q)` is not solvable: it contains the perfect nontrivial
subgroup generated by two elements `a`, `b` with `a^2 = b^3 = (ab)^5 = 1` and `a ≠ 1`. -/
theorem not_isSolvableGroup (n : ℕ) : ¬ IsSolvableGroup (LargeReeGroups n) := by
  intro hs
  have hs' : IsSolvable (LargeReeGroups n) := hs
  let H := Subgroup.closure (Set.range ![a n, b n])
  have hp : Group.IsPerfect ↥H := isPerfect_closure_of_relations _ rels (rels_eval n) _ rels_span
  have hne : (⟨a n, Subgroup.subset_closure ⟨0, rfl⟩⟩ : ↥H) ≠ 1 := fun e => a_ne_one n (congrArg Subtype.val e)
  have : Nontrivial ↥H := ⟨⟨_, _, hne⟩⟩
  exact SimpleGroups.not_isSolvableGroup_of_isPerfectGroup hp inferInstance

/-- Let `q = 2^{2n+1}`. Then `{}^2F_4(q)` is not nilpotent, since it is not solvable. -/
theorem not_isNilpotentGroup (n : ℕ) : ¬ IsNilpotentGroup (LargeReeGroups n) :=
  SimpleGroups.not_isNilpotentGroup_of_not_isSolvableGroup (not_isSolvableGroup n)

/-- Let `q = 2^{2n+1}`. Then `{}^2F_4(q)` is not abelian, since it is not solvable. -/
theorem not_isCommutative (n : ℕ) : ¬ IsCommutative (LargeReeGroups n) := by
  intro hc
  apply not_isSolvableGroup n
  exact @Group.isSolvable_of_comm _ _ hc.is_comm.comm

/-- Let `q = 2^{2n+1}`. Then `{}^2F_4(q)` is not cyclic, since it is not abelian. -/
theorem not_isCyclicGroup (n : ℕ) : ¬ IsCyclicGroup (LargeReeGroups n) :=
  SimpleGroups.not_isCyclicGroup_of_not_isCommutative (not_isCommutative n)

/-- Let `q = 2^{2n+1}` and let `R` be a nonzero commutative ring. Then the group algebra
`R[{}^2F_4(q)]` is not commutative. -/
theorem groupAlgebra_not_isCommutative (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (LargeReeGroupAlgebras n R) :=
  groupAlgebra_not_isCommutative_of (not_isCommutative n) R

end Catalogue.Properties.LargeReeGroups
