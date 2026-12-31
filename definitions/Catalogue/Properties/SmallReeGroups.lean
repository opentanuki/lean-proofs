import Catalogue.SmallReeGroups
import Catalogue.SmallReeGroupAlgebras
import Catalogue.Properties.ChevalleyGroupsG2
import Catalogue.Properties.Support.ExceptionalAutomorphisms
import Catalogue.Properties.Support.SteinbergTwist
import Catalogue.Properties.Support.UnprovedSimpleGroups

/-! The group properties that the record O000516 asserts of all the groups `{}^2G_2(q)`, `q = 3^{2n+1}`, and the
noncommutativity of their group algebras (record O000560), which hold without knowing which
automorphisms are admissible.

Two words `a` and `b` in the simple root elements `x_{±α_i}(c)` of `G_2` have the same values as
their images under the substitution of the automorphism, checked over `𝔽_3`, so every admissible
automorphism fixes them and they lie in `{}^2G_2(q)` for every `n`. They satisfy `a^2 = b^3 = (ab)^7 = 1`
with `a ≠ 1`; since the exponent sums `(2, 0)`, `(0, 3)`, `(7, 7)` of these relations span `ℤ^2`, the
subgroup `⟨a, b⟩` is perfect and nontrivial. So `{}^2G_2(q)` is not solvable (`not_isSolvableGroup`),
hence not nilpotent, not abelian, not cyclic, and its group algebra over a nonzero commutative ring is
not commutative. -/

namespace Catalogue.Properties.SmallReeGroups

open Catalogue.SimpleGroupsLieType Catalogue.Properties.ChevalleyRootElements
  Catalogue.Properties.ChevalleyCommutators Catalogue.Properties.ExceptionalAutomorphisms
  Catalogue.Properties.SteinbergTwist Catalogue.Properties.UnprovedSimpleGroups
  Catalogue.SimpleGroupsData

/-- The substitution of the indices of the simple root elements and their negatives. -/
def tau (i : ℕ) : ℕ := if i = 0 then 1 else if i = 1 then 0 else if i = 6 then 7 else if i = 7 then 6 else i

/-- The word `a`. -/
def wa : List (ℕ × ℤ) := [(7, 1), (1, 1), (0, 2), (6, 2), (7, 1), (1, 1), (0, 2), (6, 2), (7, 1), (1, 1), (0, 2), (6, 2)]

/-- The word `b`. -/
def wb : List (ℕ × ℤ) := [(0, 1), (1, 1), (0, 2), (1, 2), (0, 1), (1, 1), (0, 1), (1, 1), (0, 2), (1, 2), (0, 1), (1, 1), (0, 1), (1, 1), (0, 2), (1, 2), (0, 1), (1, 1)]

theorem idx_a : IndicesOk G2.data [(0, 1, 3), (1, 0, 1)] tau wa = true := by decide +kernel

theorem idx_b : IndicesOk G2.data [(0, 1, 3), (1, 0, 1)] tau wb = true := by decide +kernel

theorem lt_a : ∀ x ∈ wa, x.1 < 2 * G2.data.npos := by decide +kernel

theorem lt_b : ∀ x ∈ wb, x.1 < 2 * G2.data.npos := by decide +kernel

theorem lt_ta : ∀ x ∈ tauWord tau wa, x.1 < 2 * G2.data.npos := by decide +kernel

theorem lt_tb : ∀ x ∈ tauWord tau wb, x.1 < 2 * G2.data.npos := by decide +kernel

/-- The word `a` and its image under the substitution have the same value over `𝔽_3`. -/
theorem fix_a : checkEqT G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos wa) (monos (tauWord tau wa)) = true := by
  decide +kernel

theorem fix_b_col_0 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos wb) (monos (tauWord tau wb)) 0 = true := by
  decide +kernel

theorem fix_b_col_1 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos wb) (monos (tauWord tau wb)) 1 = true := by
  decide +kernel

theorem fix_b_col_2 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos wb) (monos (tauWord tau wb)) 2 = true := by
  decide +kernel

theorem fix_b_col_3 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos wb) (monos (tauWord tau wb)) 3 = true := by
  decide +kernel

theorem fix_b_col_4 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos wb) (monos (tauWord tau wb)) 4 = true := by
  decide +kernel

theorem fix_b_col_5 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos wb) (monos (tauWord tau wb)) 5 = true := by
  decide +kernel

theorem fix_b_col_6 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos wb) (monos (tauWord tau wb)) 6 = true := by
  decide +kernel

theorem fix_b_col_7 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos wb) (monos (tauWord tau wb)) 7 = true := by
  decide +kernel

theorem fix_b_col_8 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos wb) (monos (tauWord tau wb)) 8 = true := by
  decide +kernel

theorem fix_b_col_9 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos wb) (monos (tauWord tau wb)) 9 = true := by
  decide +kernel

theorem fix_b_col_10 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos wb) (monos (tauWord tau wb)) 10 = true := by
  decide +kernel

theorem fix_b_col_11 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos wb) (monos (tauWord tau wb)) 11 = true := by
  decide +kernel

theorem fix_b_col_12 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos wb) (monos (tauWord tau wb)) 12 = true := by
  decide +kernel

theorem fix_b_col_13 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos wb) (monos (tauWord tau wb)) 13 = true := by
  decide +kernel

/-- The word `b` and its image under the substitution have the same value over `𝔽_3`. -/
theorem fix_b : checkEqT G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos wb) (monos (tauWord tau wb)) = true :=
  checkEqT_of_cols (by decide +kernel) fun j hj => by
    have hj' : j < 14 := hj
    match j, hj' with
    | 0, _ => exact fix_b_col_0
    | 1, _ => exact fix_b_col_1
    | 2, _ => exact fix_b_col_2
    | 3, _ => exact fix_b_col_3
    | 4, _ => exact fix_b_col_4
    | 5, _ => exact fix_b_col_5
    | 6, _ => exact fix_b_col_6
    | 7, _ => exact fix_b_col_7
    | 8, _ => exact fix_b_col_8
    | 9, _ => exact fix_b_col_9
    | 10, _ => exact fix_b_col_10
    | 11, _ => exact fix_b_col_11
    | 12, _ => exact fix_b_col_12
    | 13, _ => exact fix_b_col_13
    | j + 14, h => exact absurd h (by omega)

/-- The value of `a` is not `1`: its entry `(0, 0)` differs from that of the identity modulo `3`. -/
theorem ne_a : (entryAt (applyAllT G2.data.dim ChevalleyGroupsG2Checks.tabs (monos wa) [(0, [[1]])]) 0 -
    if (0 : ℕ) = 0 then 1 else 0) % (3 : ℤ) ≠ 0 := by decide +kernel

theorem lt_monos_a : ∀ f ∈ monos wa, f.1 < ChevalleyGroupsG2Checks.tabs.length := by decide +kernel

/-- The relation `a^2 = 1` holds over `𝔽_3`. -/
theorem rel_a : checkEqT G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (wa ++ wa)) ([]) = true := by
  decide +kernel

theorem rel_b_col_0 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (wb ++ wb ++ wb)) ([]) 0 = true := by
  decide +kernel

theorem rel_b_col_1 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (wb ++ wb ++ wb)) ([]) 1 = true := by
  decide +kernel

theorem rel_b_col_2 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (wb ++ wb ++ wb)) ([]) 2 = true := by
  decide +kernel

theorem rel_b_col_3 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (wb ++ wb ++ wb)) ([]) 3 = true := by
  decide +kernel

theorem rel_b_col_4 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (wb ++ wb ++ wb)) ([]) 4 = true := by
  decide +kernel

theorem rel_b_col_5 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (wb ++ wb ++ wb)) ([]) 5 = true := by
  decide +kernel

theorem rel_b_col_6 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (wb ++ wb ++ wb)) ([]) 6 = true := by
  decide +kernel

theorem rel_b_col_7 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (wb ++ wb ++ wb)) ([]) 7 = true := by
  decide +kernel

theorem rel_b_col_8 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (wb ++ wb ++ wb)) ([]) 8 = true := by
  decide +kernel

theorem rel_b_col_9 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (wb ++ wb ++ wb)) ([]) 9 = true := by
  decide +kernel

theorem rel_b_col_10 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (wb ++ wb ++ wb)) ([]) 10 = true := by
  decide +kernel

theorem rel_b_col_11 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (wb ++ wb ++ wb)) ([]) 11 = true := by
  decide +kernel

theorem rel_b_col_12 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (wb ++ wb ++ wb)) ([]) 12 = true := by
  decide +kernel

theorem rel_b_col_13 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (wb ++ wb ++ wb)) ([]) 13 = true := by
  decide +kernel

/-- The relation `b^3 = 1` holds over `𝔽_3`. -/
theorem rel_b : checkEqT G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (wb ++ wb ++ wb)) ([]) = true :=
  checkEqT_of_cols (by decide +kernel) fun j hj => by
    have hj' : j < 14 := hj
    match j, hj' with
    | 0, _ => exact rel_b_col_0
    | 1, _ => exact rel_b_col_1
    | 2, _ => exact rel_b_col_2
    | 3, _ => exact rel_b_col_3
    | 4, _ => exact rel_b_col_4
    | 5, _ => exact rel_b_col_5
    | 6, _ => exact rel_b_col_6
    | 7, _ => exact rel_b_col_7
    | 8, _ => exact rel_b_col_8
    | 9, _ => exact rel_b_col_9
    | 10, _ => exact rel_b_col_10
    | 11, _ => exact rel_b_col_11
    | 12, _ => exact rel_b_col_12
    | 13, _ => exact rel_b_col_13
    | j + 14, h => exact absurd h (by omega)

theorem rel_ab_col_0 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (List.flatten (List.replicate 7 (wa ++ wb)))) ([]) 0 = true := by
  decide +kernel

theorem rel_ab_col_1 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (List.flatten (List.replicate 7 (wa ++ wb)))) ([]) 1 = true := by
  decide +kernel

theorem rel_ab_col_2 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (List.flatten (List.replicate 7 (wa ++ wb)))) ([]) 2 = true := by
  decide +kernel

theorem rel_ab_col_3 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (List.flatten (List.replicate 7 (wa ++ wb)))) ([]) 3 = true := by
  decide +kernel

theorem rel_ab_col_4 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (List.flatten (List.replicate 7 (wa ++ wb)))) ([]) 4 = true := by
  decide +kernel

theorem rel_ab_col_5 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (List.flatten (List.replicate 7 (wa ++ wb)))) ([]) 5 = true := by
  decide +kernel

theorem rel_ab_col_6 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (List.flatten (List.replicate 7 (wa ++ wb)))) ([]) 6 = true := by
  decide +kernel

theorem rel_ab_col_7 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (List.flatten (List.replicate 7 (wa ++ wb)))) ([]) 7 = true := by
  decide +kernel

theorem rel_ab_col_8 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (List.flatten (List.replicate 7 (wa ++ wb)))) ([]) 8 = true := by
  decide +kernel

theorem rel_ab_col_9 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (List.flatten (List.replicate 7 (wa ++ wb)))) ([]) 9 = true := by
  decide +kernel

theorem rel_ab_col_10 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (List.flatten (List.replicate 7 (wa ++ wb)))) ([]) 10 = true := by
  decide +kernel

theorem rel_ab_col_11 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (List.flatten (List.replicate 7 (wa ++ wb)))) ([]) 11 = true := by
  decide +kernel

theorem rel_ab_col_12 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (List.flatten (List.replicate 7 (wa ++ wb)))) ([]) 12 = true := by
  decide +kernel

theorem rel_ab_col_13 : colCheck G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (List.flatten (List.replicate 7 (wa ++ wb)))) ([]) 13 = true := by
  decide +kernel

/-- The relation `(ab)^7 = 1` holds over `𝔽_3`. -/
theorem rel_ab : checkEqT G2.data.dim ChevalleyGroupsG2Checks.tabs 3 (monos (List.flatten (List.replicate 7 (wa ++ wb)))) ([]) = true :=
  checkEqT_of_cols (by decide +kernel) fun j hj => by
    have hj' : j < 14 := hj
    match j, hj' with
    | 0, _ => exact rel_ab_col_0
    | 1, _ => exact rel_ab_col_1
    | 2, _ => exact rel_ab_col_2
    | 3, _ => exact rel_ab_col_3
    | 4, _ => exact rel_ab_col_4
    | 5, _ => exact rel_ab_col_5
    | 6, _ => exact rel_ab_col_6
    | 7, _ => exact rel_ab_col_7
    | 8, _ => exact rel_ab_col_8
    | 9, _ => exact rel_ab_col_9
    | 10, _ => exact rel_ab_col_10
    | 11, _ => exact rel_ab_col_11
    | 12, _ => exact rel_ab_col_12
    | 13, _ => exact rel_ab_col_13
    | j + 14, h => exact absurd h (by omega)

section Elements

variable (n : ℕ)

theorem hθ (w : List (ℕ × ℤ)) : ∀ x ∈ w, ∀ e ∈ [(0, 1, 3), (1, 0, 1)],
    (fun t : GaloisField 3 (2 * n + 1) => t ^ 3 ^ n) (x.2 : GaloisField 3 (2 * n + 1)) ^ e.2.2 = (x.2 : GaloisField 3 (2 * n + 1)) := by
  intro x _ e he
  have h1 : ((x.2 : ℤ) : GaloisField 3 (2 * n + 1)) ^ 3 ^ n = x.2 := intCast_pow_eq 3 _ n x.2
  have h2 : ((x.2 : ℤ) : GaloisField 3 (2 * n + 1)) ^ 3 = x.2 := by
    simpa using intCast_pow_eq 3 (GaloisField 3 (2 * n + 1)) 1 x.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> simp [h1, h2]

theorem hm : ((3 : ℕ) : GaloisField 3 (2 * n + 1)) = 0 := CharP.cast_eq_zero _ 3

theorem hinvK : ∀ i < 2 * G2.data.npos, HasInverses G2.data (GaloisField 3 (2 * n + 1)) i :=
  ChevalleyGroupsG2.hasInverses _

theorem heq_a : wordElt G2.data (GaloisField 3 (2 * n + 1)) (hinvK n) wa =
    wordElt G2.data (GaloisField 3 (2 * n + 1)) (hinvK n) (tauWord tau wa) :=
  wordElt_eq ChevalleyGroupsG2.tablesFor _ (hm n) lt_a lt_ta fix_a

theorem heq_b : wordElt G2.data (GaloisField 3 (2 * n + 1)) (hinvK n) wb =
    wordElt G2.data (GaloisField 3 (2 * n + 1)) (hinvK n) (tauWord tau wb) :=
  wordElt_eq ChevalleyGroupsG2.tablesFor _ (hm n) lt_b lt_tb fix_b

/-- The element `a` of `{}^2G_2(q)`. -/
noncomputable def a : SmallReeGroups n := fixedElt (hinvK n) [(0, 1, 3), (1, 0, 1)] (fun t : GaloisField 3 (2 * n + 1) => t ^ 3 ^ n) tau wa idx_a lt_a lt_ta (hθ n wa) (heq_a n)

/-- The element `b` of `{}^2G_2(q)`. -/
noncomputable def b : SmallReeGroups n := fixedElt (hinvK n) [(0, 1, 3), (1, 0, 1)] (fun t : GaloisField 3 (2 * n + 1) => t ^ 3 ^ n) tau wb idx_b lt_b lt_tb (hθ n wb) (heq_b n)

theorem val_a : ((a n : SmallReeGroups n) : GL (Fin G2.data.dim) (GaloisField 3 (2 * n + 1))) =
    (wordElt G2.data (GaloisField 3 (2 * n + 1)) (hinvK n) wa : GL (Fin G2.data.dim) (GaloisField 3 (2 * n + 1))) := rfl

theorem val_b : ((b n : SmallReeGroups n) : GL (Fin G2.data.dim) (GaloisField 3 (2 * n + 1))) =
    (wordElt G2.data (GaloisField 3 (2 * n + 1)) (hinvK n) wb : GL (Fin G2.data.dim) (GaloisField 3 (2 * n + 1))) := rfl

theorem a_ne_one : a n ≠ 1 := by
  intro e
  have h := congrArg (fun x : SmallReeGroups n =>
    ((x : GL (Fin G2.data.dim) (GaloisField 3 (2 * n + 1))) : Matrix (Fin G2.data.dim) (Fin G2.data.dim) (GaloisField 3 (2 * n + 1)))) e
  simp only [val_a] at h
  rw [wordElt_val _ wa lt_a 0 0] at h
  exact rootProdM_ne_one ChevalleyGroupsG2.tablesFor 3 (monos wa) lt_monos_a ⟨0, by decide⟩ ⟨0, by decide⟩ ne_a h

/-- The relations `a^2 = b^3 = (ab)^7 = 1`. -/
def rels : List (GenWord 2) :=
  [GenWord.pow (GenWord.gen 0) 2, GenWord.pow (GenWord.gen 1) 3,
    GenWord.pow (GenWord.mul (GenWord.gen 0) (GenWord.gen 1)) 7]

theorem rels_span : SpansUnitVectors rels ![[-10, -7, 3], [-14, -9, 4]] := by decide

theorem pow_val (w : List (ℕ × ℤ)) (k : ℕ) :
    wordElt G2.data (GaloisField 3 (2 * n + 1)) (hinvK n) (List.flatten (List.replicate k w)) =
      wordElt G2.data (GaloisField 3 (2 * n + 1)) (hinvK n) w ^ k := by
  induction k with
  | zero => simp [wordElt]
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, wordElt_append, ih, pow_succ']

theorem rels_eval : ∀ r ∈ rels, r.eval ![a n, b n] = 1 := by
  have ea := wordElt_eq ChevalleyGroupsG2.tablesFor (hinvK n) (hm n) (w := wa ++ wa) (w' := []) (by decide +kernel) (by decide +kernel) rel_a
  have eb := wordElt_eq ChevalleyGroupsG2.tablesFor (hinvK n) (hm n) (w := wb ++ wb ++ wb) (w' := []) (by decide +kernel) (by decide +kernel) rel_b
  have eab := wordElt_eq ChevalleyGroupsG2.tablesFor (hinvK n) (hm n) (w := List.flatten (List.replicate 7 (wa ++ wb))) (w' := []) (by decide +kernel) (by decide +kernel) rel_ab
  rw [pow_val] at eab
  simp only [wordElt_append, wordElt_nil] at ea eb eab
  have ca := congrArg (fun x : ↥(G2.data.group (GaloisField 3 (2 * n + 1))) => (x : GL (Fin G2.data.dim) (GaloisField 3 (2 * n + 1)))) ea
  have cb := congrArg (fun x : ↥(G2.data.group (GaloisField 3 (2 * n + 1))) => (x : GL (Fin G2.data.dim) (GaloisField 3 (2 * n + 1)))) eb
  have cab := congrArg (fun x : ↥(G2.data.group (GaloisField 3 (2 * n + 1))) => (x : GL (Fin G2.data.dim) (GaloisField 3 (2 * n + 1)))) eab
  simp only [Subgroup.coe_mul, Subgroup.coe_pow, OneMemClass.coe_one] at ca cb cab
  intro r hr
  simp only [rels, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> apply Subtype.ext <;>
    simp only [GenWord.eval, Matrix.cons_val_zero, Matrix.cons_val_one,
      Subgroup.coe_pow, Subgroup.coe_mul, OneMemClass.coe_one, val_a, val_b]
  · rw [pow_two]; exact ca
  · rw [pow_three, ← mul_assoc]; exact cb
  · exact cab

end Elements

/-- Let `q = 3^{2n+1}`. Then `{}^2G_2(q)` is not solvable: it contains the perfect nontrivial
subgroup generated by two elements `a`, `b` with `a^2 = b^3 = (ab)^7 = 1` and `a ≠ 1`. -/
theorem not_isSolvableGroup (n : ℕ) : ¬ IsSolvableGroup (SmallReeGroups n) := by
  intro hs
  have hs' : Group.IsSolvable (SmallReeGroups n) := hs
  let H := Subgroup.closure (Set.range ![a n, b n])
  have hp : Group.IsPerfect ↥H := isPerfect_closure_of_relations _ rels (rels_eval n) _ rels_span
  have hne : (⟨a n, Subgroup.subset_closure ⟨0, rfl⟩⟩ : ↥H) ≠ 1 := fun e => a_ne_one n (congrArg Subtype.val e)
  have : Nontrivial ↥H := ⟨⟨_, _, hne⟩⟩
  exact SimpleGroups.not_isSolvableGroup_of_isPerfectGroup hp (show Group.IsSolvable ↥H from inferInstance)

/-- Let `q = 3^{2n+1}`. Then `{}^2G_2(q)` is not nilpotent, since it is not solvable. -/
theorem not_isNilpotentGroup (n : ℕ) : ¬ IsNilpotentGroup (SmallReeGroups n) :=
  SimpleGroups.not_isNilpotentGroup_of_not_isSolvableGroup (not_isSolvableGroup n)

/-- Let `q = 3^{2n+1}`. Then `{}^2G_2(q)` is not abelian, since it is not solvable. -/
theorem not_isCommutative (n : ℕ) : ¬ IsCommutative (SmallReeGroups n) := by
  intro hc
  apply not_isSolvableGroup n
  exact @Group.isSolvable_of_comm _ _ hc.is_comm.comm

/-- Let `q = 3^{2n+1}`. Then `{}^2G_2(q)` is not cyclic, since it is not abelian. -/
theorem not_isCyclicGroup (n : ℕ) : ¬ IsCyclicGroup (SmallReeGroups n) :=
  SimpleGroups.not_isCyclicGroup_of_not_isCommutative (not_isCommutative n)

/-- Let `q = 3^{2n+1}` and let `R` be a nonzero commutative ring. Then the group algebra
`R[{}^2G_2(q)]` is not commutative. -/
theorem groupAlgebra_not_isCommutative (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (SmallReeGroupAlgebras n R) :=
  groupAlgebra_not_isCommutative_of (not_isCommutative n) R

end Catalogue.Properties.SmallReeGroups
