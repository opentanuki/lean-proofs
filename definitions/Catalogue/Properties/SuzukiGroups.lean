import Catalogue.SuzukiGroups
import Catalogue.SuzukiGroupAlgebras
import Catalogue.Properties.ChevalleyGroupsB2Tables
import Catalogue.Properties.Support.ExceptionalAutomorphisms
import Catalogue.Properties.Support.SteinbergTwist
import Catalogue.Properties.Support.UnprovedSimpleGroups

/-! The group properties that the record O000515 asserts of all Suzuki groups `{}^2B_2(q)`, `q = 2^{2n+1}`,
and the noncommutativity of their group algebras (record O000559), which hold without knowing which
automorphisms are admissible.

Two words `a` and `b` in the simple root elements `x_{±α_i}(1)` of `B_2` have the same values as
their images under the substitution `x_{±α_1} ↔ x_{±α_2}`, checked over `𝔽_2`, so every admissible
automorphism fixes them and they lie in `{}^2B_2(q)` for every `n`; they generate the Frobenius group of
order `20` over `𝔽_2`. They satisfy `b a = a^2 b` with `a ≠ 1`, so `[a, b] = a⁻¹` and `[a⁻¹, b] = a`: the
group is not nilpotent (`not_isNilpotentGroup`), not abelian (`not_isCommutative`), not cyclic, and its
group algebra over a nonzero commutative ring is not commutative
(`groupAlgebra_not_isCommutative`). -/

namespace Catalogue.Properties.SuzukiGroups

open Catalogue.SimpleGroupsLieType Catalogue.Properties.ChevalleyRootElements
  Catalogue.Properties.ChevalleyCommutators Catalogue.Properties.ExceptionalAutomorphisms
  Catalogue.Properties.SteinbergTwist Catalogue.Properties.UnprovedSimpleGroups
  Catalogue.SimpleGroupsData

/-- The substitution of the indices of the simple root elements and their negatives. -/
def tau (i : ℕ) : ℕ := if i = 0 then 1 else if i = 1 then 0 else if i = 4 then 5 else if i = 5 then 4 else i

/-- The word `a`. -/
def wa : List (ℕ × ℤ) := [(0, 1), (1, 1), (5, 1), (4, 1), (5, 1), (4, 1), (0, 1), (1, 1), (0, 1), (1, 1), (5, 1), (4, 1), (5, 1), (4, 1), (0, 1), (1, 1), (0, 1), (1, 1), (5, 1), (4, 1)]

/-- The word `b`. -/
def wb : List (ℕ × ℤ) := [(0, 1), (4, 1), (5, 1), (4, 1), (5, 1), (1, 1), (0, 1), (4, 1), (5, 1), (4, 1), (5, 1), (1, 1), (0, 1), (4, 1), (5, 1)]

theorem idx_a : IndicesOk B2.data [(0, 1, 1), (1, 0, 2)] tau wa = true := by decide +kernel

theorem idx_b : IndicesOk B2.data [(0, 1, 1), (1, 0, 2)] tau wb = true := by decide +kernel

theorem lt_a : ∀ x ∈ wa, x.1 < 2 * B2.data.npos := by decide +kernel

theorem lt_b : ∀ x ∈ wb, x.1 < 2 * B2.data.npos := by decide +kernel

theorem lt_ta : ∀ x ∈ tauWord tau wa, x.1 < 2 * B2.data.npos := by decide +kernel

theorem lt_tb : ∀ x ∈ tauWord tau wb, x.1 < 2 * B2.data.npos := by decide +kernel

/-- The word `a` and its image under the substitution have the same value over `𝔽_2`. -/
theorem fix_a : checkEqT B2.data.dim ChevalleyGroupsB2Tables.tabs 2 (monos wa) (monos (tauWord tau wa)) = true := by
  decide +kernel

/-- The word `b` and its image under the substitution have the same value over `𝔽_2`. -/
theorem fix_b : checkEqT B2.data.dim ChevalleyGroupsB2Tables.tabs 2 (monos wb) (monos (tauWord tau wb)) = true := by
  decide +kernel

/-- The value of `a` is not `1`: its entry `(0, 0)` differs from that of the identity modulo `2`. -/
theorem ne_a : (entryAt (applyAllT B2.data.dim ChevalleyGroupsB2Tables.tabs (monos wa) [(0, [[1]])]) 0 -
    if (0 : ℕ) = 0 then 1 else 0) % (2 : ℤ) ≠ 0 := by decide +kernel

theorem lt_monos_a : ∀ f ∈ monos wa, f.1 < ChevalleyGroupsB2Tables.tabs.length := by decide +kernel

/-- The relation `b a = a^2 b` holds over `𝔽_2`. -/
theorem rel : checkEqT B2.data.dim ChevalleyGroupsB2Tables.tabs 2 (monos (wb ++ wa)) (monos (wa ++ wa ++ wb)) = true := by
  decide +kernel

section Elements

variable (n : ℕ)

theorem hθ (w : List (ℕ × ℤ)) : ∀ x ∈ w, ∀ e ∈ [(0, 1, 1), (1, 0, 2)],
    (fun t : GaloisField 2 (2 * n + 1) => t ^ 2 ^ n) (x.2 : GaloisField 2 (2 * n + 1)) ^ e.2.2 = (x.2 : GaloisField 2 (2 * n + 1)) := by
  intro x _ e he
  have h1 : ((x.2 : ℤ) : GaloisField 2 (2 * n + 1)) ^ 2 ^ n = x.2 := intCast_pow_eq 2 _ n x.2
  have h2 : ((x.2 : ℤ) : GaloisField 2 (2 * n + 1)) ^ 2 = x.2 := by
    simpa using intCast_pow_eq 2 (GaloisField 2 (2 * n + 1)) 1 x.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> simp [h1, h2]

theorem hm : ((2 : ℕ) : GaloisField 2 (2 * n + 1)) = 0 := CharP.cast_eq_zero _ 2

theorem hinvK : ∀ i < 2 * B2.data.npos, HasInverses B2.data (GaloisField 2 (2 * n + 1)) i :=
  ChevalleyGroupsB2Tables.hasInverses _

theorem heq_a : wordElt B2.data (GaloisField 2 (2 * n + 1)) (hinvK n) wa =
    wordElt B2.data (GaloisField 2 (2 * n + 1)) (hinvK n) (tauWord tau wa) :=
  wordElt_eq ChevalleyGroupsB2Tables.tablesFor _ (hm n) lt_a lt_ta fix_a

theorem heq_b : wordElt B2.data (GaloisField 2 (2 * n + 1)) (hinvK n) wb =
    wordElt B2.data (GaloisField 2 (2 * n + 1)) (hinvK n) (tauWord tau wb) :=
  wordElt_eq ChevalleyGroupsB2Tables.tablesFor _ (hm n) lt_b lt_tb fix_b

/-- The element `a` of `{}^2B_2(q)`. -/
noncomputable def a : SuzukiGroups n := fixedElt (hinvK n) [(0, 1, 1), (1, 0, 2)] (fun t : GaloisField 2 (2 * n + 1) => t ^ 2 ^ n) tau wa idx_a lt_a lt_ta (hθ n wa) (heq_a n)

/-- The element `b` of `{}^2B_2(q)`. -/
noncomputable def b : SuzukiGroups n := fixedElt (hinvK n) [(0, 1, 1), (1, 0, 2)] (fun t : GaloisField 2 (2 * n + 1) => t ^ 2 ^ n) tau wb idx_b lt_b lt_tb (hθ n wb) (heq_b n)

theorem val_a : ((a n : SuzukiGroups n) : GL (Fin B2.data.dim) (GaloisField 2 (2 * n + 1))) =
    (wordElt B2.data (GaloisField 2 (2 * n + 1)) (hinvK n) wa : GL (Fin B2.data.dim) (GaloisField 2 (2 * n + 1))) := rfl

theorem val_b : ((b n : SuzukiGroups n) : GL (Fin B2.data.dim) (GaloisField 2 (2 * n + 1))) =
    (wordElt B2.data (GaloisField 2 (2 * n + 1)) (hinvK n) wb : GL (Fin B2.data.dim) (GaloisField 2 (2 * n + 1))) := rfl

theorem a_ne_one : a n ≠ 1 := by
  intro e
  have h := congrArg (fun x : SuzukiGroups n =>
    ((x : GL (Fin B2.data.dim) (GaloisField 2 (2 * n + 1))) : Matrix (Fin B2.data.dim) (Fin B2.data.dim) (GaloisField 2 (2 * n + 1)))) e
  simp only [val_a] at h
  rw [wordElt_val _ wa lt_a 0 0] at h
  exact rootProdM_ne_one ChevalleyGroupsB2Tables.tablesFor 2 (monos wa) lt_monos_a ⟨0, by decide⟩ ⟨0, by decide⟩ ne_a h

/-- The elements `a` and `b` satisfy `b a = a^2 b`. -/
theorem conj : b n * a n = a n * a n * b n := by
  have e := wordElt_eq ChevalleyGroupsB2Tables.tablesFor (hinvK n) (hm n) (by decide +kernel) (by decide +kernel) rel
  simp only [wordElt_append] at e
  apply Subtype.ext
  have e' := congrArg (fun x : ↥(B2.data.group (GaloisField 2 (2 * n + 1))) => (x : GL (Fin B2.data.dim) (GaloisField 2 (2 * n + 1)))) e
  simp only [Subgroup.coe_mul] at e' ⊢
  rw [val_a, val_b]
  exact e'

end Elements

/-- Let `q = 2^{2n+1}`. Then the Suzuki group `{}^2B_2(q)` is not nilpotent. -/
theorem not_isNilpotentGroup (n : ℕ) : ¬ IsNilpotentGroup (SuzukiGroups n) :=
  not_isNilpotent_of_conj_sq (a_ne_one n) (conj n)

/-- Let `q = 2^{2n+1}`. Then the Suzuki group `{}^2B_2(q)` is not abelian. -/
theorem not_isCommutative (n : ℕ) : ¬ IsCommutative (SuzukiGroups n) := by
  intro hc
  have h := conj n
  rw [hc.is_comm.comm (b n) (a n)] at h
  have h2 : a n = a n * a n := mul_right_cancel h
  have h3 : a n * a n = a n * 1 := by rw [mul_one]; exact h2.symm
  exact a_ne_one n (mul_left_cancel h3)

/-- Let `q = 2^{2n+1}`. Then `{}^2B_2(q)` is not cyclic, since it is not abelian. -/
theorem not_isCyclicGroup (n : ℕ) : ¬ IsCyclicGroup (SuzukiGroups n) :=
  SimpleGroups.not_isCyclicGroup_of_not_isCommutative (not_isCommutative n)

/-- Let `q = 2^{2n+1}` and let `R` be a nonzero commutative ring. Then the group algebra
`R[{}^2B_2(q)]` is not commutative. -/
theorem groupAlgebra_not_isCommutative (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (SuzukiGroupAlgebras n R) :=
  groupAlgebra_not_isCommutative_of (not_isCommutative n) R

end Catalogue.Properties.SuzukiGroups
