import Catalogue.ZigzagAlgebras
import Catalogue.Properties.Support.LocalQuiverHopf

/-! The properties of the zigzag algebras `A(Γ)` that the record O000269 asserts, and their
commutativity. The theorems hold for the algebra of every simple graph `Γ` with the products of
`Catalogue.ZigzagAlgebras`, which for a connected graph with at least three vertices, the record's
condition, is the zigzag algebra of Huerfano and Khovanov.

* `A(Γ)` is associative (`isAssociative`) and unital, with the sum of the trivial paths as
  identity (`isUnital`), over every field `F`.
* `A(Γ)` is Frobenius over every field `F` (`isFrobenius`): the linear form that sends each
  returning path `X_a` to `1` and every other basis element to `0` pairs `e_a` with `X_a`, the
  arrow `(a|b)` with `(b|a)`, and `X_a` with `e_a`, and with no other basis element.
* When `Γ` has an edge, `A(Γ)` is not commutative (`not_isCommutative`): an arrow `(a|b)` satisfies
  `e_a (a|b) = (a|b)` and `(a|b) e_a = 0`. -/

namespace Catalogue

open OpenTanuki Finset Properties Properties.LocalQuiverHopf HopfQuiverLocal

namespace ZigzagAlgebras

variable {v : ℕ} (Γ : SimpleGraph (Fin v)) [DecidableRel Γ.Adj]

/-- `A(Γ)` is associative over every field `F`. -/
theorem isAssociative (F : Type*) [Field F] : IsAssociative (ZigzagAlgebras Γ F) :=
  isAssociative_ring

/-- `A(Γ)` is unital, with the sum of the trivial paths as identity, over every field `F`. -/
theorem isUnital (F : Type*) [Field F] : Properties.IsUnital (ZigzagAlgebras Γ F) :=
  isUnital_ring

/-- Every arrow `(a|b)` has a reverse arrow `(b|a)`. -/
theorem exists_reverse (κ : Fin (2 * #Γ.edgeFinset)) :
    ∃ κ', arrow Γ κ' = ((arrow Γ κ).2, (arrow Γ κ).1) := by
  have hmem : finProdFinEquiv ((arrow Γ κ).2, (arrow Γ κ).1) ∈ arrowList Γ := by
    simp only [arrowList, List.mem_filter, List.mem_finRange, Equiv.symm_apply_apply, true_and,
      decide_eq_true_eq]
    exact (arrow_adj Γ κ).symm
  obtain ⟨t, ht⟩ := List.mem_iff_get.1 hmem
  refine ⟨t.cast (length_arrowList Γ), ?_⟩
  simp only [arrow, Fin.cast_cast, Fin.cast_eq_self, ht, Equiv.symm_apply_apply]

/-- `A(Γ)` is Frobenius over every field `F`: the linear form that sends each returning path `X_a`
to `1` and every other basis element to `0` gives a nondegenerate pairing. -/
theorem isFrobenius (F : Type*) [Field F] : IsFrobenius F (ZigzagAlgebras Γ F) := by
  choose rev hrev using exists_reverse Γ
  let c : Index v (2 * #Γ.edgeFinset) → F :=
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun _ => 1)
  let p : Index v (2 * #Γ.edgeFinset) → Index v (2 * #Γ.edgeFinset) :=
    Sum.elim (fun a => .inr (.inr a)) (Sum.elim (fun κ => .inr (.inl (rev κ))) fun a => .inl a)
  refine isFrobenius_of_partner_numbered _ _ c p (fun i => ?_) (fun i i' hi' => ?_)
  · rcases i with a | κ | a
    · rw [sum_mul_relTensor_of_unique _ _ _ _ _ (.inr (.inr a)) fun k => by
        simp only [p, Sum.elim_inl, IsProduct, true_and]]
      simp [c]
    · rw [sum_mul_relTensor_of_unique _ _ _ _ _ (.inr (.inr (arrow Γ κ).1)) fun k => by
        simp only [p, Sum.elim_inr, Sum.elim_inl, IsProduct, hrev, true_and]]
      simp [c]
    · rw [sum_mul_relTensor_of_unique _ _ _ _ _ (.inr (.inr a)) fun k => by
        simp only [p, Sum.elim_inr, IsProduct, true_and]]
      simp [c]
  · refine sum_mul_relTensor_eq_zero _ _ _ _ _ fun k hk => ?_
    rcases i with a | κ | a <;> rcases i' with a' | κ' | a' <;>
      simp only [p, Sum.elim_inl, Sum.elim_inr, IsProduct] at hk
    all_goals first
      | (rw [hk.2]; rfl)
      | (simp only [hrev] at hk
         exact absurd (congrArg (fun κ => Sum.inr (Sum.inl κ))
          (arrow_injective Γ (Prod.ext hk.2.1 hk.1))) hi')
      | (obtain ⟨rfl, -⟩ := hk
         exact absurd rfl hi')

/-- When `Γ` has an edge, `A(Γ)` is not commutative over any field `F`: an arrow `(a|b)` satisfies
`e_a (a|b) = (a|b)` and `(a|b) e_a = 0`. -/
theorem not_isCommutative (hΓ : Γ.edgeFinset.Nonempty) (F : Type*) [Field F] :
    ¬IsCommutative (ZigzagAlgebras Γ F) := by
  have hpos : 0 < 2 * #Γ.edgeFinset := by have := hΓ.card_pos; omega
  let κ : Fin (2 * #Γ.edgeFinset) := ⟨0, hpos⟩
  refine not_isCommutative_relTensor _ (IsProduct Γ) (i := .inl (arrow Γ κ).1)
    (j := .inr (.inl κ)) (k := .inr (.inl κ)) ⟨rfl, rfl⟩ fun h => ?_
  exact (arrow_adj Γ κ).ne h.1.symm

end ZigzagAlgebras

end Catalogue
