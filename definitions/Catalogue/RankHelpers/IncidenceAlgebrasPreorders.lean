import Catalogue.IncidenceAlgebrasPreorders
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise

/-! The incidence algebra of the Boolean lattice of subsets of `{1, …, n}` has dimension `3^n`.

The basis of the incidence algebra `I(P, F)` of a preorder `P` on `Fin N` is the list of related
pairs, whose length is the number of pairs `(i, j)` with `P i j`. For the Boolean lattice, a
subset `S` of `{1, …, n}` is the number `ν(S) < 2^n` whose binary digit `s - 1` marks the element
`s`, and `S ⊆ T` when `ν(S) ||| ν(T) = ν(T)`, that is, when every binary digit of `ν(S)` that is
`1` is also `1` in `ν(T)`. Reading the `n` binary digits identifies `Fin (2^n)` with the functions
`Fin n → Fin 2`, and then the related pairs are the pairs of functions `(f, g)` with `f i ≤ g i`
for every `i`. Each coordinate has three choices `(0, 0)`, `(0, 1)`, `(1, 1)`, so there are `3^n`
related pairs. -/

namespace OpenTanuki.Phase1.IncidenceAlgebrasPreorders

open Catalogue Catalogue.IncidenceAlgebrasPreorders

/-- The number of related pairs of a preorder `P` on `Fin N`, the length of the list `pairs N P`,
is the number of pairs `(i, j)` with `P i j`. -/
theorem length_pairs {N : ℕ} (P : Fin N → Fin N → Prop) [DecidableRel P] :
    (pairs N P).length = (Finset.univ.filter fun p : Fin N × Fin N => P p.1 p.2).card := by
  rw [← List.toFinset_card_of_nodup nodup_pairs]
  congr 1
  ext ⟨i, j⟩
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_pairs

/-- The binary digit `i` of `S < 2^n` is `1` exactly when the digit function of `S` takes the
value `1` at `i`. -/
theorem testBit_iff {n : ℕ} (S : Fin (2 ^ n)) (i : Fin n) :
    (S : ℕ).testBit i = true ↔ ((finFunctionFinEquiv.symm S : Fin n → Fin 2) i : ℕ) = 1 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  rfl

/-- `S ⊆ T` for subsets of `{1, …, n}` written as binary numbers exactly when the digit functions
`f, g : Fin n → Fin 2` of `S` and `T` satisfy `f i ≤ g i` for every `i`. -/
theorem subsetRel_iff {n : ℕ} (S T : Fin (2 ^ n)) :
    subsetRel n S T ↔ ∀ i, (finFunctionFinEquiv.symm S : Fin n → Fin 2) i ≤
      (finFunctionFinEquiv.symm T : Fin n → Fin 2) i := by
  have hdig (U : Fin (2 ^ n)) (i : Fin n) :
      ((finFunctionFinEquiv.symm U : Fin n → Fin 2) i : ℕ) = 0 ∨
        ((finFunctionFinEquiv.symm U : Fin n → Fin 2) i : ℕ) = 1 := by
    have := ((finFunctionFinEquiv.symm U : Fin n → Fin 2) i).isLt
    omega
  constructor
  · intro h i
    have hb := congrArg (fun x => Nat.testBit x i) h
    simp only [Nat.testBit_or] at hb
    rw [Fin.le_iff_val_le_val]
    rcases hdig S i with h0 | h1
    · omega
    · have hS : (S : ℕ).testBit i = true := (testBit_iff S i).2 h1
      rw [hS, Bool.true_or] at hb
      have hT := (testBit_iff T i).1 hb.symm
      omega
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_or]
    by_cases hk : k < n
    · have hle := Fin.le_iff_val_le_val.1 (h ⟨k, hk⟩)
      cases hS : (S : ℕ).testBit k
      · rfl
      · have h1 := (testBit_iff S ⟨k, hk⟩).1 hS
        have hT : (T : ℕ).testBit k = true := (testBit_iff T ⟨k, hk⟩).2 (by
          rcases hdig T ⟨k, hk⟩ with h0 | h1' <;> omega)
        rw [hT]
        rfl
    · have hS : (S : ℕ).testBit k = false :=
        Nat.testBit_lt_two_pow (S.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [hS, Bool.false_or]

/-- The pairs `(a, b)` of elements of `Fin 2` with `a ≤ b` are `(0, 0)`, `(0, 1)`, and
`(1, 1)`. -/
theorem card_le_pairs : Fintype.card {q : Fin 2 × Fin 2 // q.1 ≤ q.2} = 3 := by
  decide

/-- The Boolean lattice of subsets of `{1, …, n}` has `3^n` pairs `S ⊆ T`. -/
theorem card_subsetRel (n : ℕ) :
    (Finset.univ.filter fun p : Fin (2 ^ n) × Fin (2 ^ n) => subsetRel n p.1 p.2).card =
      3 ^ n := by
  rw [← Fintype.card_subtype]
  let e₁ : {p : Fin (2 ^ n) × Fin (2 ^ n) // subsetRel n p.1 p.2} ≃
      {p : (Fin n → Fin 2) × (Fin n → Fin 2) // ∀ i, p.1 i ≤ p.2 i} :=
    Equiv.subtypeEquiv (finFunctionFinEquiv.symm.prodCongr finFunctionFinEquiv.symm)
      fun p => subsetRel_iff p.1 p.2
  let e₂ : {p : (Fin n → Fin 2) × (Fin n → Fin 2) // ∀ i, p.1 i ≤ p.2 i} ≃
      (Fin n → {q : Fin 2 × Fin 2 // q.1 ≤ q.2}) :=
    (Equiv.subtypeEquiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 2)
        (fun _ => Fin 2)).symm fun p => Iff.rfl).trans
      (Equiv.subtypePiEquivPi (p := fun _ (q : Fin 2 × Fin 2) => q.1 ≤ q.2))
  rw [Fintype.card_congr (e₁.trans e₂), Fintype.card_fun, card_le_pairs, Fintype.card_fin]

/-- The incidence algebra of the Boolean lattice of subsets of `{1, …, n}` has a basis of size
`3^n`. -/
theorem length_pairs_subsetRel (n : ℕ) : (pairs (2 ^ n) (subsetRel n)).length = 3 ^ n := by
  rw [length_pairs, card_subsetRel]

end OpenTanuki.Phase1.IncidenceAlgebrasPreorders
