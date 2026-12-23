import OpenTanuki.Catalogue.ProgramBuilder

/-! Products of structured matrices. Each entry of a structured matrix is zero or plus or minus
one input coordinate. Triangular, symmetric, skew-symmetric, and diagonal-plus-skew matrices are
given by their entries on, above, or below the diagonal, listed row by row. The product of two
structured matrices, with the coordinates of the first factor before those of the second, is
computed by expanding every entry of the product into its nonzero monomials. Each monomial
costs one product and one addition or subtraction, so a straight-line program computes the
product with twice as many operations as there are nonzero monomials. -/

namespace OpenTanuki.StraightLine

open MvPolynomial Finset

variable {F : Type*} [CommRing F]

/-- A matrix entry that is zero or plus or minus one coordinate; the flag marks a minus sign. -/
abbrev SEntry (N : ℕ) := Option (Bool × Fin N)

/-- The polynomial of an entry, for the coordinates given by `v`. -/
noncomputable def SEntry.toPoly {N : ℕ} {σ : Type*} (v : Fin N → MvPolynomial σ F) :
    SEntry N → MvPolynomial σ F
  | none => 0
  | some (false, t) => v t
  | some (true, t) => -v t

/-- The position at which row `i` starts when each row `r` holds `len r` entries. -/
def rowStart (len : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => rowStart len i + len i

theorem rowStart_mono (len : ℕ → ℕ) : Monotone (rowStart len) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

/-- The position of entry `c` of row `i` among the entries of `n` rows listed row by row, when
each row `r` holds `len r` entries. -/
def rowIndex (len : ℕ → ℕ) {n : ℕ} (i : Fin n) (c : ℕ) (hc : c < len i) :
    Fin (rowStart len n) :=
  ⟨rowStart len i + c, lt_of_lt_of_le (Nat.add_lt_add_left hc _) (rowStart_mono len i.2)⟩

/-- A dense `n × p` matrix, given by its entries in row-major order. -/
def denseEntry (n p : ℕ) (j : Fin n) (k : Fin p) : SEntry (n * p) :=
  some (false, finProdFinEquiv (j, k))

/-- An upper triangular `n × n` matrix, given by its entries on and above the diagonal in
row-major order. -/
def upperEntry (n : ℕ) (i j : Fin n) : SEntry (rowStart (fun r => n - r) n) :=
  if h : i ≤ j then some (false, rowIndex _ i (j - i) (by omega)) else none

/-- A lower triangular `n × n` matrix, given by its entries on and below the diagonal in
row-major order. -/
def lowerEntry (n : ℕ) (i j : Fin n) : SEntry (rowStart (fun r => r + 1) n) :=
  if h : j ≤ i then some (false, rowIndex _ i j (by omega)) else none

/-- A symmetric `n × n` matrix, given by its entries on and above the diagonal in row-major
order. -/
def symmetricEntry (n : ℕ) (i j : Fin n) : SEntry (rowStart (fun r => n - r) n) :=
  if h : i ≤ j then some (false, rowIndex _ i (j - i) (by omega))
  else some (false, rowIndex _ j (i - j) (by omega))

/-- A skew-symmetric `n × n` matrix with zero diagonal, given by its entries above the diagonal
in row-major order. -/
def skewEntry (n : ℕ) (i j : Fin n) : SEntry (rowStart (fun r => n - 1 - r) n) :=
  if h : i < j then some (false, rowIndex _ i (j - i - 1) (by omega))
  else if h' : j < i then some (true, rowIndex _ j (i - j - 1) (by omega)) else none

/-- The sum of a diagonal matrix and a skew-symmetric `n × n` matrix with zero diagonal, given
by its entries on and above the diagonal in row-major order. -/
def diagSkewEntry (n : ℕ) (i j : Fin n) : SEntry (rowStart (fun r => n - r) n) :=
  if h : i ≤ j then some (false, rowIndex _ i (j - i) (by omega))
  else some (true, rowIndex _ j (i - j) (by omega))

/-- The product of an `r × s` and an `s × c` structured matrix as polynomials in the
coordinates of the first factor followed by those of the second, flattened row by row. -/
noncomputable def structuredMul {N₁ N₂ r s c : ℕ} (A : Fin r → Fin s → SEntry N₁)
    (B : Fin s → Fin c → SEntry N₂) : Fin (r * c) → MvPolynomial (Fin (N₁ + N₂)) F :=
  fun o => ∑ j, SEntry.toPoly (fun t => X (Fin.castAdd N₂ t)) (A (finProdFinEquiv.symm o).1 j) *
    SEntry.toPoly (fun t => X (Fin.natAdd N₁ t)) (B j (finProdFinEquiv.symm o).2)

/-- The number of nonzero monomials of the product of two structured matrices. -/
def monomialCount {N₁ N₂ r s c : ℕ} (A : Fin r → Fin s → SEntry N₁)
    (B : Fin s → Fin c → SEntry N₂) : ℕ :=
  ∑ o : Fin r × Fin c, (univ.filter fun j => (A o.1 j).isSome ∧ (B j o.2).isSome).card

namespace Reaches

variable {n : ℕ} {w : Costs} {c : ℕ} {S : Set (MvPolynomial (Fin n) F)}

/-- The constant zero is reachable at the cost of one constant. -/
theorem zero (h : Reaches w c S) : Reaches w (c + w.const) (insert 0 S) :=
  h.step fun _ _ => ⟨.const 0, le_rfl, by simp only [Instr.eval, map_zero]⟩

/-- Adding a product of two signed coordinates to a reachable polynomial costs one product and
one addition or subtraction. -/
theorem addEntryProduct (h : Reaches w c S) {acc : MvPolynomial (Fin n) F} (hacc : acc ∈ S)
    {N₁ N₂ : ℕ} (va : Fin N₁ → MvPolynomial (Fin n) F) (vb : Fin N₂ → MvPolynomial (Fin n) F)
    (hva : ∀ t, va t ∈ S) (hvb : ∀ t, vb t ∈ S) {a : SEntry N₁} {b : SEntry N₂}
    (ha : a.isSome) (hb : b.isSome) :
    Reaches w (c + (w.mul + w.add)) (insert (acc + SEntry.toPoly va a * SEntry.toPoly vb b) S) := by
  obtain ⟨⟨sa, ta⟩, rfl⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨⟨sb, tb⟩, rfl⟩ := Option.isSome_iff_exists.mp hb
  have h1 := h.mul (hva ta) (hvb tb)
  have hsub : insert (acc + SEntry.toPoly va (some (sa, ta)) *
      SEntry.toPoly vb (some (sb, tb))) S ⊆
      insert (acc + SEntry.toPoly va (some (sa, ta)) * SEntry.toPoly vb (some (sb, tb)))
        (insert (va ta * vb tb) S) :=
    Set.insert_subset_insert (Set.subset_insert _ _)
  rw [← Nat.add_assoc]
  cases sa <;> cases sb
  · have h2 := h1.add (Set.mem_insert_of_mem _ hacc) (Set.mem_insert _ _)
    exact h2.mono le_rfl hsub
  · have h2 := h1.sub (Set.mem_insert_of_mem _ hacc) (Set.mem_insert _ _)
    refine h2.mono le_rfl (hsub.trans (le_of_eq ?_))
    simp only [SEntry.toPoly, mul_neg, sub_eq_add_neg]
  · have h2 := h1.sub (Set.mem_insert_of_mem _ hacc) (Set.mem_insert _ _)
    refine h2.mono le_rfl (hsub.trans (le_of_eq ?_))
    simp only [SEntry.toPoly, neg_mul, sub_eq_add_neg]
  · have h2 := h1.add (Set.mem_insert_of_mem _ hacc) (Set.mem_insert _ _)
    refine h2.mono le_rfl (hsub.trans (le_of_eq ?_))
    simp only [SEntry.toPoly, neg_mul_neg]

/-- A sum over `s` of products of signed coordinates costs one constant and, for each term, one
product and one addition or subtraction. -/
theorem entrySum {N₁ N₂ : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (va : Fin N₁ → MvPolynomial (Fin n) F) (vb : Fin N₂ → MvPolynomial (Fin n) F)
    (hva : ∀ t, va t ∈ S) (hvb : ∀ t, vb t ∈ S) (a : ι → SEntry N₁) (b : ι → SEntry N₂)
    (hab : ∀ j ∈ s, (a j).isSome ∧ (b j).isSome) (h : Reaches w c S) :
    Reaches w (c + (w.const + s.card * (w.mul + w.add)))
      (insert (∑ j ∈ s, SEntry.toPoly va (a j) * SEntry.toPoly vb (b j)) S) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.card_empty, Nat.zero_mul, Nat.add_zero]
      using h.zero
  | insert j s hj ih =>
    have h1 := ih fun i hi => hab i (Finset.mem_insert_of_mem hi)
    have h2 := h1.addEntryProduct (Set.mem_insert _ _) va vb
      (fun t => Set.mem_insert_of_mem _ (hva t)) (fun t => Set.mem_insert_of_mem _ (hvb t))
      (hab j (Finset.mem_insert_self j s)).1 (hab j (Finset.mem_insert_self j s)).2
    refine h2.mono (le_of_eq ?_) ?_
    · rw [Finset.card_insert_of_notMem hj]
      ring
    · rw [Finset.sum_insert hj, add_comm]
      exact Set.insert_subset_insert (Set.subset_insert _ _)

end Reaches

/-- A straight-line program computes the product of two structured matrices with one product
and one addition or subtraction per nonzero monomial. -/
theorem totalComplexity_structuredMul_le {N₁ N₂ r s c : ℕ} (A : Fin r → Fin s → SEntry N₁)
    (B : Fin s → Fin c → SEntry N₂) (v : ℕ) (hv : 2 * monomialCount A B ≤ v) :
    totalComplexity (structuredMul (F := F) A B) ≤ v := by
  classical
  let S : Set (MvPolynomial (Fin (N₁ + N₂)) F) := Set.range X
  let J : Fin r × Fin c → Finset (Fin s) := fun o =>
    univ.filter fun j => (A o.1 j).isSome ∧ (B j o.2).isSome
  let g : Fin r × Fin c → MvPolynomial (Fin (N₁ + N₂)) F := fun o =>
    ∑ j ∈ J o, SEntry.toPoly (fun t => X (Fin.castAdd N₂ t)) (A o.1 j) *
      SEntry.toPoly (fun t => X (Fin.natAdd N₁ t)) (B j o.2)
  have hall : ∀ T : Finset (Fin r × Fin c), Reaches Costs.total
      (0 + ∑ o ∈ T, (Costs.total.const + (J o).card * (Costs.total.mul + Costs.total.add)))
      (S ∪ g '' T) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, Finset.coe_empty, Set.image_empty,
        Set.union_empty, Nat.add_zero, S] using Reaches.inputs (F := F) (n := N₁ + N₂) Costs.total
    | insert o T ho ih =>
      have h2 := ih.entrySum (J o) (fun t => X (Fin.castAdd N₂ t)) (fun t => X (Fin.natAdd N₁ t))
        (fun t => Or.inl ⟨_, rfl⟩) (fun t => Or.inl ⟨_, rfl⟩) (fun j => A o.1 j) (fun j => B j o.2)
        (fun j hj => by simpa only [J, Finset.mem_filter, Finset.mem_univ, true_and] using hj)
      refine h2.mono (le_of_eq ?_) ?_
      · rw [Finset.sum_insert ho]
        ring
      · rw [Finset.coe_insert, Set.image_insert_eq]
        rintro x (hx | rfl | hx)
        · exact Or.inr (Or.inl hx)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hx)
  have hout : ∀ o : Fin (r * c), structuredMul (F := F) A B o ∈
      S ∪ g '' ((univ : Finset (Fin r × Fin c)) : Set (Fin r × Fin c)) := by
    intro o
    refine Or.inr ⟨finProdFinEquiv.symm o, Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
    simp only [g, J, structuredMul]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rfl
    · rcases not_and_or.mp hj with hA | hB
      · rw [Option.not_isSome_iff_eq_none.mp hA]
        simp only [SEntry.toPoly, zero_mul]
      · rw [Option.not_isSome_iff_eq_none.mp hB]
        simp only [SEntry.toPoly, mul_zero]
  refine Nat.sInf_le (((hall univ).computableWithin hout).mono (le_trans (le_of_eq ?_) hv))
  simp only [Costs.total, monomialCount, Finset.mul_sum, J]
  rw [Nat.zero_add]
  refine Finset.sum_congr rfl fun o _ => ?_
  ring

end OpenTanuki.StraightLine
