import Catalogue.Properties.Support.UnprovedSimpleGroups

/-! Matrices over `𝔽_3` stored bitsliced, as pairs of numbers.

A pair `(X_1, X_2)` of natural numbers stores the `d × d` matrix over `ZMod 3` whose entry `(i, j)`
is `[bit i d + j of X_1] + 2 [bit i d + j of X_2]` (`toMat`). The product (`mul`) adds, for each
`k < d`, the outer product of the column `k` of the first factor and the row `k` of the second,
with whole-number shifts, masks, and products as in `Catalogue.Properties.UnprovedSimpleGroups.F2Mat`,
and with the sum of `𝔽_3` computed bitwise (`add`). It represents the matrix product when no
position below `d^2` has both bits set in either factor (`Valid`, `toMat_mul`); such a product is
again valid (`valid_mul`). A pair also represents the matrix of a list of rows in base `3` when
the bits of each of its rows match the base-`3` digits (`rowsMatch`, `toMat_eq_of_rowsMatch`). -/

namespace Catalogue.Properties.BitslicedTernaryMatrices

open Catalogue.Properties.UnprovedSimpleGroups Catalogue.SimpleGroupsMatrices

/-- The element `[b_1] + 2 [b_2]` of `ZMod 3` of two bits. -/
def val (b₁ b₂ : Bool) : ZMod 3 := (if b₁ then 1 else 0) + (if b₂ then 2 else 0)

/-- The `d × d` matrix over `ZMod 3` of a pair `(X_1, X_2)`: its entry `(i, j)` is
`[bit i d + j of X_1] + 2 [bit i d + j of X_2]`. -/
def toMat (d : ℕ) (X : ℕ × ℕ) : Matrix (Fin d) (Fin d) (ZMod 3) :=
  Matrix.of fun i j => val (X.1.testBit (i * d + j)) (X.2.testBit (i * d + j))

/-- A pair is valid for the size `d` when no position `i d + j` with `i, j < d` has both bits set. -/
def Valid (d : ℕ) (X : ℕ × ℕ) : Prop :=
  ∀ i < d, ∀ j < d, ¬ (X.1.testBit (i * d + j) = true ∧ X.2.testBit (i * d + j) = true)

/-- The first bit of the sum `s + t` in `𝔽_3` of the elements with bits `(s_1, s_2)` and
`(t_1, t_2)`. -/
def addBit₁ (s₁ s₂ t₁ t₂ : Bool) : Bool :=
  (s₁ ^^ (s₁ && (t₁ || t₂))) || (t₁ ^^ (t₁ && (s₁ || s₂))) || (s₂ && t₂)

/-- The second bit of the sum `s + t` in `𝔽_3` of the elements with bits `(s_1, s_2)` and
`(t_1, t_2)`. -/
def addBit₂ (s₁ s₂ t₁ t₂ : Bool) : Bool :=
  (s₂ ^^ (s₂ && (t₁ || t₂))) || (t₂ ^^ (t₂ && (s₁ || s₂))) || (s₁ && t₁)

/-- The entrywise sum in `𝔽_3` of two pairs, computed with bitwise operations on whole numbers. -/
def add (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 ^^^ (x.1 &&& (y.1 ||| y.2))) ||| (y.1 ^^^ (y.1 &&& (x.1 ||| x.2))) ||| (x.2 &&& y.2),
    (x.2 ^^^ (x.2 &&& (y.1 ||| y.2))) ||| (y.2 ^^^ (y.2 &&& (x.1 ||| x.2))) ||| (x.1 &&& y.1))

/-- The outer product of the column `k` of `X` and the row `k` of `Y`, entrywise in `𝔽_3`:
`1 · 1 = 2 · 2 = 1` and `1 · 2 = 2 · 1 = 2`. -/
def term (d : ℕ) (X Y : ℕ × ℕ) (k : ℕ) : ℕ × ℕ :=
  (F2Mat.outer d X.1 Y.1 k ||| F2Mat.outer d X.2 Y.2 k,
    F2Mat.outer d X.1 Y.2 k ||| F2Mat.outer d X.2 Y.1 k)

/-- The sum over `k < m` of the outer products of the columns `k` of `X` and the rows `k` of `Y`. -/
def mulAux (d : ℕ) (X Y : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 => add (mulAux d X Y k) (term d X Y k)

/-- The product of two `d × d` matrices over `𝔽_3` stored as pairs. -/
def mul (d : ℕ) (X Y : ℕ × ℕ) : ℕ × ℕ := mulAux d X Y d

/-- The identity matrix, stored as a pair. -/
def one (d : ℕ) : ℕ × ℕ := (F2Mat.one d, 0)

theorem testBit_add₁ (x y : ℕ × ℕ) (p : ℕ) :
    (add x y).1.testBit p = addBit₁ (x.1.testBit p) (x.2.testBit p) (y.1.testBit p) (y.2.testBit p) := by
  simp [add, addBit₁]

theorem testBit_add₂ (x y : ℕ × ℕ) (p : ℕ) :
    (add x y).2.testBit p = addBit₂ (x.1.testBit p) (x.2.testBit p) (y.1.testBit p) (y.2.testBit p) := by
  simp [add, addBit₂]

theorem testBit_term₁ {d : ℕ} (hd : 0 < d) (X Y : ℕ × ℕ) {i j : ℕ} (k : ℕ) (hi : i < d)
    (hj : j < d) :
    (term d X Y k).1.testBit (i * d + j) =
      ((X.1.testBit (i * d + k) && Y.1.testBit (k * d + j)) ||
        (X.2.testBit (i * d + k) && Y.2.testBit (k * d + j))) := by
  simp only [term, Nat.testBit_or, F2Mat.testBit_outer hd _ _ k hj, hi, decide_true,
    Bool.true_and]

theorem testBit_term₂ {d : ℕ} (hd : 0 < d) (X Y : ℕ × ℕ) {i j : ℕ} (k : ℕ) (hi : i < d)
    (hj : j < d) :
    (term d X Y k).2.testBit (i * d + j) =
      ((X.1.testBit (i * d + k) && Y.2.testBit (k * d + j)) ||
        (X.2.testBit (i * d + k) && Y.1.testBit (k * d + j))) := by
  simp only [term, Nat.testBit_or, F2Mat.testBit_outer hd _ _ k hj, hi, decide_true,
    Bool.true_and]

/-- One step of the product, on the bits of one entry: adding the product of two valid elements
of `𝔽_3` to a valid element gives the sum in `ZMod 3`, and a valid element. -/
theorem step_bool (s₁ s₂ x₁ x₂ y₁ y₂ : Bool) (hs : ¬ (s₁ = true ∧ s₂ = true))
    (hx : ¬ (x₁ = true ∧ x₂ = true)) (hy : ¬ (y₁ = true ∧ y₂ = true)) :
    val (addBit₁ s₁ s₂ ((x₁ && y₁) || (x₂ && y₂)) ((x₁ && y₂) || (x₂ && y₁)))
        (addBit₂ s₁ s₂ ((x₁ && y₁) || (x₂ && y₂)) ((x₁ && y₂) || (x₂ && y₁))) =
      val s₁ s₂ + val x₁ x₂ * val y₁ y₂ ∧
    ¬ (addBit₁ s₁ s₂ ((x₁ && y₁) || (x₂ && y₂)) ((x₁ && y₂) || (x₂ && y₁)) = true ∧
      addBit₂ s₁ s₂ ((x₁ && y₁) || (x₂ && y₂)) ((x₁ && y₂) || (x₂ && y₁)) = true) := by
  revert s₁ s₂ x₁ x₂ y₁ y₂
  decide

/-- The entry `(i, j)` of the sum of the first `m` outer products, and its validity. -/
theorem entry_mulAux {d : ℕ} (hd : 0 < d) {X Y : ℕ × ℕ} (hX : Valid d X) (hY : Valid d Y)
    {i j : ℕ} (hi : i < d) (hj : j < d) :
    ∀ m ≤ d, val ((mulAux d X Y m).1.testBit (i * d + j)) ((mulAux d X Y m).2.testBit (i * d + j)) =
        ∑ k ∈ Finset.range m, val (X.1.testBit (i * d + k)) (X.2.testBit (i * d + k)) *
          val (Y.1.testBit (k * d + j)) (Y.2.testBit (k * d + j)) ∧
      ¬ ((mulAux d X Y m).1.testBit (i * d + j) = true ∧
        (mulAux d X Y m).2.testBit (i * d + j) = true) := by
  intro m
  induction m with
  | zero => intro _; simp [mulAux, val]
  | succ m ih =>
    intro hm
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hs := step_bool ((mulAux d X Y m).1.testBit (i * d + j))
      ((mulAux d X Y m).2.testBit (i * d + j)) (X.1.testBit (i * d + m))
      (X.2.testBit (i * d + m)) (Y.1.testBit (m * d + j)) (Y.2.testBit (m * d + j)) h2
      (hX i hi m (by omega)) (hY m (by omega) j hj)
    simp only [mulAux, testBit_add₁, testBit_add₂, testBit_term₁ hd X Y m hi hj,
      testBit_term₂ hd X Y m hi hj]
    refine ⟨?_, hs.2⟩
    rw [hs.1, h1, Finset.sum_range_succ]

/-- The product of valid pairs represents the product of the matrices. -/
theorem toMat_mul {d : ℕ} (hd : 0 < d) {X Y : ℕ × ℕ} (hX : Valid d X) (hY : Valid d Y) :
    toMat d (mul d X Y) = toMat d X * toMat d Y := by
  ext i j
  simp only [toMat, Matrix.of_apply, Matrix.mul_apply, mul]
  rw [(entry_mulAux hd hX hY i.isLt j.isLt d le_rfl).1]
  exact (Fin.sum_univ_eq_sum_range (fun k => val (X.1.testBit (i * d + k))
    (X.2.testBit (i * d + k)) * val (Y.1.testBit (k * d + j)) (Y.2.testBit (k * d + j))) d).symm

/-- The product of valid pairs is valid. -/
theorem valid_mul {d : ℕ} (hd : 0 < d) {X Y : ℕ × ℕ} (hX : Valid d X) (hY : Valid d Y) :
    Valid d (mul d X Y) := fun _ hi _ hj => (entry_mulAux hd hX hY hi hj d le_rfl).2

/-- A pair with no bit set in both numbers is valid. -/
theorem valid_of_land {d : ℕ} {X : ℕ × ℕ} (h : X.1 &&& X.2 = 0) : Valid d X := by
  intro i _ j _ hb
  have := congrArg (fun n => n.testBit (i * d + j)) h
  simp [Nat.testBit_and, hb.1, hb.2] at this

/-- The identity is represented by `one d`. -/
theorem toMat_one {d : ℕ} : toMat d (one d) = 1 := by
  have hrows : ∀ r ∈ (List.range d).map (2 ^ ·), r < 2 ^ d := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    exact Nat.pow_lt_pow_right (by norm_num) (List.mem_range.mp hi)
  ext i j
  have h := F2Mat.testBit_enc d _ hrows i j.isLt
  rw [F2Mat.getD_map_range, ite_eq_left i.isLt, Nat.testBit_two_pow] at h
  simp only [toMat, one, F2Mat.one, Matrix.of_apply, Matrix.one_apply, h, val, Nat.zero_testBit]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Fin.val_ne_of_ne hij]

/-- The identity is valid. -/
theorem valid_one (d : ℕ) : Valid d (one d) := valid_of_land (by simp [one])

/-! ### Matching base-`3` rows -/

/-- Whether the first `n` bits of `p_1` and `p_2` match the first `n` base-`3` digits of `r`:
digit `j` of `r` is `[bit j of p_1] + 2 [bit j of p_2]`. -/
def digitsMatch : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | n + 1, p₁, p₂, r => (p₁ % 2 + 2 * (p₂ % 2) == r % 3) && digitsMatch n (p₁ / 2) (p₂ / 2) (r / 3)

theorem val_testBit_zero (p₁ p₂ r : ℕ) (h : p₁ % 2 + 2 * (p₂ % 2) = r % 3) :
    val (p₁.testBit 0) (p₂.testBit 0) = ((r % 3 : ℕ) : ZMod 3) := by
  rw [← h, Nat.testBit_zero, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one p₁ with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one p₂ with h2 | h2 <;> (simp only [h1, h2]; decide)

theorem digitsMatch_spec : ∀ (n p₁ p₂ r : ℕ), digitsMatch n p₁ p₂ r = true →
    ∀ j < n, val (p₁.testBit j) (p₂.testBit j) = ((r / 3 ^ j % 3 : ℕ) : ZMod 3) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ j hj; omega
  | succ n ih =>
    intro p₁ p₂ r h j hj
    simp only [digitsMatch, Bool.and_eq_true, beq_iff_eq] at h
    cases j with
    | zero => simpa using val_testBit_zero p₁ p₂ r h.1
    | succ j =>
      rw [← Nat.testBit_div_two, ← Nat.testBit_div_two, ih _ _ _ h.2 j (by omega), pow_succ',
        ← Nat.div_div_eq_div_mul]

/-- The row `i` of a matrix stored as one number: its bits `i d, …, i d + d - 1`. -/
def row (d X i : ℕ) : ℕ := (X >>> (i * d)) &&& (2 ^ d - 1)

/-- Whether the rows `s, …, s + n - 1` of a pair match the listed rows in base `3`. -/
def rowsMatch (d : ℕ) (X : ℕ × ℕ) (rows : List ℕ) (s n : ℕ) : Bool :=
  (List.range' s n).all fun i => digitsMatch d (row d X.1 i) (row d X.2 i) (rows.getD i 0)

theorem rowsMatch_add (d : ℕ) (X : ℕ × ℕ) (rows : List ℕ) (s m n : ℕ) :
    rowsMatch d X rows s (m + n) = (rowsMatch d X rows s m && rowsMatch d X rows (s + m) n) := by
  simp only [rowsMatch, ← List.range'_append_1, List.all_append]

/-- A pair whose rows `0, …, d - 1` match the listed rows in base `3` represents their matrix. -/
theorem toMat_eq_of_rowsMatch {d : ℕ} {X : ℕ × ℕ} {rows : List ℕ}
    (h : rowsMatch d X rows 0 d = true) : toMat d X = matrixOfRows 3 d rows := by
  ext i j
  have hi : (i : ℕ) ∈ List.range' 0 d := by simp
  have hm := List.all_eq_true.mp h i hi
  have hspec := digitsMatch_spec d _ _ _ hm j j.isLt
  rw [row, row, F2Mat.testBit_row d X.1 i j.isLt, F2Mat.testBit_row d X.2 i j.isLt] at hspec
  simp only [toMat, matrixOfRows, Matrix.of_apply]
  exact hspec

end Catalogue.Properties.BitslicedTernaryMatrices
