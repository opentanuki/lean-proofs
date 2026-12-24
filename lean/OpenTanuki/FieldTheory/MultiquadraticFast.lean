import OpenTanuki.FieldTheory.MultiquadraticModel

/-! Sparse exact arithmetic in `MultiQuadModel a`, by computations that reduce quickly in the
kernel. A list of pairs `(i, x)` stands for the sum of the terms `x √a^i`, where `√a^i` is the
square-free monomial of the bits of `i`, terms with labels at least `2^n` being dropped. Sums
concatenate lists, a product multiplies every pair of terms, with labels combined by exclusive or
and coefficients multiplied by the radicands of the common bits, and equality is decided by
sorting the terms by label with merges that add the coefficients of equal labels. Each operation is proved to agree with the arithmetic
of `MultiQuadModel a`. -/

namespace OpenTanuki.FieldTheory

open Catalogue

namespace MultiQuadFast

variable {n : ℕ} (a : Fin n → ℚ)

/-- The product of the radicands at the set bits of `b` among the first `s` bits. -/
def bitFactor (b : ℕ) : ℕ → ℚ
  | 0 => 1
  | s + 1 => (if h : s < n then (if b.testBit s then a ⟨s, h⟩ else 1) else 1) * bitFactor b s
termination_by structural s => s

/-- The scalar in the product of the basis monomials with labels `i` and `j`. -/
def factor (i j : ℕ) : ℚ := bitFactor a (i &&& j) n

private theorem bitFactor_eq (b s : ℕ) :
    bitFactor a b s = ∏ t ∈ Finset.range s,
      (if h : t < n then (if b.testBit t then a ⟨t, h⟩ else 1) else 1) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [bitFactor, ih, Finset.prod_range_succ, mul_comm]

/-- The computed scalar is the structure constant of the model. -/
theorem factor_eq (i j : ℕ) : factor a i j = multiQuadFactor a i j := by
  rw [factor, bitFactor_eq, multiQuadFactor, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun s _ => ?_
  simp only [s.isLt, ↓reduceDIte, Nat.testBit_land, Bool.and_eq_true]

/-- The coordinates of the single term `x √a^i`. -/
def single (p : ℕ × ℚ) : MultiQuadModel a := fun k => if k.val = p.1 then p.2 else 0

/-- The element given by a list of terms. -/
def ofTerms (l : List (ℕ × ℚ)) : MultiQuadModel a := (l.map (single a)).sum

/-- The products of the term `x √a^i` with a list of terms. -/
def mulRow (i : ℕ) (x : ℚ) : List (ℕ × ℚ) → List (ℕ × ℚ)
  | [] => []
  | (j, y) :: t =>
    if j < 2 ^ n then (i ^^^ j, factor a i j * x * y) :: mulRow i x t else mulRow i x t
termination_by structural l => l

/-- The product of two lists of terms. -/
def mul : List (ℕ × ℚ) → List (ℕ × ℚ) → List (ℕ × ℚ)
  | [], _ => []
  | (i, x) :: s, t => if i < 2 ^ n then mulRow a i x t ++ mul s t else mul s t
termination_by structural s => s

/-- Merge two lists of terms sorted by label, adding the coefficients of equal labels, in at
most `f` steps. -/
def mergeTerms : ℕ → List (ℕ × ℚ) → List (ℕ × ℚ) → List (ℕ × ℚ)
  | 0, s, t => s ++ t
  | _ + 1, [], t => t
  | _ + 1, p :: s, [] => p :: s
  | f + 1, (i, x) :: s, (j, y) :: t =>
    if i < j then (i, x) :: mergeTerms f s ((j, y) :: t)
    else if j < i then (j, y) :: mergeTerms f ((i, x) :: s) t
    else (i, x + y) :: mergeTerms f s t
termination_by structural f => f

/-- Merge adjacent lists of terms. -/
def mergePairs (f : ℕ) : List (List (ℕ × ℚ)) → List (List (ℕ × ℚ))
  | s :: t :: r => mergeTerms f s t :: mergePairs f r
  | [s] => [s]
  | [] => []
termination_by structural r => r

/-- Sort a list of terms by label and add the coefficients of equal labels, by merging. -/
def collect (l : List (ℕ × ℚ)) : List (ℕ × ℚ) :=
  ((Nat.repeat (mergePairs (l.length + 1)) (Nat.log2 l.length + 1) (l.map fun p => [p])).foldr
    (mergeTerms (l.length + 1)) [])

/-- The terms with nonzero collected coefficients. -/
def normalize (l : List (ℕ × ℚ)) : List (ℕ × ℚ) := (collect l).filter fun p => p.2 != 0

/-- The terms of the negative. -/
def neg (l : List (ℕ × ℚ)) : List (ℕ × ℚ) := l.map fun p => (p.1, -p.2)

/-- The terms of a rational multiple. -/
def smul (c : ℚ) (l : List (ℕ × ℚ)) : List (ℕ × ℚ) := l.map fun p => (p.1, c * p.2)

/-- Whether two lists of terms give the same element. -/
def beq (s t : List (ℕ × ℚ)) : Bool := (collect (s ++ neg t)).all fun p => p.2 == 0

variable {a}

@[simp] theorem ofTerms_nil : ofTerms a [] = 0 := rfl

@[simp] theorem ofTerms_cons (p : ℕ × ℚ) (l : List (ℕ × ℚ)) :
    ofTerms a (p :: l) = single a p + ofTerms a l := by
  simp [ofTerms]

/-- Concatenation of terms is addition. -/
theorem ofTerms_append (s t : List (ℕ × ℚ)) : ofTerms a (s ++ t) = ofTerms a s + ofTerms a t := by
  simp [ofTerms]

private theorem single_add (k : ℕ) (x y : ℚ) :
    single a (k, x + y) = single a (k, x) + single a (k, y) :=
  StructAlg.ext fun i => by
    simp only [single, StructAlg.add_apply]
    split_ifs <;> ring

private theorem single_zero (k : ℕ) : single a (k, 0) = 0 :=
  StructAlg.ext fun i => by simp only [single, StructAlg.zero_apply, ite_self]

private theorem single_smul (k : ℕ) (c x : ℚ) : single a (k, c * x) = c • single a (k, x) :=
  StructAlg.ext fun i => by
    simp only [single, StructAlg.smul_apply]
    split_ifs <;> ring

private theorem single_eq_of_le {p : ℕ × ℚ} (h : 2 ^ n ≤ p.1) : single a p = 0 :=
  StructAlg.ext fun i => by
    simp only [single, StructAlg.zero_apply]
    split_ifs with h'
    · have := i.isLt; omega
    · rfl

private theorem single_eq_smul_basis {i : ℕ} (h : i < 2 ^ n) (x : ℚ) :
    single a (i, x) = x • StructAlg.basis ⟨i, h⟩ :=
  StructAlg.ext fun k => by
    simp only [single, StructAlg.smul_apply, StructAlg.basis_apply, Fin.ext_iff]
    split_ifs with h1 h2 h2
    · ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · ring

private theorem single_mul_single {i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) (x y : ℚ) :
    single a (i, x) * single a (j, y) = single a (i ^^^ j, factor a i j * x * y) := by
  rw [single_eq_smul_basis hi, single_eq_smul_basis hj, smul_mul_smul_comm]
  refine StructAlg.ext fun k => ?_
  rw [StructAlg.smul_apply, MultiQuadModel.basis_mul_basis_apply, single, factor_eq]
  dsimp only
  split_ifs with h1 h2 h2
  · ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · ring

private theorem ofTerms_mulRow {i : ℕ} (hi : i < 2 ^ n) (x : ℚ) (t : List (ℕ × ℚ)) :
    ofTerms a (mulRow a i x t) = single a (i, x) * ofTerms a t := by
  induction t with
  | nil => simp [mulRow]
  | cons q t ih =>
    obtain ⟨j, y⟩ := q
    rw [mulRow, ofTerms_cons, mul_add]
    split_ifs with hj
    · rw [ofTerms_cons, ih, single_mul_single hi hj]
    · rw [ih, single_eq_of_le (show 2 ^ n ≤ (j, y).1 from Nat.le_of_not_lt hj), mul_zero, zero_add]

/-- The list product agrees with the product of `MultiQuadModel a`. -/
theorem ofTerms_mul (s t : List (ℕ × ℚ)) : ofTerms a (mul a s t) = ofTerms a s * ofTerms a t := by
  induction s with
  | nil => simp [mul]
  | cons p s ih =>
    obtain ⟨i, x⟩ := p
    rw [mul, ofTerms_cons, add_mul]
    split_ifs with hi
    · rw [ofTerms_append, ofTerms_mulRow hi, ih]
    · rw [ih, single_eq_of_le (show 2 ^ n ≤ (i, x).1 from Nat.le_of_not_lt hi), zero_mul, zero_add]

/-- The negated terms give the negative. -/
theorem ofTerms_neg (l : List (ℕ × ℚ)) : ofTerms a (neg l) = -ofTerms a l := by
  induction l with
  | nil => simp [neg]
  | cons p l ih =>
    have h : single a (p.1, -p.2) = -single a p := by
      rw [show -p.2 = (-1) * p.2 by ring, single_smul, neg_one_smul]
    simp only [neg, List.map_cons, ofTerms_cons] at ih ⊢
    rw [ih, h, neg_add]

/-- The scaled terms give the rational multiple. -/
theorem ofTerms_smul (c : ℚ) (l : List (ℕ × ℚ)) : ofTerms a (smul c l) = c • ofTerms a l := by
  induction l with
  | nil => simp [smul]
  | cons p l ih =>
    simp only [smul, List.map_cons, ofTerms_cons] at ih ⊢
    rw [ih, single_smul, smul_add]

private theorem ofTerms_mergeTerms (f : ℕ) (s t : List (ℕ × ℚ)) :
    ofTerms a (mergeTerms f s t) = ofTerms a s + ofTerms a t := by
  induction f generalizing s t with
  | zero => rw [mergeTerms, ofTerms_append]
  | succ f ih =>
    match s, t with
    | [], t => rw [mergeTerms, ofTerms_nil, zero_add]
    | p :: s, [] => rw [mergeTerms, ofTerms_nil, add_zero]
    | (i, x) :: s, (j, y) :: t =>
      rw [mergeTerms]
      split_ifs with h1 h2
      · simp only [ofTerms_cons, ih]
        abel
      · simp only [ofTerms_cons, ih]
        abel
      · have hij : i = j := by omega
        subst hij
        simp only [ofTerms_cons, ih, single_add]
        abel

private theorem sum_mergePairs (f : ℕ) : ∀ L : List (List (ℕ × ℚ)),
    ((mergePairs f L).map (ofTerms a)).sum = (L.map (ofTerms a)).sum
  | s :: t :: r => by
    rw [mergePairs, List.map_cons, List.sum_cons, ofTerms_mergeTerms, sum_mergePairs f r]
    simp [add_assoc]
  | [_] => rfl
  | [] => rfl

private theorem sum_repeat_mergePairs (f k : ℕ) (L : List (List (ℕ × ℚ))) :
    ((Nat.repeat (mergePairs f) k L).map (ofTerms a)).sum = (L.map (ofTerms a)).sum := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.repeat, sum_mergePairs, ih]

private theorem ofTerms_foldr_mergeTerms (f : ℕ) (L : List (List (ℕ × ℚ))) :
    ofTerms a (L.foldr (mergeTerms f) []) = (L.map (ofTerms a)).sum := by
  induction L with
  | nil => rfl
  | cons s L ih => rw [List.foldr_cons, ofTerms_mergeTerms, ih, List.map_cons, List.sum_cons]

/-- Collecting coefficients does not change the element. -/
theorem ofTerms_collect (l : List (ℕ × ℚ)) : ofTerms a (collect l) = ofTerms a l := by
  rw [collect, ofTerms_foldr_mergeTerms, sum_repeat_mergePairs, List.map_map]
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, ofTerms_cons, ← ih]
    simp

/-- Dropping collected zero coefficients does not change the element. -/
theorem ofTerms_normalize (l : List (ℕ × ℚ)) : ofTerms a (normalize l) = ofTerms a l := by
  rw [normalize, ← ofTerms_collect l]
  generalize collect l = c
  induction c with
  | nil => rfl
  | cons p c ih =>
    rw [List.filter_cons]
    split_ifs with h
    · rw [ofTerms_cons, ofTerms_cons, ih]
    · have hp : p.2 = 0 := by simpa using h
      rw [ih, ofTerms_cons, show p = (p.1, 0) from Prod.ext rfl hp, single_zero, zero_add]

private theorem ofTerms_eq_zero_of_all {l : List (ℕ × ℚ)} (h : (l.all fun p => p.2 == 0) = true) :
    ofTerms a l = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [ofTerms_cons, ih h.2, show p = (p.1, 0) from Prod.ext rfl h.1, single_zero, add_zero]

/-- An accepted comparison proves the equation in `MultiQuadModel a`. -/
theorem ofTerms_eq_of_beq {s t : List (ℕ × ℚ)} (h : beq s t = true) : ofTerms a s = ofTerms a t := by
  have h0 := ofTerms_eq_zero_of_all (a := a) h
  rw [ofTerms_collect, ofTerms_append, ofTerms_neg, ← sub_eq_add_neg, sub_eq_zero] at h0
  exact h0

/-- The single term with label `2^i` and coefficient one is the square root of the `i`-th
radicand. -/
theorem ofTerms_root (i : Fin n) : ofTerms a [(2 ^ i.val, 1)] = MultiQuadModel.root a i := by
  rw [ofTerms_cons, ofTerms_nil, add_zero]
  rfl

/-- The single term with label zero is the rational coefficient. -/
theorem ofTerms_rat (x : ℚ) : ofTerms a [(0, x)] = algebraMap ℚ (MultiQuadModel a) x := by
  rw [ofTerms_cons, ofTerms_nil, add_zero, Algebra.algebraMap_eq_smul_one]
  refine StructAlg.ext fun k => ?_
  change (if k.val = 0 then x else 0) =
    x * (if k = (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) then 1 else 0)
  simp only [Fin.ext_iff, mul_ite, mul_one, mul_zero]

/-- An accepted comparison of `x y` with one identifies `y` as the inverse of `x`. -/
theorem ofTerms_eq_inv_of_beq [Fact (MultiQuadModel.checkSquareClasses a = true)]
    {x y : List (ℕ × ℚ)} (h : beq (mul a x y) [(0, 1)] = true) : ofTerms a y = (ofTerms a x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← ofTerms_mul, ofTerms_eq_of_beq h, ofTerms_rat, map_one]

end MultiQuadFast

end OpenTanuki.FieldTheory
