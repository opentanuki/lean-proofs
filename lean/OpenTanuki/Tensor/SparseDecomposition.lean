import OpenTanuki.Tensor.Rank
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.List.OfFn

/-! A checker for decompositions specified by sparse factors. The checker accumulates the
coefficients of a sum of pure tensors in slices indexed by the first mode. A successful check
gives a `Decomposition` of the target tensor over the coefficient ring. -/

namespace OpenTanuki

namespace SparseDecomposition

variable {ι α R : Type*} {m n k : ℕ}

/-- A pure tensor specified by lists of entries for its three factors. -/
structure Term (m n k : ℕ) (R : Type*) where
  a : List (Fin m × R)
  b : List (Fin n × R)
  c : List (Fin k × R)

/-- A list of entries of a tensor with the first index fixed. -/
abbrev Slice (n k : ℕ) (R : Type*) := List ((Fin n × Fin k) × R)

/-- The coefficient at an index is the sum of the entries listed at that index. -/
def coefficient [AddMonoid R] [DecidableEq ι] (entries : List (ι × R)) (i : ι) : R :=
  (entries.map fun e => if e.1 = i then e.2 else 0).sum

/-- Interpret a family of slices as a coordinate tensor. -/
def toTensor [AddMonoid R] (target : Fin m → Slice n k R) : Tensor m n k R :=
  fun i j o => coefficient (target i) (j, o)

variable [CommRing R]

private theorem coefficient_append [DecidableEq ι] (xs ys : List (ι × R)) (i : ι) :
    coefficient (xs ++ ys) i = coefficient xs i + coefficient ys i := by
  simp only [coefficient, List.map_append, List.sum_append]

private theorem coefficient_cons [DecidableEq ι] (x : ι × R) (xs : List (ι × R)) (i : ι) :
    coefficient (x :: xs) i = (if x.1 = i then x.2 else 0) + coefficient xs i := rfl

private theorem coefficient_filter [DecidableEq ι] (p : ι → Bool) (xs : List (ι × R)) (i : ι) :
    coefficient (xs.filter fun e => p e.1) i = if p i then coefficient xs i else 0 := by
  induction xs with
  | nil => simp [coefficient]
  | cons x xs ih =>
    by_cases hxi : x.1 = i
    · cases h : p i <;> simp [coefficient_cons, hxi, h, ih]
    · cases h : p x.1 <;> simp [coefficient_cons, hxi, h, ih]

private theorem coefficient_flatMap [DecidableEq ι] (xs : List α) (f : α → List (ι × R)) (i : ι) :
    coefficient (xs.flatMap f) i = (xs.map fun x => coefficient (f x) i).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, coefficient_append, List.map_cons, List.sum_cons, ih]

private theorem coefficient_neg [DecidableEq ι] (xs : List (ι × R)) (i : ι) :
    coefficient (xs.map fun x => (x.1, -x.2)) i = -coefficient xs i := by
  induction xs with
  | nil => simp [coefficient]
  | cons x xs ih =>
    change (if x.1 = i then -x.2 else 0) + coefficient (xs.map _) i =
      -((if x.1 = i then x.2 else 0) + coefficient xs i)
    rw [ih, neg_add]
    split_ifs <;> simp

private theorem coefficient_term_output (b : Fin n × R) (c : List (Fin k × R))
    (a : R) (j : Fin n) (o : Fin k) :
    coefficient (c.map fun x => ((b.1, x.1), a * b.2 * x.2)) (j, o) =
      (a * (if b.1 = j then b.2 else 0)) * coefficient c o := by
  simp only [coefficient, List.map_map, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, Prod.mk.injEq]
  by_cases hj : b.1 = j <;> simp [hj, mul_ite]

variable [DecidableEq R]

private def termSlice (t : Term m n k R) (i : Fin m) : Slice n k R :=
  let a := coefficient t.a i
  if a = 0 then [] else
    t.b.flatMap fun b => t.c.map fun c => ((b.1, c.1), a * b.2 * c.2)

private theorem coefficient_termSlice (t : Term m n k R) (i : Fin m) (j : Fin n) (o : Fin k) :
    coefficient (termSlice t i) (j, o) = coefficient t.a i * coefficient t.b j * coefficient t.c o := by
  by_cases h : coefficient t.a i = 0
  · rw [termSlice, ite_eq_left h, h, zero_mul, zero_mul]
    rfl
  · simp only [termSlice, ite_eq_right h, coefficient_flatMap, coefficient_term_output,
      List.sum_map_mul_right, List.sum_map_mul_left]
    rfl

private theorem coefficient_terms (terms : List (Term m n k R)) (i : Fin m) (j : Fin n) (o : Fin k) :
    coefficient (terms.flatMap fun t => termSlice t i) (j, o) =
      ∑ t : Fin terms.length, coefficient terms[t].a i * coefficient terms[t].b j *
        coefficient terms[t].c o := by
  rw [coefficient_flatMap, ← List.sum_ofFn]
  simp only [coefficient_termSlice]
  exact congrArg List.sum (List.ofFn_getElem_eq_map terms fun t =>
    coefficient t.a i * coefficient t.b j * coefficient t.c o).symm

/-- Check the sum at each key by splitting its range into intervals of length one. -/
private def checkRange (index : ι → ℕ) (lo depth : ℕ) (entries : List (ι × R)) : Bool :=
  match depth, entries with
  | 0, _ => decide ((entries.map Prod.snd).sum = 0)
  | _ + 1, [] => true
  | d + 1, e :: es =>
    let mid := lo + 2 ^ d
    let (lower, upper) := (e :: es).partition fun x => decide (index x.1 < mid)
    checkRange index lo d lower && checkRange index mid d upper
termination_by structural depth

private theorem checkRange_nil (index : ι → ℕ) (lo d : ℕ) :
    checkRange index lo d ([] : List (ι × R)) = true := by
  cases d <;> simp [checkRange]

private theorem checkRange_succ (index : ι → ℕ) (lo d : ℕ) (xs : List (ι × R)) :
    checkRange index lo (d + 1) xs =
      let mid := lo + 2 ^ d
      let (lower, upper) := xs.partition fun e => decide (index e.1 < mid)
      checkRange index lo d lower && checkRange index mid d upper := by
  cases xs with
  | nil =>
    change true = (checkRange index lo d [] && checkRange index (lo + 2 ^ d) d [])
    simp [checkRange_nil]
  | cons e es => rfl

private theorem checkRange_eq_true_iff [DecidableEq ι] (index : ι → ℕ) (hinj : Function.Injective index)
    (lo d : ℕ) (xs : List (ι × R)) (hkeys : ∀ e ∈ xs, lo ≤ index e.1 ∧ index e.1 < lo + 2 ^ d) :
    checkRange index lo d xs = true ↔ ∀ i, coefficient xs i = 0 := by
  induction d generalizing lo xs with
  | zero =>
    cases xs with
    | nil => simp [checkRange_nil, coefficient]
    | cons x xs =>
      have hsame (e : ι × R) (he : e ∈ x :: xs) : e.1 = x.1 := by
        have h₁ := hkeys e he
        have h₂ := hkeys x List.mem_cons_self
        simp only [pow_zero] at h₁ h₂
        exact hinj (by omega)
      have hsum : coefficient (x :: xs) x.1 = ((x :: xs).map Prod.snd).sum := by
        unfold coefficient
        exact congrArg List.sum (List.map_congr_left fun e he => ite_eq_left (hsame e he))
      simp only [checkRange, decide_eq_true_eq, ← hsum]
      refine ⟨fun h i => ?_, fun h => h x.1⟩
      by_cases hi : i = x.1
      · simpa only [hi] using h
      · have he : (x :: xs).map (fun e => if e.1 = i then e.2 else 0) = (x :: xs).map (fun _ => 0) :=
          List.map_congr_left fun e he => ite_eq_right (fun h => hi (h.symm.trans (hsame e he)))
        simp [coefficient, he]
  | succ d ih =>
    let mid := lo + 2 ^ d
    let p (i : ι) : Bool := decide (index i < mid)
    let lower := xs.filter fun e => p e.1
    let upper := xs.filter fun e => !p e.1
    have hlower (e : ι × R) (he : e ∈ lower) : lo ≤ index e.1 ∧ index e.1 < lo + 2 ^ d := by
      obtain ⟨hmem, h⟩ := List.mem_filter.mp he
      exact ⟨(hkeys e hmem).1, of_decide_eq_true h⟩
    have hupper (e : ι × R) (he : e ∈ upper) : mid ≤ index e.1 ∧ index e.1 < mid + 2 ^ d := by
      obtain ⟨hmem, h⟩ := List.mem_filter.mp he
      have hlt := (hkeys e hmem).2
      simp only [Nat.pow_succ] at hlt
      have hge : mid ≤ index e.1 := by simpa [p] using h
      exact ⟨hge, by dsimp [mid]; omega⟩
    have hsplit : checkRange index lo (d + 1) xs =
        (checkRange index lo d lower && checkRange index mid d upper) := by
      simp only [checkRange_succ, List.partition_eq_filter_filter, lower, upper, p, mid, Function.comp_def]
    rw [hsplit, Bool.and_eq_true, ih _ _ hlower, ih _ _ hupper]
    simp only [lower, upper, coefficient_filter p, coefficient_filter (fun i => !p i)]
    constructor
    · rintro ⟨hl, hu⟩ i
      cases h : p i
      · simpa [h] using hu i
      · simpa [h] using hl i
    · intro h
      simp [h]

/-- Check the coefficients of a decomposition at one first-mode index. -/
def checkSlice (terms : List (Term m n k R)) (i : Fin m) (target : Slice n k R) : Bool :=
  let entries := (target.map fun e => (e.1, -e.2)) ++ terms.flatMap (fun t => termSlice t i)
  checkRange (fun jo => (finProdFinEquiv jo).val) 0 ((n * k).log2 + 1) entries

/-- A slice passes exactly when all its coefficients agree with the sum of the terms. -/
theorem checkSlice_eq_true_iff (terms : List (Term m n k R)) (i : Fin m) (target : Slice n k R) :
    checkSlice terms i target = true ↔ ∀ j o, coefficient target (j, o) =
      ∑ t : Fin terms.length, coefficient terms[t].a i * coefficient terms[t].b j *
        coefficient terms[t].c o := by
  rw [checkSlice, checkRange_eq_true_iff]
  rotate_left
  · exact Fin.val_injective.comp finProdFinEquiv.injective
  · intro e _
    refine ⟨Nat.zero_le _, ?_⟩
    simpa only [Nat.zero_add] using (finProdFinEquiv e.1).isLt.trans Nat.lt_log2_self
  simp only [coefficient_append, coefficient_neg, neg_add_eq_sub, sub_eq_zero]
  constructor
  · intro h j o
    rw [← coefficient_terms]
    exact (h (j, o)).symm
  · rintro h ⟨j, o⟩
    rw [coefficient_terms]
    exact (h j o).symm

/-- Check a sparse decomposition against a target specified by its slices. -/
def check (terms : List (Term m n k R)) (target : Fin m → Slice n k R) : Bool :=
  (List.finRange m).all fun i => checkSlice terms i (target i)

/-- A tensor passes the check exactly when all its slices pass. -/
theorem check_eq_true_iff (terms : List (Term m n k R)) (target : Fin m → Slice n k R) :
    check terms target = true ↔ ∀ i, checkSlice terms i (target i) = true := by
  simp only [check, List.all_eq_true, List.mem_finRange, forall_const]

/-- A family of successful slice checks gives a decomposition of the target tensor. -/
def ofCheckedSlices (terms : List (Term m n k R)) (target : Fin m → Slice n k R)
    (h : ∀ i, checkSlice terms i (target i) = true) : Decomposition (toTensor target) terms.length where
  a t i := coefficient terms[t].a i
  b t j := coefficient terms[t].b j
  c t o := coefficient terms[t].c o
  coefficients i := (checkSlice_eq_true_iff terms i (target i)).mp (h i)

/-- A successful sparse check gives a decomposition of the target tensor. -/
def ofCheck (terms : List (Term m n k R)) (target : Fin m → Slice n k R)
    (h : check terms target = true) : Decomposition (toTensor target) terms.length :=
  ofCheckedSlices terms target ((check_eq_true_iff terms target).mp h)

end SparseDecomposition

end OpenTanuki
