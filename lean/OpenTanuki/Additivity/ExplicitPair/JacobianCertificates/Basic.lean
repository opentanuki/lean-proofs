import OpenTanuki.Tensor.TranscendenceDegree

/-! Rank certificates for Jacobian matrices of generic decompositions at binary points.

Let `J` be the Jacobian matrix of the generic entries with `h` terms in format `m × n × k`,
evaluated at a point `z` with coordinates in `𝔽₂`. Its rows are the positions `(a, b, c)` and its
columns are the factor coordinates. The column of the coordinate `a'` of the first factor of term
`t` is `e_{a'} ⊗ y_t ⊗ z_t`, where `y_t` and `z_t` are the second and third factors of term `t` at
the point, and similarly for the other two factors (`jacobian_eval_inl` and its companions).

A rank certificate selects `ρ` columns of `J` and gives, at each position `p`, a natural number
`C_p` whose bits form column `p` of a matrix `C` with `ρ` rows. If the exclusive or of the numbers
`C_p` over the support of the selected column `i` is `2^i` for every `i`, then `C` times the
selected columns is the identity matrix, so `J` has rank at least `ρ` (`le_rank_jacobian`). The
numbers are stored in a table indexed by the positions, and the exclusive or over the support of
a column is computed by walking the table along the bits of the factors of its term (`colVal`).
The walk stays in the slice of positions that share the fixed coordinate of the column, so one
column costs about one slice of the table, and the kernel evaluates the walk with its built-in
arithmetic on natural numbers. The selected columns are given by codes in a list, and the list is
checked in pieces (`checkFrom_append`). -/

namespace OpenTanuki.Additivity.ExplicitPair.JacobianCertificate

open Finset MvPolynomial Matrix

/-! ### Bits as elements of `𝔽₂` -/

/-- The bit `i` of a natural number `x`, as an element of `𝔽₂`. -/
def bit (x i : ℕ) : ZMod 2 := if x.testBit i then 1 else 0

/-- The bits of an exclusive or are the sums of the bits in `𝔽₂`. -/
theorem bit_xor (x y i : ℕ) : bit (x ^^^ y) i = bit x i + bit y i := by
  unfold bit
  rw [Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide

/-- Every bit of zero is zero. -/
@[simp] theorem bit_zero (i : ℕ) : bit 0 i = 0 := by
  simp [bit]

/-- The bits of `2^j` form the coordinate vector of `j`. -/
theorem bit_two_pow (j i : ℕ) : bit (2 ^ j) i = if i = j then 1 else 0 := by
  unfold bit
  rw [Nat.testBit_two_pow]
  by_cases h : i = j
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- Halving shifts the bits down by one place. -/
theorem bit_div_two (x i : ℕ) : bit (x / 2) i = bit x (i + 1) := by
  simp [bit, Nat.testBit_div_two]

/-- Keeping `v` when the lowest bit of `x` is set multiplies the bits of `v` by that bit. -/
theorem bit_cond (x v l : ℕ) :
    bit (bif Nat.beq (x % 2) 1 then v else 0) l = bit x 0 * bit v l := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · simp [bit, Nat.testBit_zero, h]
  · simp [bit, Nat.testBit_zero, h]

/-! ### Walking a list along the bits of a number -/

/-- The exclusive or of `g (r_a)` over the bits `a < M` of `x` that are set, where `r_a` is the
entry `a` of the list `r`, or `d` beyond its end. It is written with the recursor of `ℕ` so that the
kernel evaluates it directly. -/
noncomputable def walk {α : Type} (d : α) (g : α → ℕ) (M : ℕ) : List α → ℕ → ℕ :=
  Nat.rec (motive := fun _ => List α → ℕ → ℕ) (fun _ _ => 0)
    (fun _ ih r x => (bif Nat.beq (x % 2) 1 then g (r.headD d) else 0) ^^^ ih r.tail (x / 2)) M

/-- A walk of length zero is zero. -/
theorem walk_zero {α : Type} (d : α) (g : α → ℕ) (r : List α) (x : ℕ) : walk d g 0 r x = 0 :=
  rfl

/-- One step of a walk: the head of the list counts when the lowest bit of `x` is set, and the
walk continues with the tail and `⌊x / 2⌋`. -/
theorem walk_succ {α : Type} (d : α) (g : α → ℕ) (M : ℕ) (r : List α) (x : ℕ) :
    walk d g (M + 1) r x =
      (bif Nat.beq (x % 2) 1 then g (r.headD d) else 0) ^^^ walk d g M r.tail (x / 2) :=
  rfl

/-- The bits of a walk are sums over the bits of `x` in `𝔽₂`. -/
theorem bit_walk {α : Type} (d : α) (g : α → ℕ) (M : ℕ) (r : List α) (x l : ℕ) :
    bit (walk d g M r x) l = ∑ a : Fin M, bit x a * bit (g (r.getD a d)) l := by
  induction M generalizing r x with
  | zero => simp [walk_zero]
  | succ M ih =>
    rw [walk_succ, bit_xor, ih, Fin.sum_univ_succ, bit_cond]
    congr 1
    · cases r <;> simp
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [bit_div_two]
      cases r <;> simp

/-! ### The exclusive or over the support of a Jacobian column -/

/-- The entry at `(a, b, c)` of a table given as nested lists, or `0` beyond its ends. -/
def entry (D : List (List (List ℕ))) (a b c : ℕ) : ℕ :=
  ((D.getD a []).getD b []).getD c 0

/-- The exclusive or of the table `D` over the support of the Jacobian column of a factor
coordinate, for a term whose factors are the bit masks `xv`, `yv`, `zv`. For the coordinate `a` of
the first factor the support is the set of positions `(a, b, c)` with bits `b` of `yv` and `c` of
`zv` set, and similarly for the other two factors. -/
noncomputable def colVal (D : List (List (List ℕ))) (m n k : ℕ) (xv yv zv : ℕ) :
    Fin m ⊕ Fin n ⊕ Fin k → ℕ
  | .inl a => walk [] (fun row => walk 0 id k row zv) n (D.getD a []) yv
  | .inr (.inl b) => walk [] (fun blk => walk 0 id k (blk.getD b []) zv) m D xv
  | .inr (.inr c) => walk [] (fun blk => walk [] (fun row => row.getD c 0) n blk yv) m D xv

variable {m n k h : ℕ}

/-- The bits of the exclusive or over the support of the column of the coordinate `a` of the first
factor: the positions `(a, b, c)` are weighted by the bits `b` of `yv` and `c` of `zv`. -/
theorem bit_colVal_inl (D : List (List (List ℕ))) (xv yv zv : ℕ) (a : Fin m) (l : ℕ) :
    bit (colVal D m n k xv yv zv (.inl a)) l =
      ∑ b : Fin n, ∑ c : Fin k, bit yv b * bit zv c * bit (entry D a b c) l := by
  simp only [colVal, bit_walk, id, Finset.mul_sum, entry, mul_assoc]

/-- The bits of the exclusive or over the support of the column of the coordinate `b` of the
second factor: the positions `(a, b, c)` are weighted by the bits `a` of `xv` and `c` of `zv`. -/
theorem bit_colVal_inr_inl (D : List (List (List ℕ))) (xv yv zv : ℕ) (b : Fin n) (l : ℕ) :
    bit (colVal D m n k xv yv zv (.inr (.inl b))) l =
      ∑ a : Fin m, ∑ c : Fin k, bit xv a * bit zv c * bit (entry D a b c) l := by
  simp only [colVal, bit_walk, id, Finset.mul_sum, entry, mul_assoc]

/-- The bits of the exclusive or over the support of the column of the coordinate `c` of the third
factor: the positions `(a, b, c)` are weighted by the bits `a` of `xv` and `b` of `yv`. -/
theorem bit_colVal_inr_inr (D : List (List (List ℕ))) (xv yv zv : ℕ) (c : Fin k) (l : ℕ) :
    bit (colVal D m n k xv yv zv (.inr (.inr c))) l =
      ∑ a : Fin m, ∑ b : Fin n, bit xv a * bit yv b * bit (entry D a b c) l := by
  simp only [colVal, bit_walk, Finset.mul_sum, entry, mul_assoc]

/-! ### The evaluated Jacobian matrix -/

section Jacobian

variable {S : Type*} [CommRing S]

/-- The column of the Jacobian matrix of the generic entries, evaluated at `z`, for the coordinate
`i` of the first factor of term `t`. -/
theorem jacobian_eval_inl (z : FactorCoord m n k h → S) (p : Fin m × Fin n × Fin k) (t : Fin h)
    (i : Fin m) :
    ((jacobianMatrix (genericEntries S m n k h)).map (eval z)) p (t, .inl i) =
      if i = p.1 then z (t, .inr (.inl p.2.1)) * z (t, .inr (.inr p.2.2)) else 0 := by
  simp [jacobianMatrix_apply, pderiv_genericEntries_inl, apply_ite (eval z)]

/-- The column of the evaluated Jacobian matrix for the coordinate `j` of the second factor of
term `t`. -/
theorem jacobian_eval_inr_inl (z : FactorCoord m n k h → S) (p : Fin m × Fin n × Fin k)
    (t : Fin h) (j : Fin n) :
    ((jacobianMatrix (genericEntries S m n k h)).map (eval z)) p (t, .inr (.inl j)) =
      if j = p.2.1 then z (t, .inl p.1) * z (t, .inr (.inr p.2.2)) else 0 := by
  simp [jacobianMatrix_apply, pderiv_genericEntries_inr_inl, apply_ite (eval z)]

/-- The column of the evaluated Jacobian matrix for the coordinate `o` of the third factor of
term `t`. -/
theorem jacobian_eval_inr_inr (z : FactorCoord m n k h → S) (p : Fin m × Fin n × Fin k)
    (t : Fin h) (o : Fin k) :
    ((jacobianMatrix (genericEntries S m n k h)).map (eval z)) p (t, .inr (.inr o)) =
      if o = p.2.2 then z (t, .inl p.1) * z (t, .inr (.inl p.2.1)) else 0 := by
  simp [jacobianMatrix_apply, pderiv_genericEntries_inr_inr, apply_ite (eval z)]

end Jacobian

/-- The binary point whose factor coordinates are the bits of the masks `xv t`, `yv t`, `zv t` of
the terms `t`. -/
def binaryPoint (xv yv zv : ℕ → ℕ) : FactorCoord m n k h → ZMod 2
  | (t, .inl i) => bit (xv t) i
  | (t, .inr (.inl j)) => bit (yv t) j
  | (t, .inr (.inr o)) => bit (zv t) o

/-- At a binary point, the product of a row of the table with a column of the evaluated Jacobian
matrix is a bit of the exclusive or of the table over the support of that column. -/
theorem sum_bit_mul_jacobian (D : List (List (List ℕ))) (xv yv zv : ℕ → ℕ)
    (q : FactorCoord m n k h) (l : ℕ) :
    ∑ p : Fin m × Fin n × Fin k, bit (entry D p.1 p.2.1 p.2.2) l *
        ((jacobianMatrix (genericEntries (ZMod 2) m n k h)).map (eval (binaryPoint xv yv zv))) p q =
      bit (colVal D m n k (xv q.1) (yv q.1) (zv q.1) q.2) l := by
  obtain ⟨t, s⟩ := q
  rcases s with a | b | c
  · simp only [jacobian_eval_inl, bit_colVal_inl, binaryPoint, Fintype.sum_prod_type, mul_ite,
      mul_zero]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      ring
    · intro a' _ ha'
      simp [Ne.symm ha']
    · simp
  · simp only [jacobian_eval_inr_inl, bit_colVal_inr_inl, binaryPoint, Fintype.sum_prod_type,
      mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    · intro b' _ hb'
      simp [Ne.symm hb']
    · simp
  · simp only [jacobian_eval_inr_inr, bit_colVal_inr_inr, binaryPoint, Fintype.sum_prod_type,
      mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single c]
    · simp only [↓reduceIte]
      ring
    · intro c' _ hc'
      simp [Ne.symm hc']
    · simp

/-! ### Codes of factor coordinates and the check -/

/-- The factor coordinate with code `q`: the term is `⌊q / (m + n + k)⌋` and `j = q mod (m + n + k)`
selects the coordinate `j`, `j - m`, or `j - m - n` of the first, the second, or the third factor,
with indices reduced modulo the sizes. -/
def decode (m n k h : ℕ) [NeZero m] [NeZero n] [NeZero k] [NeZero h] (q : ℕ) :
    FactorCoord m n k h :=
  (Fin.ofNat h (q / (m + n + k)),
    if q % (m + n + k) < m then .inl (Fin.ofNat m (q % (m + n + k)))
    else if q % (m + n + k) < m + n then .inr (.inl (Fin.ofNat n (q % (m + n + k) - m)))
    else .inr (.inr (Fin.ofNat k (q % (m + n + k) - m - n))))

/-- The exclusive or of the table over the support of the Jacobian column with code `q`, at the
binary point with masks `xv`, `yv`, `zv`. -/
noncomputable def colValCode (D : List (List (List ℕ))) (m n k h : ℕ) [NeZero m] [NeZero n]
    [NeZero k] [NeZero h] (xv yv zv : ℕ → ℕ) (q : ℕ) : ℕ :=
  colVal D m n k (xv (decode m n k h q).1) (yv (decode m n k h q).1) (zv (decode m n k h q).1)
    (decode m n k h q).2

/-- `checkFrom f l s` tests that `f` maps the entry `i` of `l` to `2^(s + i)` for every `i`. It is
written with the recursor of lists so that the kernel evaluates it directly. -/
noncomputable def checkFrom (f : ℕ → ℕ) : List ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun q _ ih s => Nat.beq (f q) (2 ^ s) && ih (s + 1))

/-- The check of the empty list passes. -/
theorem checkFrom_nil (f : ℕ → ℕ) (s : ℕ) : checkFrom f [] s = true :=
  rfl

/-- The check of a list with head `q` tests `f q = 2^s` and checks the tail from `s + 1`. -/
theorem checkFrom_cons (f : ℕ → ℕ) (q : ℕ) (l : List ℕ) (s : ℕ) :
    checkFrom f (q :: l) s = (Nat.beq (f q) (2 ^ s) && checkFrom f l (s + 1)) :=
  rfl

/-- A check of a concatenation is the check of its first part followed by the check of its second
part, shifted by the length of the first. -/
theorem checkFrom_append (f : ℕ → ℕ) (l₁ l₂ : List ℕ) (s : ℕ) :
    checkFrom f (l₁ ++ l₂) s = (checkFrom f l₁ s && checkFrom f l₂ (s + l₁.length)) := by
  induction l₁ generalizing s with
  | nil => simp [checkFrom_nil]
  | cons q l ih =>
    rw [List.cons_append, checkFrom_cons, checkFrom_cons, ih, Bool.and_assoc, List.length_cons,
      Nat.add_assoc, Nat.add_comm 1]

/-- A passing check gives `f l_i = 2^(s + i)` for every entry `l_i` of the list. -/
theorem eq_two_pow_of_checkFrom {f : ℕ → ℕ} {l : List ℕ} {s : ℕ} (hl : checkFrom f l s = true)
    (i : ℕ) (hi : i < l.length) : f l[i] = 2 ^ (s + i) := by
  induction l generalizing s i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons q l ih =>
    rw [checkFrom_cons, Bool.and_eq_true, Nat.beq_eq] at hl
    cases i with
    | zero => simpa using hl.1
    | succ i =>
      rw [List.getElem_cons_succ, ih hl.2 i (by simpa using hi)]
      congr 1
      omega

/-! ### Rank bounds from a passing check -/

/-- A left inverse of selected columns bounds the rank: if `C` times the columns of `A` selected
by `c` is the identity matrix of size `ρ`, then `A` has rank at least `ρ`. -/
theorem le_rank_of_mul_submatrix_eq_one {K ι κ : Type*} [CommRing K] [StrongRankCondition K]
    [Fintype ι] [Fintype κ]
    {ρ : ℕ} (A : Matrix ι κ K) (c : Fin ρ → κ) (C : Matrix (Fin ρ) ι K)
    (hC : C * A.submatrix id c = 1) : ρ ≤ A.rank := by
  calc ρ = (C * A.submatrix id c).rank := by rw [hC, rank_one, Fintype.card_fin]
    _ ≤ (A.submatrix id c).rank := rank_mul_le_right _ _
    _ ≤ A.rank := rank_submatrix_le _ _ _

/-- The rank certificate. Let `z` be the binary point with masks `xv`, `yv`, `zv`, let `D` be a
table of natural numbers indexed by the positions, and let `sel` be a list of `ρ` codes of factor
coordinates. If for every `i < ρ` the exclusive or of `D` over the support of the Jacobian column
with code `sel_i` is `2^i`, then the Jacobian matrix of the generic entries with `h` terms in format
`m × n × k`, evaluated at `z`, has rank at least `ρ` over `𝔽₂`. -/
theorem le_rank_jacobian [NeZero m] [NeZero n] [NeZero k] [NeZero h] (xv yv zv : ℕ → ℕ)
    (D : List (List (List ℕ))) (sel : List ℕ) {ρ : ℕ} (hlen : sel.length = ρ)
    (hcheck : checkFrom (colValCode D m n k h xv yv zv) sel 0 = true) :
    ρ ≤ ((jacobianMatrix (genericEntries (ZMod 2) m n k h)).map
      (eval (binaryPoint xv yv zv))).rank := by
  subst hlen
  refine le_rank_of_mul_submatrix_eq_one _ (fun i => decode m n k h sel[i])
    (Matrix.of fun (l : Fin sel.length) (p : Fin m × Fin n × Fin k) =>
      bit (entry D p.1 p.2.1 p.2.2) l) ?_
  ext l i
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Matrix.submatrix_apply, id]
  rw [sum_bit_mul_jacobian, Matrix.one_apply]
  have hi := eq_two_pow_of_checkFrom hcheck i i.isLt
  rw [zero_add] at hi
  unfold colValCode at hi
  simp only [Fin.getElem_fin]
  rw [hi, bit_two_pow]
  simp only [Fin.val_inj]

end OpenTanuki.Additivity.ExplicitPair.JacobianCertificate
