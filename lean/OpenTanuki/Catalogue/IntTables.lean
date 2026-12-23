import OpenTanuki.Catalogue.Schoolbook

/-! Bilinear maps whose coefficients are images of integers. Selected outputs that each have a
monomial with integer coefficient `±1` absent from the other selected outputs bound the number
of products and of operations from below over every field. The file also defines the
multiplication tables of the null-filiform Leibniz algebras and of the Jordan spin factors, and
the bracket of `sl_n`. -/

namespace OpenTanuki

namespace Tensor

open StraightLine

variable {m n k : ℕ}

/-- The entry of an integer tensor at natural-number indices, and zero outside its format. -/
def entryNat (T : Tensor m n k ℤ) (i j o : ℕ) : ℤ :=
  if h : i < m ∧ j < n ∧ o < k then T ⟨i, h.1⟩ ⟨j, h.2.1⟩ ⟨o, h.2.2⟩ else 0

theorem entryNat_eq (T : Tensor m n k ℤ) (i : Fin m) (j : Fin n) (o : Fin k) :
    T.entryNat i j o = T i j o := by
  simp only [entryNat, i.isLt, j.isLt, o.isLt, and_self, dite_true, Fin.eta]

/-- Over every field, a bilinear map with integer coefficients needs at least `d` products when
`d` outputs `s a` have monomials `(i a, j a)` whose coefficient is `±1` in output `s a` and zero
in the other selected outputs. -/
theorem le_multiplicativeComplexity_of_intWitnesses (F : Type*) [Field F]
    (Tz : Tensor m n k ℤ) (T : Tensor m n k F) (hT : ∀ i j o, T i j o = (Tz i j o : F))
    {d : ℕ} (s i j : Fin d → ℕ) (hz : ∀ a b, a ≠ b → Tz.entryNat (i a) (j a) (s b) = 0)
    (hu : ∀ a, Tz.entryNat (i a) (j a) (s a) = 1 ∨ Tz.entryNat (i a) (j a) (s a) = -1) :
    d ≤ multiplicativeComplexity T.bilinearPolynomial := by
  have hr (a : Fin d) : i a < m ∧ j a < n ∧ s a < k := by
    by_contra h
    have h' := hu a
    simp only [entryNat, h, dite_false] at h'
    omega
  let i' (a : Fin d) : Fin m := ⟨i a, (hr a).1⟩
  let j' (a : Fin d) : Fin n := ⟨j a, (hr a).2.1⟩
  let s' (a : Fin d) : Fin k := ⟨s a, (hr a).2.2⟩
  have he (a b : Fin d) : T (i' a) (j' a) (s' b) = ((Tz.entryNat (i a) (j a) (s b) : ℤ) : F) := by
    rw [hT, ← entryNat_eq Tz]
  refine le_multiplicativeComplexity_of_linearIndependent _ s'
    (linearIndependent_bilinearPolynomial _ s' i' j' (fun a b hab => ?_) fun a => ?_)
  · rw [he, hz a b hab, Int.cast_zero]
  · rw [he]
    rcases hu a with h | h <;> rw [h] <;> simp

/-- Over every field, a bilinear map with integer coefficients needs at least `d` operations
under the conditions of `le_multiplicativeComplexity_of_intWitnesses`. -/
theorem le_totalComplexity_of_intWitnesses (F : Type*) [Field F]
    (Tz : Tensor m n k ℤ) (T : Tensor m n k F) (hT : ∀ i j o, T i j o = (Tz i j o : F))
    {d : ℕ} (s i j : Fin d → ℕ) (hz : ∀ a b, a ≠ b → Tz.entryNat (i a) (j a) (s b) = 0)
    (hu : ∀ a, Tz.entryNat (i a) (j a) (s a) = 1 ∨ Tz.entryNat (i a) (j a) (s a) = -1) :
    d ≤ totalComplexity T.bilinearPolynomial :=
  (le_multiplicativeComplexity_of_intWitnesses F Tz T hT s i j hz hu).trans
    T.multiplicativeComplexity_le_totalComplexity

/-- The multiplication of the null-filiform Leibniz algebra `NF_n` in the basis `e_1, …, e_n`,
whose only nonzero products of basis vectors are `e_i e_1 = e_{i+1}`. -/
def nullFiliform (R : Type*) [CommRing R] (n : ℕ) : Tensor n n n R := fun i j o =>
  if (j : ℕ) = 0 ∧ (o : ℕ) = i + 1 then 1 else 0

theorem nullFiliform_eq_cast (R : Type*) [CommRing R] (n : ℕ) (i j o) :
    nullFiliform R n i j o = (nullFiliform ℤ n i j o : R) := by
  simp only [nullFiliform, apply_ite (Int.cast : ℤ → R), Int.cast_one, Int.cast_zero]

theorem nullFiliform_zero_or_one (n : ℕ) (i j o) :
    nullFiliform ℤ n i j o = 0 ∨ nullFiliform ℤ n i j o = 1 := by
  simp only [nullFiliform]
  split_ifs <;> simp

/-- The multiplication of the Jordan spin factor `F ⊕ F^m` in the basis `(1, 0), (0, e_1), …,
(0, e_m)`, with `(a, u) ∘ (b, v) = (ab + u · v, av + bu)`. -/
def spinFactor (R : Type*) [CommRing R] (m : ℕ) : Tensor (m + 1) (m + 1) (m + 1) R :=
  fun i j o =>
    if (o : ℕ) = 0 then (if i = j then 1 else 0)
    else if ((i : ℕ) = 0 ∧ j = o) ∨ ((j : ℕ) = 0 ∧ i = o) then 1 else 0

theorem spinFactor_eq_cast (R : Type*) [CommRing R] (m : ℕ) (i j o) :
    spinFactor R m i j o = (spinFactor ℤ m i j o : R) := by
  simp only [spinFactor, apply_ite (Int.cast : ℤ → R), Int.cast_one, Int.cast_zero]

theorem spinFactor_zero_or_one (m : ℕ) (i j o) :
    spinFactor ℤ m i j o = 0 ∨ spinFactor ℤ m i j o = 1 := by
  simp only [spinFactor]
  split_ifs <;> simp

/-- The off-diagonal positions of an `n × n` matrix in lexicographic order. -/
def offDiagonalPositions (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => ((List.finRange n).filter fun j => i ≠ j).map fun j => (i, j)

/-- The `k`-th basis matrix of `sl_n`: the off-diagonal matrix units in lexicographic order,
followed by the differences `E_ii - E_{i+1,i+1}`. -/
def slBasis (n k : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun a b =>
  if h : k < (offDiagonalPositions n).length then
    if a = (offDiagonalPositions n)[k].1 ∧ b = (offDiagonalPositions n)[k].2 then 1 else 0
  else if a = b then
    if (a : ℕ) = k - (offDiagonalPositions n).length then 1
    else if (a : ℕ) = k - (offDiagonalPositions n).length + 1 then -1 else 0
  else 0

/-- The `k`-th coordinate of a trace-zero matrix in the basis `slBasis`: an off-diagonal entry,
or the sum of the first diagonal entries. -/
def slCoord (n k : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  if h : k < (offDiagonalPositions n).length then
    M (offDiagonalPositions n)[k].1 (offDiagonalPositions n)[k].2
  else ∑ a : Fin n, if (a : ℕ) ≤ k - (offDiagonalPositions n).length then M a a else 0

/-- The Lie bracket `[X, Y] = XY - YX` of `sl_n` in the basis `slBasis`. -/
def slBracket (R : Type*) [CommRing R] (n : ℕ) : Tensor (n * n - 1) (n * n - 1) (n * n - 1) R :=
  fun x y o => (slCoord n o (slBasis n x * slBasis n y - slBasis n y * slBasis n x) : R)

theorem slBracket_eq_cast (R : Type*) [CommRing R] (n : ℕ) (i j o) :
    slBracket R n i j o = (slBracket ℤ n i j o : R) := by
  simp only [slBracket, Int.cast_id]

end Tensor

end OpenTanuki
