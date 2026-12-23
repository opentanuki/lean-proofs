import OpenTanuki.Catalogue.BilinearCounts

/-! Products of structured matrices given by their independent entries. A coordinate at a
position `(i, j)` contributes one to the entry at `(i, j)` and a fixed sign `σ` to the entry at
the transposed position, so that `σ = 0` gives triangular or dense matrices, `σ = 1` symmetric
matrices, and `σ = -1` skew-symmetric ones. The coordinates of each factor are listed in
row-major order, and the product is given by all its entries in row-major order. Over a field, a
set of outputs that each have a monomial with coefficient `±1` absent from the other outputs of
the set bounds the number of operations from below. -/

namespace OpenTanuki

open Finset

namespace Structured

/-- The positions `(i, j)` of an `n × p` matrix in row-major order. -/
def densePositions (n p : ℕ) : List (Fin n × Fin p) :=
  (List.finRange n).flatMap fun i => (List.finRange p).map fun j => (i, j)

/-- The positions `(i, j)` with `i ≤ j` of an `n × n` matrix in row-major order. -/
def upperPositions (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => ((List.finRange n).filter fun j => i ≤ j).map fun j => (i, j)

/-- The positions `(i, j)` with `i < j` of an `n × n` matrix in row-major order. -/
def strictUpperPositions (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => ((List.finRange n).filter fun j => i < j).map fun j => (i, j)

/-- The positions `(i, j)` with `j ≤ i` of an `n × n` matrix in row-major order. -/
def lowerPositions (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => ((List.finRange n).filter fun j => j ≤ i).map fun j => (i, j)

/-- The matrix of the coordinate at position `ij`: one at `ij` and `σ` at the transposed
position, if that position differs from `ij`. -/
def coordMatrix (R : Type*) [CommRing R] {n q : ℕ} (σ : ℤ) (ij : Fin n × Fin q) :
    Matrix (Fin n) (Fin q) R := fun a b =>
  if a = ij.1 ∧ b = ij.2 then 1 else if (a : ℕ) = ij.2 ∧ (b : ℕ) = ij.1 then (σ : R) else 0

/-- The tensor of the product of an `n × q` matrix with coordinates at the positions `P` and
signs `σ` and a `q × p` matrix with coordinates at the positions `Q` and signs `τ`, with the
outputs at the positions `O`. -/
def productTensor (R : Type*) [CommRing R] {n q p : ℕ} (P : List (Fin n × Fin q)) (σ : ℤ)
    (Q : List (Fin q × Fin p)) (τ : ℤ) (O : List (Fin n × Fin p)) :
    Tensor P.length Q.length O.length R := fun k l o =>
  (coordMatrix R σ P[k] * coordMatrix R τ Q[l]) O[o].1 O[o].2

theorem productTensor_apply_eq_cast (R : Type*) [CommRing R] {n q p : ℕ}
    (P : List (Fin n × Fin q)) (σ : ℤ) (Q : List (Fin q × Fin p)) (τ : ℤ)
    (O : List (Fin n × Fin p)) (k l o) :
    productTensor R P σ Q τ O k l o = ((productTensor ℤ P σ Q τ O k l o : ℤ) : R) := by
  simp only [productTensor, coordMatrix, Matrix.mul_apply, Int.cast_sum, Int.cast_mul,
    apply_ite (Int.cast : ℤ → R), Int.cast_one, Int.cast_zero, Int.cast_id]

/-- The entry of the integer product tensor at natural-number indices, and zero outside its
format. -/
def productEntry {n q p : ℕ} (P : List (Fin n × Fin q)) (σ : ℤ) (Q : List (Fin q × Fin p))
    (τ : ℤ) (O : List (Fin n × Fin p)) (k l o : ℕ) : ℤ :=
  if h : k < P.length ∧ l < Q.length ∧ o < O.length then
    productTensor ℤ P σ Q τ O ⟨k, h.1⟩ ⟨l, h.2.1⟩ ⟨o, h.2.2⟩
  else 0

theorem productEntry_eq {n q p : ℕ} (P : List (Fin n × Fin q)) (σ : ℤ)
    (Q : List (Fin q × Fin p)) (τ : ℤ) (O : List (Fin n × Fin p)) (k : Fin P.length)
    (l : Fin Q.length) (o : Fin O.length) :
    productEntry P σ Q τ O k l o = productTensor ℤ P σ Q τ O k l o := by
  simp only [productEntry, k.isLt, l.isLt, o.isLt, and_self, dite_true, Fin.eta]

/-- Over every field, a product of structured matrices needs at least `d` operations when `d`
outputs `s a` have monomials `(i a, j a)` whose integer coefficient is `±1` in output `s a` and
zero in the other selected outputs. -/
theorem le_totalComplexity_productTensor (F : Type*) [Field F] {n q p : ℕ}
    (P : List (Fin n × Fin q)) (σ : ℤ) (Q : List (Fin q × Fin p)) (τ : ℤ)
    (O : List (Fin n × Fin p)) {d : ℕ} (s i j : Fin d → ℕ)
    (hz : ∀ a b, a ≠ b → productEntry P σ Q τ O (i a) (j a) (s b) = 0)
    (hu : ∀ a, productEntry P σ Q τ O (i a) (j a) (s a) = 1 ∨
      productEntry P σ Q τ O (i a) (j a) (s a) = -1) :
    d ≤ StraightLine.totalComplexity (productTensor F P σ Q τ O).bilinearPolynomial := by
  have hr (a : Fin d) : i a < P.length ∧ j a < Q.length ∧ s a < O.length := by
    by_contra h
    have h' := hu a
    simp only [productEntry, h, dite_false] at h'
    omega
  let i' (a : Fin d) : Fin P.length := ⟨i a, (hr a).1⟩
  let j' (a : Fin d) : Fin Q.length := ⟨j a, (hr a).2.1⟩
  let s' (a : Fin d) : Fin O.length := ⟨s a, (hr a).2.2⟩
  have he (a b : Fin d) : productTensor F P σ Q τ O (i' a) (j' a) (s' b) =
      ((productEntry P σ Q τ O (i a) (j a) (s b) : ℤ) : F) := by
    rw [productTensor_apply_eq_cast, ← productEntry_eq]
  refine Tensor.le_totalComplexity_of_linearIndependent _ s'
    (Tensor.linearIndependent_bilinearPolynomial _ s' i' j' (fun a b hab => ?_) fun a => ?_)
  · rw [he, hz a b hab, Int.cast_zero]
  · rw [he]
    rcases hu a with h | h <;> rw [h] <;> simp

/-- Multiplication of two upper triangular `n × n` matrices, with the product given by its
entries on and above the diagonal. -/
abbrev upperTimesUpper (R : Type*) [CommRing R] (n : ℕ) :=
  productTensor R (upperPositions n) 0 (upperPositions n) 0 (upperPositions n)

/-- Multiplication of an upper triangular `n × n` matrix by a dense `n × p` matrix. -/
abbrev upperTimesDense (R : Type*) [CommRing R] (n p : ℕ) :=
  productTensor R (upperPositions n) 0 (densePositions n p) 0 (densePositions n p)

/-- Multiplication of a symmetric `n × n` matrix by a dense `n × p` matrix. -/
abbrev symmetricTimesDense (R : Type*) [CommRing R] (n p : ℕ) :=
  productTensor R (upperPositions n) 1 (densePositions n p) 0 (densePositions n p)

/-- Multiplication of a zero-diagonal skew-symmetric `n × n` matrix by a dense `n × p`
matrix. -/
abbrev skewTimesDense (R : Type*) [CommRing R] (n p : ℕ) :=
  productTensor R (strictUpperPositions n) (-1) (densePositions n p) 0 (densePositions n p)

/-- Multiplication of a diagonal-plus-skew `n × n` matrix by a dense `n × p` matrix. -/
abbrev diagSkewTimesDense (R : Type*) [CommRing R] (n p : ℕ) :=
  productTensor R (upperPositions n) (-1) (densePositions n p) 0 (densePositions n p)

/-- Multiplication of an upper triangular by a lower triangular `n × n` matrix. -/
abbrev upperTimesLower (R : Type*) [CommRing R] (n : ℕ) :=
  productTensor R (upperPositions n) 0 (lowerPositions n) 0 (densePositions n n)

/-- Multiplication of an upper triangular by a symmetric `n × n` matrix. -/
abbrev upperTimesSymmetric (R : Type*) [CommRing R] (n : ℕ) :=
  productTensor R (upperPositions n) 0 (upperPositions n) 1 (densePositions n n)

/-- Multiplication of an upper triangular by a zero-diagonal skew-symmetric `n × n` matrix. -/
abbrev upperTimesSkew (R : Type*) [CommRing R] (n : ℕ) :=
  productTensor R (upperPositions n) 0 (strictUpperPositions n) (-1) (densePositions n n)

/-- Multiplication of an upper triangular by a diagonal-plus-skew `n × n` matrix. -/
abbrev upperTimesDiagSkew (R : Type*) [CommRing R] (n : ℕ) :=
  productTensor R (upperPositions n) 0 (upperPositions n) (-1) (densePositions n n)

/-- Multiplication of two symmetric `n × n` matrices. -/
abbrev symmetricTimesSymmetric (R : Type*) [CommRing R] (n : ℕ) :=
  productTensor R (upperPositions n) 1 (upperPositions n) 1 (densePositions n n)

/-- Multiplication of a symmetric by a zero-diagonal skew-symmetric `n × n` matrix. -/
abbrev symmetricTimesSkew (R : Type*) [CommRing R] (n : ℕ) :=
  productTensor R (upperPositions n) 1 (strictUpperPositions n) (-1) (densePositions n n)

/-- Multiplication of a symmetric by a diagonal-plus-skew `n × n` matrix. -/
abbrev symmetricTimesDiagSkew (R : Type*) [CommRing R] (n : ℕ) :=
  productTensor R (upperPositions n) 1 (upperPositions n) (-1) (densePositions n n)

/-- Multiplication of two zero-diagonal skew-symmetric `n × n` matrices. -/
abbrev skewTimesSkew (R : Type*) [CommRing R] (n : ℕ) :=
  productTensor R (strictUpperPositions n) (-1) (strictUpperPositions n) (-1)
    (densePositions n n)

/-- Multiplication of two diagonal-plus-skew `n × n` matrices. -/
abbrev diagSkewTimesDiagSkew (R : Type*) [CommRing R] (n : ℕ) :=
  productTensor R (upperPositions n) (-1) (upperPositions n) (-1) (densePositions n n)

end Structured

end OpenTanuki
