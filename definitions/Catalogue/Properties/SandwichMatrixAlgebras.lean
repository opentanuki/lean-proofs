import Catalogue.SandwichMatrixAlgebras
import Catalogue.Properties.Support.MatricesSemigroups
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The properties of the sandwich matrix algebras `M(a, b; P)`, the `a × b` matrices over a
commutative ring with the product `X ∘ Y := XPY`, that the record O000108 asserts, together with
the unitality and commutativity that it does not state. An element `x` has the matrix
`X := denseOfCoords a b x`, and `X ∘ Y` has the matrix `XPY` (`toMatrix_mul`).

* `M(a, b; P)` is associative (`isAssociative`), since `(XPY)PZ = XP(YPZ)`.
* For `a = b` and an invertible `P`, the matrix `P⁻¹` is an identity (`isUnital`). For `a, b ≥ 1`
  over a nontrivial commutative ring, an identity `E` satisfies `EP = 1` and `PE = 1`, so the
  ranks give `a = b` (`not_isUnital_of_ne`), and for `a = b` the matrix `P` is invertible
  (`not_isUnital`).
* `M(1, 1; P)` is commutative (`isCommutative_of_one`), and so is `M(a, b; 0)`, whose products all
  vanish (`isCommutative_of_eq_zero`). For `P ≠ 0` and `a ≥ 2` or `b ≥ 2` it is not commutative
  (`not_isCommutative`): for an entry `P_jk ≠ 0` and positions `(i, l) ≠ (k, j)`, the matrix units
  give `E_ij P E_kl = P_jk E_il` and `E_kl P E_ij = P_li E_kj`, which differ at `(i, l)`. -/

namespace Catalogue

open OpenTanuki Properties

namespace SandwichMatrixAlgebras

variable {a b : ℕ} {R : Type*} [CommRing R]

/-- The element of `M(a, b; P)` with the matrix `M`, whose coordinates are the entries of `M` in
row-major order. -/
def ofMatrix (P : Matrix (Fin b) (Fin a) R) (M : Matrix (Fin a) (Fin b) R) :
    SandwichMatrixAlgebras a b R P :=
  vecOfMatrix M

/-- The matrix of `ofMatrix P M` is `M`. -/
theorem denseOfCoords_ofMatrix (P : Matrix (Fin b) (Fin a) R) (M : Matrix (Fin a) (Fin b) R) :
    denseOfCoords a b (ofMatrix P M) = M :=
  denseOfCoords_vecOfMatrix a b M

/-- `M(a, b; P)` is associative: both `(X ∘ Y) ∘ Z` and `X ∘ (Y ∘ Z)` have the matrix `XPYPZ`. -/
theorem isAssociative (a b : ℕ) (R : Type*) [CommRing R] (P : Matrix (Fin b) (Fin a) R) :
    IsAssociative (SandwichMatrixAlgebras a b R P) :=
  isAssociative_of_semigroup _

/-- `M(a, a; P)` is unital for every invertible `a × a` matrix `P`, with the identity `P⁻¹`:
`P⁻¹PX = X = XPP⁻¹`. -/
theorem isUnital (a : ℕ) (R : Type*) [CommRing R] {P : Matrix (Fin a) (Fin a) R} (hP : IsUnit P) :
    Properties.IsUnital (SandwichMatrixAlgebras a a R P) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det P).1 hP
  refine ⟨⟨ofMatrix P P⁻¹, fun x => ⟨denseOfCoords_injective a a ?_,
    denseOfCoords_injective a a ?_⟩⟩⟩
  · rw [toMatrix_mul, denseOfCoords_ofMatrix, Matrix.nonsing_inv_mul P hdet, Matrix.one_mul]
  · rw [toMatrix_mul, denseOfCoords_ofMatrix, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hdet,
      Matrix.mul_one]

/-- For `a, b ≥ 1`, an identity `e` of `M(a, b; P)` has a matrix `E` with `EP = 1` and
`PE = 1`. -/
theorem mul_eq_one_of_identity (ha : 0 < a) (hb : 0 < b) {P : Matrix (Fin b) (Fin a) R}
    {e : SandwichMatrixAlgebras a b R P} (he : ∀ x, e * x = x ∧ x * e = x) :
    denseOfCoords a b e * P = 1 ∧ P * denseOfCoords a b e = 1 := by
  constructor
  · ext k i
    have h := congrArg (denseOfCoords a b) (he (ofMatrix P (Matrix.single i ⟨0, hb⟩ 1))).1
    rw [toMatrix_mul, denseOfCoords_ofMatrix] at h
    have h' := congrFun (congrFun h k) ⟨0, hb⟩
    rw [Matrix.mul_single_apply_same, mul_one] at h'
    rw [h', Matrix.single_apply, Matrix.one_apply]
    by_cases hki : i = k
    · simp [hki]
    · simp [hki, Ne.symm hki]
  · ext j l
    have h := congrArg (denseOfCoords a b) (he (ofMatrix P (Matrix.single ⟨0, ha⟩ j 1))).2
    rw [toMatrix_mul, denseOfCoords_ofMatrix, Matrix.mul_assoc] at h
    have h' := congrFun (congrFun h ⟨0, ha⟩) l
    rw [Matrix.single_mul_apply_same, one_mul] at h'
    rw [h', Matrix.single_apply, Matrix.one_apply]
    simp

/-- For `a, b ≥ 1` and `a ≠ b`, `M(a, b; P)` is not unital over a nontrivial commutative ring: an
identity `E` would give `EP = 1_a` and `PE = 1_b`, so `a ≤ rank P ≤ b` and `b ≤ rank P ≤ a`. -/
theorem not_isUnital_of_ne (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (R : Type*) [CommRing R]
    [Nontrivial R] (P : Matrix (Fin b) (Fin a) R) :
    ¬Properties.IsUnital (SandwichMatrixAlgebras a b R P) := by
  rintro ⟨⟨e, he⟩⟩
  obtain ⟨h1, h2⟩ := mul_eq_one_of_identity ha hb he
  have r1 := Matrix.rank_mul_le_right (denseOfCoords a b e) P
  have r2 := Matrix.rank_mul_le_left P (denseOfCoords a b e)
  rw [h1, Matrix.rank_one, Fintype.card_fin] at r1
  rw [h2, Matrix.rank_one, Fintype.card_fin] at r2
  have r3 := Matrix.rank_le_height P
  have r4 := Matrix.rank_le_width P
  omega

/-- For `a ≥ 1` and a square matrix `P` that is not invertible, `M(a, a; P)` is not unital: an
identity `E` would satisfy `EP = PE = 1`. -/
theorem not_isUnital (ha : 0 < a) (R : Type*) [CommRing R] {P : Matrix (Fin a) (Fin a) R}
    (hP : ¬IsUnit P) : ¬Properties.IsUnital (SandwichMatrixAlgebras a a R P) := by
  rintro ⟨⟨e, he⟩⟩
  obtain ⟨h1, h2⟩ := mul_eq_one_of_identity ha ha he
  exact hP ⟨⟨P, denseOfCoords a a e, h2, h1⟩, rfl⟩

/-- `M(1, 1; P)` is commutative: `x p y = y p x` for `1 × 1` matrices over a commutative ring. -/
theorem isCommutative_of_one (R : Type*) [CommRing R] (P : Matrix (Fin 1) (Fin 1) R) :
    IsCommutative (SandwichMatrixAlgebras 1 1 R P) := by
  refine isCommutative_iff.2 fun x y => denseOfCoords_injective 1 1 ?_
  rw [toMatrix_mul, toMatrix_mul]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Subsingleton.elim i 0, Subsingleton.elim j 0]
  ring

/-- `M(a, b; 0)` is commutative, since all its products vanish. -/
theorem isCommutative_of_eq_zero (a b : ℕ) (R : Type*) [CommRing R] :
    IsCommutative (SandwichMatrixAlgebras a b R 0) :=
  isCommutative_iff.2 fun x y => denseOfCoords_injective a b (by
    simp only [toMatrix_mul, Matrix.mul_zero, Matrix.zero_mul])

/-- For `P ≠ 0` and `a ≥ 2` or `b ≥ 2`, `M(a, b; P)` is not commutative: for an entry `P_jk ≠ 0`
and a position `(i, l) ≠ (k, j)`, the products `E_ij P E_kl = P_jk E_il` and
`E_kl P E_ij = P_li E_kj` differ at `(i, l)`. -/
theorem not_isCommutative {a b : ℕ} (hab : 2 ≤ a ∨ 2 ≤ b) (R : Type*) [CommRing R]
    {P : Matrix (Fin b) (Fin a) R} (hP : P ≠ 0) :
    ¬IsCommutative (SandwichMatrixAlgebras a b R P) := by
  intro h
  obtain ⟨j, k, hjk⟩ : ∃ j k, P j k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hP (Matrix.ext hcon)
  have hne : ∀ {n : ℕ} (k : Fin n), 2 ≤ n → ∃ i : Fin n, k ≠ i := fun {n} k hn => by
    by_cases hk : (k : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun h => by rw [Fin.ext_iff] at h; simp only at h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => hk (by rw [h])⟩
  obtain ⟨i, l, hil⟩ : ∃ (i : Fin a) (l : Fin b), ¬(k = i ∧ j = l) := by
    rcases hab with ha | hb
    · obtain ⟨i, hi⟩ := hne k ha
      exact ⟨i, j, fun h => hi h.1⟩
    · obtain ⟨l, hl⟩ := hne j hb
      exact ⟨k, l, fun h => hl h.2⟩
  have h1 := congrArg (denseOfCoords a b) (isCommutative_iff.1 h
    (ofMatrix P (Matrix.single i j 1)) (ofMatrix P (Matrix.single k l 1)))
  rw [toMatrix_mul, toMatrix_mul, denseOfCoords_ofMatrix, denseOfCoords_ofMatrix,
    Matrix.single_mul_mul_single, Matrix.single_mul_mul_single] at h1
  have h2 := congrFun (congrFun h1 i) l
  rw [Matrix.single_apply_same, Matrix.single_apply_of_ne _ _ _ _ _ hil, one_mul, mul_one] at h2
  exact hjk h2

end SandwichMatrixAlgebras

end Catalogue
