import Catalogue.Support.HopfQuiverLocal
import Mathlib.Algebra.BigOperators.Fin

/-! The truncated free associative algebras and their maps: O000117 (Truncated free associative
algebras), M000317 (Truncated noncommutative polynomial multiplication), M000670 (Truncated
noncommutative polynomial squaring), M000671 (Truncated noncommutative polynomial commutator), and
M000045 (Truncated noncommutative polynomial inverse).

The algebra `R⟨x_1, …, x_r⟩_{≤ d}` has the basis of the words of length at most `d` in the
letters `x_1, …, x_r`, ordered first by length and then lexicographically with
`x_1 < ⋯ < x_r`. A word `x_{w_1 + 1} ⋯ x_{w_l + 1}` with `0 ≤ w_t < r` is stored as the pair
`(l, N)` with `N := ∑_t w_t r^(l - t)`, its letters read as the digits of `N` in base `r`, so
that the words of length `l` in lexicographic order have `N = 0, …, r^l - 1`, and the word `(l, N)`
has the index `1 + r + ⋯ + r^(l - 1) + N` (through `finSigmaFinEquiv`). Concatenation sends `(l, N)`
and `(l', N')` to `(l + l', N r^l' + N')`. It is associative with identity the empty word
`(0, 0)`, so the algebra is an associative unital `R`-algebra. The inverse is defined over a field
by the record's geometric series, computed in the algebra over the field of rational functions. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module HopfQuiverLocal

namespace TruncatedFreeAssociativeAlgebras

/-- The words of length at most `d` in `r` letters: the pairs `(l, N)` with `l ≤ d` and
`N < r^l`, where `(l, N)` stands for the word whose letters, read as digits in base `r` (the
letter `x_{w + 1}` as the digit `w`), are those of `N` with `l` digits. -/
abbrev Word (r d : ℕ) : Type := (l : Fin (d + 1)) × Fin (r ^ (l : ℕ))

/-- The numbering of the words: first by length, then by the number `N`, which is the
lexicographic order of words of equal length. -/
def wordEquiv (r d : ℕ) : Fin (∑ l : Fin (d + 1), r ^ (l : ℕ)) ≃ Word r d :=
  finSigmaFinEquiv.symm

/-- The relation `P u v w` that the word `w` is the concatenation `uv`: for `u = (l, N)` and
`v = (l', N')` it says `w = (l + l', N r^l' + N')`. -/
def IsConcat (r d : ℕ) (u v w : Word r d) : Prop :=
  (u.1 : ℕ) + v.1 = w.1 ∧ (u.2 : ℕ) * r ^ (v.1 : ℕ) + v.2 = w.2

/-- Whether a word is the concatenation of two others is decided on the lengths and numbers. -/
instance IsConcat.decidable (r d : ℕ) (u v w : Word r d) : Decidable (IsConcat r d u v w) := by
  unfold IsConcat; infer_instance

/-- The structure constants of `R⟨x_1, …, x_r⟩_{≤ d}` in the basis of words: the product of
the words `u` and `v` is their concatenation `uv` when it has length at most `d`, and `0`
otherwise. -/
def tensor (r d : ℕ) (R : Type*) [CommRing R] :
    Tensor (∑ l : Fin (d + 1), r ^ (l : ℕ)) (∑ l : Fin (d + 1), r ^ (l : ℕ))
      (∑ l : Fin (d + 1), r ^ (l : ℕ)) R :=
  numbered (wordEquiv r d) (relTensor (IsConcat r d) fun _ _ => 1)

end TruncatedFreeAssociativeAlgebras

/-- The truncated free associative algebra `R⟨x_1, …, x_r⟩_{≤ d}`: the quotient of the free
associative algebra on `x_1, …, x_r` by the span of the words of length greater than `d`, with
the basis of the words of length at most `d`, in which the product of two words is their
concatenation when its length is at most `d` and `0` otherwise. Its dimension is
`1 + r + ⋯ + r^d`. -/
abbrev TruncatedFreeAssociativeAlgebras (r d : ℕ) (R : Type*) [CommRing R] : Type _ :=
  StructAlg R (TruncatedFreeAssociativeAlgebras.tensor r d R)

/-- The basis of words of `R⟨x_1, …, x_r⟩_{≤ d}`, ordered first by length and then
lexicographically with `x_1 < ⋯ < x_r`; the word with index `a` is
`TruncatedFreeAssociativeAlgebras.wordEquiv r d a`. -/
noncomputable def TruncatedFreeAssociativeAlgebras.basis (r d : ℕ) (R : Type*) [CommRing R] :
    Basis (Fin (∑ l : Fin (d + 1), r ^ (l : ℕ))) R (TruncatedFreeAssociativeAlgebras r d R) :=
  StructAlg.basis

namespace TruncatedFreeAssociativeAlgebras

variable {r d : ℕ} {R : Type*} [CommRing R]

private theorem word_ext {u v : Word r d} (h1 : (u.1 : ℕ) = v.1) (h2 : (u.2 : ℕ) = v.2) :
    u = v := by
  obtain ⟨l, N⟩ := u
  obtain ⟨l', N'⟩ := v
  obtain rfl : l = l' := Fin.ext h1
  simp only at h2
  obtain rfl : N = N' := Fin.ext h2
  rfl

private theorem concat_lt {a b N N' : ℕ} (hN : N < r ^ a) (hN' : N' < r ^ b) :
    N * r ^ b + N' < r ^ (a + b) := by
  calc N * r ^ b + N' < N * r ^ b + r ^ b := Nat.add_lt_add_left hN' _
    _ = (N + 1) * r ^ b := by ring
    _ ≤ r ^ a * r ^ b := Nat.mul_le_mul_right _ hN
    _ = r ^ (a + b) := (pow_add r a b).symm

/-- The concatenation of two words whose lengths add up to at most `d`. -/
private def concat (u v : Word r d) (h : (u.1 : ℕ) + v.1 ≤ d) : Word r d :=
  ⟨⟨u.1 + v.1, by omega⟩, ⟨u.2 * r ^ (v.1 : ℕ) + v.2, concat_lt u.2.2 v.2.2⟩⟩

private theorem isConcat_concat (u v : Word r d) (h : (u.1 : ℕ) + v.1 ≤ d) :
    IsConcat r d u v (concat u v h) :=
  ⟨rfl, rfl⟩

/-- Concatenation of words is associative. -/
theorem isConcat_assoc (u v w x : Word r d) :
    (∃ m, IsConcat r d u v m ∧ IsConcat r d m w x) ↔
      ∃ m, IsConcat r d v w m ∧ IsConcat r d u m x := by
  constructor
  · rintro ⟨m, ⟨h1, h2⟩, h3, h4⟩
    have hle : (v.1 : ℕ) + w.1 ≤ d := by have := x.1.2; omega
    refine ⟨concat v w hle, isConcat_concat _ _ _, ?_, ?_⟩
    · simp only [concat]; omega
    · simp only [concat, ← h4, ← h2, pow_add]; ring
  · rintro ⟨m, ⟨h1, h2⟩, h3, h4⟩
    have hle : (u.1 : ℕ) + v.1 ≤ d := by have := x.1.2; omega
    refine ⟨concat u v hle, isConcat_concat _ _ _, ?_, ?_⟩
    · simp only [concat]; omega
    · simp only [concat, ← h4, ← h2, ← h1, pow_add]; ring

/-- The structure constants satisfy the associativity equations. -/
theorem tensor_assoc : IsAssoc (tensor r d R) :=
  numbered_assoc _ (relTensor_assoc _ _
    (fun _ _ _ _ h h' => word_ext (by rw [← h.1, ← h'.1]) (by rw [← h.2, ← h'.2]))
    isConcat_assoc (fun _ _ _ _ _ _ _ _ _ _ => rfl))

/-- The empty word, the pair `(0, 0)`. -/
def emptyWord (r d : ℕ) : Word r d := ⟨0, ⟨0, by simp⟩⟩

/-- The coordinates of the identity, the empty word. -/
def one (r d : ℕ) (R : Type*) [CommRing R] : Fin (∑ l : Fin (d + 1), r ^ (l : ℕ)) → R :=
  fun a => if wordEquiv r d a = emptyWord r d then 1 else 0

private theorem emptyWord_left (v w : Word r d) : IsConcat r d (emptyWord r d) v w ↔ v = w := by
  constructor
  · rintro ⟨h1, h2⟩
    exact word_ext (by simpa [emptyWord] using h1) (by simpa [emptyWord] using h2)
  · rintro rfl
    exact ⟨by simp [emptyWord], by simp [emptyWord]⟩

private theorem emptyWord_right (u w : Word r d) : IsConcat r d u (emptyWord r d) w ↔ u = w := by
  constructor
  · rintro ⟨h1, h2⟩
    exact word_ext (by simpa [emptyWord] using h1) (by simpa [emptyWord] using h2)
  · rintro rfl
    exact ⟨by simp [emptyWord], by simp [emptyWord]⟩

/-- The empty word is a left identity. -/
theorem one_isLeftUnit : IsLeftUnit (tensor r d R) (one r d R) := by
  refine numbered_isLeftUnit (u := fun u => if u = emptyWord r d then 1 else 0) _ ?_
  intro v w
  rw [sum_eq_single (emptyWord r d) (fun b _ hb => by simp [hb]) (by simp)]
  simp [relTensor, emptyWord_left]

/-- The empty word is a right identity. -/
theorem one_isRightUnit : IsRightUnit (tensor r d R) (one r d R) := by
  refine numbered_isRightUnit (u := fun u => if u = emptyWord r d then 1 else 0) _ ?_
  intro u w
  rw [sum_eq_single (emptyWord r d) (fun b _ hb => by simp [hb]) (by simp)]
  simp [relTensor, emptyWord_right]

end TruncatedFreeAssociativeAlgebras

/-- `R⟨x_1, …, x_r⟩_{≤ d}` is an associative ring whose identity is the empty word. -/
noncomputable instance TruncatedFreeAssociativeAlgebras.instRing (r d : ℕ) (R : Type*)
    [CommRing R] : Ring (TruncatedFreeAssociativeAlgebras r d R) :=
  StructAlg.ring (show StructAlg _ _ from TruncatedFreeAssociativeAlgebras.one r d R)
    (StructAlg.mul_of_isLeftUnit TruncatedFreeAssociativeAlgebras.one_isLeftUnit)
    (StructAlg.mul_of_isRightUnit TruncatedFreeAssociativeAlgebras.one_isRightUnit)
    (StructAlg.mul_assoc_of_isAssoc TruncatedFreeAssociativeAlgebras.tensor_assoc)

/-- `R⟨x_1, …, x_r⟩_{≤ d}` is an associative unital `R`-algebra. -/
noncomputable instance TruncatedFreeAssociativeAlgebras.instAlgebra (r d : ℕ) (R : Type*)
    [CommRing R] : Algebra R (TruncatedFreeAssociativeAlgebras r d R) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- Truncated noncommutative polynomial multiplication, the multiplication `(x, y) ↦ xy` of
`R⟨x_1, …, x_r⟩_{≤ d}`, whose coordinate at a word `w` is `z_w := ∑_{uv = w} x_u y_v`. -/
noncomputable def truncatedFreeAssociativeMultiplication (r d : ℕ) (R : Type*) [CommRing R] :
    TruncatedFreeAssociativeAlgebras r d R →ₗ[R] TruncatedFreeAssociativeAlgebras r d R →ₗ[R]
      TruncatedFreeAssociativeAlgebras r d R :=
  LinearMap.mul R (TruncatedFreeAssociativeAlgebras r d R)

/-- Truncated noncommutative polynomial squaring `x ↦ xx`: the coordinates
`z_w := ∑_{uv = w} x_u x_v` of the square in the basis of words, as polynomials in the
coordinates of `x`. -/
noncomputable def truncatedFreeAssociativeSquaring (r d : ℕ) (R : Type*) [CommRing R] :
    Fin (∑ l : Fin (d + 1), r ^ (l : ℕ)) → MvPolynomial (Fin (∑ l : Fin (d + 1), r ^ (l : ℕ))) R :=
  diagonalPolynomial (TruncatedFreeAssociativeAlgebras.basis r d R)
    (TruncatedFreeAssociativeAlgebras.basis r d R)
    (LinearMap.mul R (TruncatedFreeAssociativeAlgebras r d R))

/-- The truncated noncommutative polynomial commutator `(x, y) ↦ xy - yx` of
`R⟨x_1, …, x_r⟩_{≤ d}`, whose coordinate at a word `w` is `∑_{uv = w} (x_u y_v - y_u x_v)`. -/
noncomputable def truncatedFreeAssociativeCommutator (r d : ℕ) (R : Type*) [CommRing R] :
    TruncatedFreeAssociativeAlgebras r d R →ₗ[R] TruncatedFreeAssociativeAlgebras r d R →ₗ[R]
      TruncatedFreeAssociativeAlgebras r d R :=
  LinearMap.mul R (TruncatedFreeAssociativeAlgebras r d R) -
    (LinearMap.mul R (TruncatedFreeAssociativeAlgebras r d R)).flip

/-- The truncated noncommutative polynomial inverse over a field `F`: for `x = x_0 + w`, with
`x_0` the coefficient of the empty word and `w` the combination of nonempty words, the
coordinates of `x^{-1} := ∑_{j=0}^{d} (-1)^j x_0^{-j-1} w^j` in the basis of words, as rational
functions of the coordinates of `x`. The sum is computed in the algebra over the field of rational
functions, at its generic element. -/
noncomputable def truncatedFreeAssociativeInverse (r d : ℕ) (F : Type*) [Field F] :
    Fin (∑ l : Fin (d + 1), r ^ (l : ℕ)) →
      StraightLine.Division.RatFun (∑ l : Fin (d + 1), r ^ (l : ℕ)) F :=
  let K := StraightLine.Division.RatFun (∑ l : Fin (d + 1), r ^ (l : ℕ)) F
  let x : TruncatedFreeAssociativeAlgebras r d K :=
    StraightLine.Division.vars (∑ l : Fin (d + 1), r ^ (l : ℕ)) F
  let x₀ : K := x ((TruncatedFreeAssociativeAlgebras.wordEquiv r d).symm
    (TruncatedFreeAssociativeAlgebras.emptyWord r d))
  let w : TruncatedFreeAssociativeAlgebras r d K := x - x₀ • 1
  show TruncatedFreeAssociativeAlgebras r d K from
    ∑ j ∈ range (d + 1), ((-1) ^ j * x₀⁻¹ ^ (j + 1)) • w ^ j

end Catalogue
