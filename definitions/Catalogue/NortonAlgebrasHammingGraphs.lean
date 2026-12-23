import Catalogue.Support.JordanNonassociative

/-! The Norton algebras of the Hamming graphs and their maps: O000227 (Norton algebras of the
Hamming graphs), M000477 (Norton product of the Hamming graphs), M000716 (Hamming graph Norton
algebra squaring), and M000717 (Hamming graph Norton algebra associator).

The eigenspace `V_i` of the Hamming graph `H(n, q)` has the basis of characters `χ_a` for the
words `a ∈ (ℤ/q)^n` of weight `i`, and by Huang's Theorem 1.1 the Norton product is
`χ_a ⋆ χ_b = χ_{a+b}` when `a + b` has weight `i` and `0` otherwise. The record fixes no order of
the characters; here they are ordered by the lexicographic order of their words, with the letters
`0 < 1 < ⋯ < q - 1`, the list `words q n i`, which has `C(n, i) (q - 1)^i` elements. The record
takes a field `F` of characteristic zero containing a primitive `q`-th root of unity, over which
the characters span `V_i`; the multiplication table in the basis of characters does not involve
the root of unity, and the definitions, stated over every field, agree with the record under
these conditions. The squaring map takes as variables the coordinates of its input in this
basis. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

namespace NortonAlgebrasHammingGraphs

/-- The words of length `n` over the alphabet `{0, …, q - 1}` with exactly `i` nonzero letters, in
lexicographic order: those beginning with `0`, and then those beginning with `1, …, q - 1`. -/
def words (q : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, 0 => (words q n 0).map (0 :: ·)
  | n + 1, i + 1 => (words q n (i + 1)).map (0 :: ·) ++
      (List.range' 1 (q - 1)).flatMap fun a => (words q n i).map (a :: ·)

/-- There are `C(n, i) (q - 1)^i` words of length `n` and weight `i`. -/
theorem length_words (q n i : ℕ) : (words q n i).length = n.choose i * (q - 1) ^ i := by
  induction n generalizing i with
  | zero => cases i <;> simp [words]
  | succ n ih =>
    cases i with
    | zero => simp [words, ih]
    | succ i =>
      simp only [words, List.length_append, List.length_map, List.length_flatMap, ih,
        List.map_const', List.length_range', List.sum_replicate, smul_eq_mul, Nat.choose_succ_succ']
      ring

/-- The weight `wt(a)` of a word, its number of nonzero letters. -/
def weight (a : List ℕ) : ℕ :=
  (a.filter (· ≠ 0)).length

/-- The sum `a + b` of two words in `(ℤ/q)^n`, letter by letter modulo `q`. -/
def add (q : ℕ) (a b : List ℕ) : List ℕ :=
  List.zipWith (fun s t => (s + t) % q) a b

/-- The word of the character with index `c`, the `c`-th word of `words q n i`. -/
def word (n q i c : ℕ) : List ℕ :=
  (words q n i).getD c []

/-- The structure constants of the Norton algebra in the basis of characters:
`χ_a ⋆ χ_b := χ_{a+b}` if `wt(a + b) = i`, and `0` otherwise. -/
def tensor (n q i : ℕ) (F : Type*) [Field F] :
    Tensor (n.choose i * (q - 1) ^ i) (n.choose i * (q - 1) ^ i) (n.choose i * (q - 1) ^ i) F :=
  fun a b c =>
    if weight (add q (word n q i a) (word n q i b)) = i ∧
      add q (word n q i a) (word n q i b) = word n q i c then 1 else 0

end NortonAlgebrasHammingGraphs

/-- The Norton algebra `N(H(n, q), V_i)` of the eigenspace `V_i` of the Hamming graph `H(n, q)`
over a field `F`: the algebra with the basis of characters `χ_a`, `wt(a) = i`, and the product
`χ_a ⋆ χ_b := χ_{a+b}` if `wt(a + b) = i` and `0` otherwise. -/
abbrev NortonAlgebrasHammingGraphs (n q i : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (NortonAlgebrasHammingGraphs.tensor n q i F)

/-- The basis of characters `χ_a` of `N(H(n, q), V_i)`, in the lexicographic order of the words. -/
noncomputable def NortonAlgebrasHammingGraphs.basis (n q i : ℕ) (F : Type*) [Field F] :
    Basis (Fin (n.choose i * (q - 1) ^ i)) F (NortonAlgebrasHammingGraphs n q i F) :=
  StructAlg.basis

/-- The Norton product of `N(H(n, q), V_i)`, the bilinear map `(x, y) ↦ x ⋆ y`. -/
noncomputable def nortonHammingProduct (n q i : ℕ) (F : Type*) [Field F] :
    NortonAlgebrasHammingGraphs n q i F →ₗ[F] NortonAlgebrasHammingGraphs n q i F →ₗ[F]
      NortonAlgebrasHammingGraphs n q i F :=
  LinearMap.mul F (NortonAlgebrasHammingGraphs n q i F)

/-- Squaring in `N(H(n, q), V_i)`, `x ↦ x^2 := x ⋆ x = π(x ∘ x)`: the coordinates of `x^2` as
polynomials in the coordinates of `x`. -/
noncomputable def nortonHammingSquaring (n q i : ℕ) (F : Type*) [Field F] :
    Fin (n.choose i * (q - 1) ^ i) → MvPolynomial (Fin (n.choose i * (q - 1) ^ i)) F :=
  diagonalPolynomial (NortonAlgebrasHammingGraphs.basis n q i F)
    (NortonAlgebrasHammingGraphs.basis n q i F)
    (LinearMap.mul F (NortonAlgebrasHammingGraphs n q i F))

/-- The associator `(x, y, z) := (x ⋆ y) ⋆ z - x ⋆ (y ⋆ z)` of `N(H(n, q), V_i)`, a trilinear
map. -/
noncomputable def nortonHammingAssociator (n q i : ℕ) (F : Type*) [Field F] :
    NortonAlgebrasHammingGraphs n q i F →ₗ[F] NortonAlgebrasHammingGraphs n q i F →ₗ[F]
      NortonAlgebrasHammingGraphs n q i F →ₗ[F] NortonAlgebrasHammingGraphs n q i F :=
  associatorMap F (NortonAlgebrasHammingGraphs n q i F)

end Catalogue
