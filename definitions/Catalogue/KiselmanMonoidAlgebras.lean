import Catalogue.Support.Combinatorial

/-! The Kiselman monoid algebras and their maps: O000297 (Kiselman monoid algebras), M000547
(Multiplication of the Kiselman monoid algebras), M000893 (Kiselman monoid algebra squaring), and
M000894 (Kiselman monoid algebra commutator).

The record presents `K_n` by generators `a_1, …, a_n` and relations; a word in the generators is
written as the list of the indices of its letters. Kudryavtseva and Mazorchuk (On Kiselman's
semigroup, Theorem 6) show that each element of `K_n` is represented by a unique canonical word, a
word in which every subword `a_i u a_i` has a letter `a_j` with `j > i` and a letter `a_k` with
`k < i` in `u`, and that the canonical form of a word is reached by the deletions
`a_i u a_i ↦ a_i u` when all letters of `u` are below `i` and `a_i u a_i ↦ u a_i` when all are above
`i`, which hold in `K_n` by their Lemma 1. This module defines `K_n` as these canonical words,
multiplied by concatenating and deleting until the word is canonical; that this is the presented
monoid is their theorem, not proved here. The canonical words are enumerated by extending canonical
words letter by letter, to a depth of `2^n`, which exceeds the bound on their length in their
Corollary 2. The counts `2, 5, 18` of the record are proved for `n ≤ 3` (`length_elems`), and the
tests also check `115` for `n = 4` and the defining relations. As in the record, the canonical words
are ordered lexicographically, a word before its extensions. The algebra is given by the structure
constants `e_w e_v := e_{wv}` through `listMonoidTensor`; its associativity is not proved here, so
no ring or algebra instance is given. -/

namespace Catalogue

open OpenTanuki Module

namespace KiselmanMonoidAlgebras

/-- The condition that a word is canonical: whenever `a_i u a_i` is a subword, `u` contains a
letter above `i` and a letter below `i`. -/
def IsCanonical (w : List ℕ) : Bool :=
  (List.range w.length).all fun p => (List.range w.length).all fun q =>
    !(decide (p < q) && w.getD p 0 == w.getD q 0) ||
      (((w.drop (p + 1)).take (q - p - 1)).any (· > w.getD p 0) &&
        ((w.drop (p + 1)).take (q - p - 1)).any (· < w.getD p 0))

/-- The canonical words that extend the canonical word `w` by at most `f` letters from
`1, …, n`, in lexicographic order, `w` first. -/
def canonicalAux (n : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, w => [w]
  | f + 1, w => w :: (pid n).flatMap fun i =>
      if IsCanonical (w ++ [i]) then canonicalAux n f (w ++ [i]) else []

/-- The canonical words in the letters `1, …, n`, in lexicographic order. -/
def elems (n : ℕ) : List (List ℕ) :=
  canonicalAux n (2 ^ n) []

/-- One deletion: for the first position `p` whose letter `i` recurs at a next position `q` with
all letters between below `i`, delete the letter at `q`, or with all letters between above `i`,
delete the letter at `p`; `none` when no such deletion applies. -/
def reduceStep (w : List ℕ) : Option (List ℕ) :=
  (List.range w.length).findSome? fun p =>
    match ((List.range w.length).filter fun q => decide (p < q) && w.getD q 0 == w.getD p 0).head?
    with
    | none => none
    | some q =>
      if ((w.drop (p + 1)).take (q - p - 1)).all (· < w.getD p 0) then some (w.eraseIdx q)
      else if ((w.drop (p + 1)).take (q - p - 1)).all (· > w.getD p 0) then some (w.eraseIdx p)
      else none

/-- The result of at most `f` deletions. -/
def normalize : ℕ → List ℕ → List ℕ
  | 0, w => w
  | f + 1, w =>
    match reduceStep w with
    | none => w
    | some v => normalize f v

/-- The product of `K_n` on canonical words: the canonical form of the concatenation `wv`. -/
def mul (w v : List ℕ) : List ℕ :=
  normalize (w.length + v.length) (w ++ v)

/-- The structure constants `e_w e_v := e_{wv}` in the basis of canonical words. -/
def tensor (n : ℕ) (F : Type*) [Field F] :
    Tensor (elems n).length (elems n).length (elems n).length F :=
  listMonoidTensor (elems n) mul F

/-- There are `2, 5, 18` canonical words for `n = 1, 2, 3`, the orders of `K_1, K_2, K_3` that
the record gives. -/
theorem length_elems :
    (elems 1).length = 2 ∧ (elems 2).length = 5 ∧ (elems 3).length = 18 := by
  decide

end KiselmanMonoidAlgebras

/-- The Kiselman monoid algebra `F[K_n]` over a field `F`: the algebra with basis `e_w` for the
elements `w` of Kiselman's monoid `K_n`, written as their canonical words, and product
`e_w e_v := e_{wv}`. The record takes `n ≥ 1`; the definition also accepts `n = 0`. -/
abbrev KiselmanMonoidAlgebras (n : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (KiselmanMonoidAlgebras.tensor n F)

/-- The basis `e_w` of `F[K_n]`, in the lexicographic order of the canonical words. -/
noncomputable def KiselmanMonoidAlgebras.basis (n : ℕ) (F : Type*) [Field F] :
    Basis (Fin (KiselmanMonoidAlgebras.elems n).length) F (KiselmanMonoidAlgebras n F) :=
  StructAlg.basis

/-- Multiplication of the Kiselman monoid algebra, the bilinear map `(x, y) ↦ xy` of `F[K_n]`, whose
coordinates are `z_u := ∑_{wv = u} x_w y_v`. The record takes `n ≥ 1`; the definition also accepts
`n = 0`. -/
noncomputable def kiselmanMonoidMultiplication (n : ℕ) (F : Type*) [Field F] :
    KiselmanMonoidAlgebras n F →ₗ[F] KiselmanMonoidAlgebras n F →ₗ[F] KiselmanMonoidAlgebras n F :=
  LinearMap.mul F (KiselmanMonoidAlgebras n F)

/-- Squaring in `F[K_n]`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis `e_w` as
polynomials in the coordinates of `x`. The record takes `n ≥ 1`; the definition also accepts
`n = 0`. -/
noncomputable def kiselmanMonoidSquaring (n : ℕ) (F : Type*) [Field F] :
    Fin (KiselmanMonoidAlgebras.elems n).length →
      MvPolynomial (Fin (KiselmanMonoidAlgebras.elems n).length) F :=
  diagonalPolynomial (KiselmanMonoidAlgebras.basis n F) (KiselmanMonoidAlgebras.basis n F)
    (LinearMap.mul F (KiselmanMonoidAlgebras n F))

/-- The commutator of `F[K_n]`, the bilinear map `(x, y) ↦ xy - yx`. The record takes `n ≥ 1`; the
definition also accepts `n = 0`. -/
noncomputable def kiselmanMonoidCommutator (n : ℕ) (F : Type*) [Field F] :
    KiselmanMonoidAlgebras n F →ₗ[F] KiselmanMonoidAlgebras n F →ₗ[F] KiselmanMonoidAlgebras n F :=
  LinearMap.mul F (KiselmanMonoidAlgebras n F) - (LinearMap.mul F (KiselmanMonoidAlgebras n F)).flip

end Catalogue
