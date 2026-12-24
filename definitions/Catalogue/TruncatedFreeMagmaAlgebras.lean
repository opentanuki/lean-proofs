import Catalogue.Basic
import Catalogue.FreeMagmas

/-! The truncated free magma algebras: O000632 (Truncated free magma algebras).

The truncated free magma algebra `R{X_k}_{≤ d}` is the quotient of the free magma algebra
`R{X_k}` by the span of the words of degree greater than `d`. Its basis consists of the words of
degree at most `d`, nonassociative words of Mathlib's `FreeMagma (Fin k)` with `x_{i+1}` the letter
`FreeMagma.of i`, and the product of two words `u` and `v` is the word `(uv)` when
`|u| + |v| ≤ d` and `0` otherwise. The basis is ordered by degree: the words of degree `1` are
`x_1, …, x_k` in this order, and the words of degree `m ≥ 2` are the words `(uv)` listed by the
degree `i = |u|` from `1` to `m - 1`, then by `u` among the words of degree `i`, then by `v` among
the words of degree `m - i`. The algebra is defined by its structure constants in this basis. -/

namespace Catalogue

open OpenTanuki Module

namespace TruncatedFreeMagmaAlgebras

/-- The words of degrees `1, …, n + 1` in the letters `x_1, …, x_k`, as a list of `n + 1` lists,
the entry `m - 1` holding the words of degree `m` in the order of the record: `x_1, …, x_k` for
degree `1`, and the words `(uv)` by the degree `i` of `u` from `1` to `m - 1`, then by `u`, then
by `v`, for degree `m ≥ 2`. -/
def levels (k : ℕ) : ℕ → List (List (FreeMagma (Fin k)))
  | 0 => [(List.finRange k).map FreeMagma.of]
  | n + 1 => levels k n ++ [(List.range (n + 1)).flatMap fun j =>
      ((levels k n).getD j []).flatMap fun u => ((levels k n).getD (n - j) []).map fun v => u * v]

/-- The words of degree at most `d`, ordered by degree and, within each degree, as in `levels`. -/
def words (k d : ℕ) : List (FreeMagma (Fin k)) := ((levels k (d - 1)).take d).flatten

/-- The dimension of `R{X_k}_{≤ d}`, the number of words of degree at most `d`, which is
`∑_{m=1}^{d} C_{m-1} k^m` with `C_j` the Catalan number. -/
abbrev dim (k d : ℕ) : ℕ := (words k d).length

/-- The basis word with the index `i`. -/
def word (k d : ℕ) (i : Fin (dim k d)) : FreeMagma (Fin k) := (words k d).get i

/-- The structure constants of `R{X_k}_{≤ d}` in the basis of words: the product of the words
numbered `i` and `j` is the word numbered `l` when their degrees add up to at most `d` and the
word `l` is `(uv)` for the words `u` and `v` numbered `i` and `j`, and has no other terms. -/
def tensor (k d : ℕ) (R : Type*) [CommRing R] : Tensor (dim k d) (dim k d) (dim k d) R :=
  fun i j l => if (word k d i).length + (word k d j).length ≤ d ∧
    word k d l = word k d i * word k d j then 1 else 0

end TruncatedFreeMagmaAlgebras

/-- The truncated free magma algebra `R{X_k}_{≤ d}`: the free `R`-module on the words of degree at
most `d` in `x_1, …, x_k`, with the product `[u][v] := [(uv)]` for `|u| + |v| ≤ d` and `0`
otherwise. -/
abbrev TruncatedFreeMagmaAlgebras (k d : ℕ) (R : Type*) [CommRing R] : Type _ :=
  StructAlg R (TruncatedFreeMagmaAlgebras.tensor k d R)

/-- The basis of words of `R{X_k}_{≤ d}`, ordered by degree as in the record; the word with the
index `i` is `TruncatedFreeMagmaAlgebras.word k d i`. -/
noncomputable def TruncatedFreeMagmaAlgebras.basis (k d : ℕ) (R : Type*) [CommRing R] :
    Basis (Fin (TruncatedFreeMagmaAlgebras.dim k d)) R (TruncatedFreeMagmaAlgebras k d R) :=
  StructAlg.basis

end Catalogue
