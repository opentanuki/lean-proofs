import Catalogue.Support.LeibnizNilpotent

/-! The classified nilpotent Lie algebras of small dimension and their bracket: O000213 (Classified
nilpotent Lie algebras of small dimension) and M000463 (Bracket of a classified nilpotent Lie
algebra).

An entry `L_{n,i}(F)` of the classifications is given by a multiplication table on the basis
`x_1, …, x_n`, a list of brackets `[x_j, x_k] := c x_l` with `j < k`, and the algebra is the one
whose structure constants are these brackets extended by antisymmetry; its product is its bracket.
The label of the record is therefore represented by its table `t`. The tables of de Graaf's list for
`n ≤ 6` over fields of characteristic other than two are
`NilpotentLieAlgebrasLieAlgdb.deGraaf n i ε`, with the parameter `ε` of `L_{6,19}(ε)`,
`L_{6,21}(ε)`, `L_{6,22}(ε)`, and `L_{6,24}(ε)`; for example `deGraaf 5 6 0` is the table of
`L_{5,6}`. Schneider's lists in dimensions seven to nine over small fields, and the entries that
LieAlgDB adds in dimension six over fields of characteristic two, are not transcribed, so for them
the table must be given. The type accepts every table, so no Lie ring instance is given; the bracket
is alternating, and the tests check the Jacobi identity on basis elements for every table of de
Graaf's list of dimension at most five and for `L_{6,14}`, `L_{6,16}`, `L_{6,19}(2)`, `L_{6,21}(2)`,
`L_{6,22}(2)`, and `L_{6,24}(2)`. -/

namespace Catalogue

open OpenTanuki Module

namespace NilpotentLieAlgebrasLieAlgdb

/-- The sum of the coefficients `c` of the entries `(j, k, l, c)` of `t` at `(j, k, l)`. -/
def lookup {R : Type*} [CommRing R] (t : List (ℕ × ℕ × ℕ × R)) (j k l : ℕ) : R :=
  ((t.filter fun e => e.1 = j ∧ e.2.1 = k ∧ e.2.2.1 = l).map fun e => e.2.2.2).sum

/-- The structure constants of the Lie algebra with basis `x_1, …, x_n` and the brackets
`[x_j, x_k] := c x_l` listed in `t`, extended by antisymmetry: `x_j` has the index `j - 1`. -/
def tensor (n : ℕ) {R : Type*} [CommRing R] (t : List (ℕ × ℕ × ℕ × R)) : Tensor n n n R :=
  fun a b c => lookup t (a + 1) (b + 1) (c + 1) - lookup t (b + 1) (a + 1) (c + 1)

/-- The multiplication tables of de Graaf's list of nilpotent Lie algebras `L_{n,i}` of dimension
`n ≤ 6`, as brackets `(j, k, l, c)` meaning `[x_j, x_k] := c x_l`, with the parameter `ε` of the
families `L_{6,19}(ε)`, `L_{6,21}(ε)`, `L_{6,22}(ε)`, and `L_{6,24}(ε)`; other labels give the empty
table. -/
def deGraaf {R : Type*} [CommRing R] (n i : ℕ) (ε : R) : List (ℕ × ℕ × ℕ × R) :=
  match n, i with
  | 1, 1 => []
  | 2, 1 => []
  | 3, 1 => []
  | 3, 2 => [(1, 2, 3, 1)]
  | 4, 1 => []
  | 4, 2 => [(1, 2, 3, 1)]
  | 4, 3 => [(1, 2, 3, 1), (1, 3, 4, 1)]
  | 5, 1 => []
  | 5, 2 => [(1, 2, 3, 1)]
  | 5, 3 => [(1, 2, 3, 1), (1, 3, 4, 1)]
  | 5, 4 => [(1, 2, 5, 1), (3, 4, 5, 1)]
  | 5, 5 => [(1, 2, 3, 1), (1, 3, 5, 1), (2, 4, 5, 1)]
  | 5, 6 => [(1, 2, 3, 1), (1, 3, 4, 1), (1, 4, 5, 1), (2, 3, 5, 1)]
  | 5, 7 => [(1, 2, 3, 1), (1, 3, 4, 1), (1, 4, 5, 1)]
  | 5, 8 => [(1, 2, 4, 1), (1, 3, 5, 1)]
  | 5, 9 => [(1, 2, 3, 1), (1, 3, 4, 1), (2, 3, 5, 1)]
  | 6, 1 => []
  | 6, 2 => [(1, 2, 3, 1)]
  | 6, 3 => [(1, 2, 3, 1), (1, 3, 4, 1)]
  | 6, 4 => [(1, 2, 5, 1), (3, 4, 5, 1)]
  | 6, 5 => [(1, 2, 3, 1), (1, 3, 5, 1), (2, 4, 5, 1)]
  | 6, 6 => [(1, 2, 3, 1), (1, 3, 4, 1), (1, 4, 5, 1), (2, 3, 5, 1)]
  | 6, 7 => [(1, 2, 3, 1), (1, 3, 4, 1), (1, 4, 5, 1)]
  | 6, 8 => [(1, 2, 4, 1), (1, 3, 5, 1)]
  | 6, 9 => [(1, 2, 3, 1), (1, 3, 4, 1), (2, 3, 5, 1)]
  | 6, 10 => [(1, 2, 3, 1), (1, 3, 6, 1), (4, 5, 6, 1)]
  | 6, 11 => [(1, 2, 3, 1), (1, 3, 4, 1), (1, 4, 6, 1), (2, 3, 6, 1), (2, 5, 6, 1)]
  | 6, 12 => [(1, 2, 3, 1), (1, 3, 4, 1), (1, 4, 6, 1), (2, 5, 6, 1)]
  | 6, 13 => [(1, 2, 3, 1), (1, 3, 5, 1), (2, 4, 5, 1), (1, 5, 6, 1), (3, 4, 6, 1)]
  | 6, 14 => [(1, 2, 3, 1), (1, 3, 4, 1), (1, 4, 5, 1), (2, 3, 5, 1), (2, 5, 6, 1), (3, 4, 6, -1)]
  | 6, 15 => [(1, 2, 3, 1), (1, 3, 4, 1), (1, 4, 5, 1), (2, 3, 5, 1), (1, 5, 6, 1), (2, 4, 6, 1)]
  | 6, 16 => [(1, 2, 3, 1), (1, 3, 4, 1), (1, 4, 5, 1), (2, 5, 6, 1), (3, 4, 6, -1)]
  | 6, 17 => [(1, 2, 3, 1), (1, 3, 4, 1), (1, 4, 5, 1), (1, 5, 6, 1), (2, 3, 6, 1)]
  | 6, 18 => [(1, 2, 3, 1), (1, 3, 4, 1), (1, 4, 5, 1), (1, 5, 6, 1)]
  | 6, 19 => [(1, 2, 4, 1), (1, 3, 5, 1), (2, 4, 6, 1), (3, 5, 6, ε)]
  | 6, 20 => [(1, 2, 4, 1), (1, 3, 5, 1), (1, 5, 6, 1), (2, 4, 6, 1)]
  | 6, 21 => [(1, 2, 3, 1), (1, 3, 4, 1), (2, 3, 5, 1), (1, 4, 6, 1), (2, 5, 6, ε)]
  | 6, 22 => [(1, 2, 5, 1), (1, 3, 6, 1), (2, 4, 6, ε), (3, 4, 5, 1)]
  | 6, 23 => [(1, 2, 3, 1), (1, 3, 5, 1), (1, 4, 6, 1), (2, 4, 5, 1)]
  | 6, 24 => [(1, 2, 3, 1), (1, 3, 5, 1), (1, 4, 6, ε), (2, 3, 6, 1), (2, 4, 5, 1)]
  | 6, 25 => [(1, 2, 3, 1), (1, 3, 5, 1), (1, 4, 6, 1)]
  | 6, 26 => [(1, 2, 4, 1), (1, 3, 5, 1), (2, 3, 6, 1)]
  | _, _ => []

end NilpotentLieAlgebrasLieAlgdb

/-- The classified nilpotent Lie algebra `L_{n,i}(F)` over a field `F` with the multiplication table
`t`: the Lie algebra with basis `x_1, …, x_n` and the brackets `[x_j, x_k] := c x_l` of the entries
`(j, k, l, c)` of `t`, extended by antisymmetry, the product of this type. -/
abbrev NilpotentLieAlgebrasLieAlgdb (n : ℕ) (F : Type*) [Field F] (t : List (ℕ × ℕ × ℕ × F)) :
    Type _ :=
  StructAlg F (NilpotentLieAlgebrasLieAlgdb.tensor n t)

/-- The basis `x_1, …, x_n` of `L_{n,i}(F)`. -/
noncomputable def NilpotentLieAlgebrasLieAlgdb.basis (n : ℕ) (F : Type*) [Field F]
    (t : List (ℕ × ℕ × ℕ × F)) : Basis (Fin n) F (NilpotentLieAlgebrasLieAlgdb n F t) :=
  StructAlg.basis

/-- The bracket of `L_{n,i}(F)` is alternating. -/
theorem NilpotentLieAlgebrasLieAlgdb.mul_self (n : ℕ) (F : Type*) [Field F]
    (t : List (ℕ × ℕ × ℕ × F)) (x : NilpotentLieAlgebrasLieAlgdb n F t) : x * x = 0 :=
  StructAlg.mul_self_of_tensor (fun a b c => by simp only [tensor]; ring)
    (fun a c => by simp only [tensor, sub_self]) x

/-- The bracket of `L_{n,i}(F)`, the bilinear map `(x, y) ↦ [x, y]`, the product of
`NilpotentLieAlgebrasLieAlgdb n F t`. -/
noncomputable def nilpotentLieAlgdbBracket (n : ℕ) (F : Type*) [Field F]
    (t : List (ℕ × ℕ × ℕ × F)) :
    NilpotentLieAlgebrasLieAlgdb n F t →ₗ[F] NilpotentLieAlgebrasLieAlgdb n F t →ₗ[F]
      NilpotentLieAlgebrasLieAlgdb n F t :=
  LinearMap.mul F (NilpotentLieAlgebrasLieAlgdb n F t)

end Catalogue
