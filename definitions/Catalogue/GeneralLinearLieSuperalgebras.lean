import Catalogue.Support.LeibnizNilpotent

/-! The general linear Lie superalgebras and their bracket: O000218 (General linear Lie
superalgebras) and M000468 (Supercommutator of the general linear Lie superalgebras).

The superalgebra `𝔤𝔩(m|n)` consists of the `(m + n) × (m + n)` matrices, with the index `i` of
parity `0` for `i ≤ m` and `1` for `i > m` (here the indices `0, …, m + n - 1`, of parity `0` below
`m`), and the matrix unit `E_{ij}` of parity `|i| + |j|`. It is given by its structure constants in
the basis of matrix units in lexicographic order, `E_{ij}` at the index `(i - 1)(m + n) + j - 1`,
computed as the coordinates of the supercommutators of these matrices, and its product is the
bracket. Mathlib has no class of Lie superalgebras, so no instance encodes the super Jacobi
identity; the type is a nonassociative algebra whose product is the supercommutator. The definitions
accept `m = 0` or `n = 0`, where the superalgebra is the Lie algebra `𝔤𝔩` of the other block with
the commutator; the record takes `m, n ≥ 1`. -/

namespace Catalogue

open OpenTanuki Module

namespace GeneralLinearLieSuperalgebras

/-- The row `i - 1` of the matrix unit `E_{ij}` at the index `a` in lexicographic order. -/
def row {k : ℕ} (a : Fin (k ^ 2)) : Fin k :=
  ⟨a / k, Nat.div_lt_of_lt_mul (by simpa [sq] using a.2)⟩

/-- The column `j - 1` of the matrix unit `E_{ij}` at the index `a` in lexicographic order. -/
def col {k : ℕ} (a : Fin (k ^ 2)) : Fin k :=
  ⟨a % k, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by simp [h] at a; exact a.elim0)⟩

/-- The parity of an index `i` of `F^{m|n}`: `0` for the first `m` indices and `1` after. -/
def parity (m i : ℕ) : ℕ := if i < m then 0 else 1

/-- The matrix unit `E_{ij}` at the index `a` in lexicographic order. -/
def unit (m n : ℕ) (R : Type*) [CommRing R] (a : Fin ((m + n) ^ 2)) :
    Matrix (Fin (m + n)) (Fin (m + n)) R :=
  Matrix.single (row a) (col a) 1

/-- The parity `|i| + |j| mod 2` of the matrix unit `E_{ij}` at the index `a`. -/
def unitParity (m n : ℕ) (a : Fin ((m + n) ^ 2)) : ℕ :=
  (parity m (row a) + parity m (col a)) % 2

/-- The structure constants of `𝔤𝔩(m|n)`: the coordinates, in the basis of matrix units, of the
supercommutator `[E_a, E_b] := E_a E_b - (-1)^{|E_a||E_b|} E_b E_a` of the matrix units at the
indices `a` and `b`; the coordinate at the index `c` of a matrix is its entry at the position of
`E_c`. -/
def tensor (m n : ℕ) (R : Type*) [CommRing R] :
    Tensor ((m + n) ^ 2) ((m + n) ^ 2) ((m + n) ^ 2) R :=
  fun a b c =>
    (unit m n R a * unit m n R b -
      (-1) ^ (unitParity m n a * unitParity m n b) • (unit m n R b * unit m n R a)) (row c) (col c)

end GeneralLinearLieSuperalgebras

/-- The general linear Lie superalgebra `𝔤𝔩(m|n)` over a field `F`: the `(m + n) × (m + n)` matrices
with the basis of matrix units and the supercommutator `[X, Y] := XY - (-1)^{|X||Y|} YX` of
homogeneous matrices, extended bilinearly, as product. For `m = 0` or `n = 0` it is the Lie algebra
of the other block with the commutator; the record takes `m, n ≥ 1`. -/
abbrev GeneralLinearLieSuperalgebras (m n : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (GeneralLinearLieSuperalgebras.tensor m n F)

/-- The basis of matrix units `E_{ij}` of `𝔤𝔩(m|n)` in lexicographic order. -/
noncomputable def GeneralLinearLieSuperalgebras.basis (m n : ℕ) (F : Type*) [Field F] :
    Basis (Fin ((m + n) ^ 2)) F (GeneralLinearLieSuperalgebras m n F) :=
  StructAlg.basis

/-- The supercommutator of `𝔤𝔩(m|n)`, the bilinear map `(x, y) ↦ [x, y]`, the product of
`GeneralLinearLieSuperalgebras m n F`. -/
noncomputable def generalLinearLieSuperbracket (m n : ℕ) (F : Type*) [Field F] :
    GeneralLinearLieSuperalgebras m n F →ₗ[F] GeneralLinearLieSuperalgebras m n F →ₗ[F]
      GeneralLinearLieSuperalgebras m n F :=
  LinearMap.mul F (GeneralLinearLieSuperalgebras m n F)

end Catalogue
