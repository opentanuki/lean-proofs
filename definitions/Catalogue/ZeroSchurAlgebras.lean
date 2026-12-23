import Catalogue.SchurAlgebras

/-! The 0-Schur algebras and their maps: O000264 (0-Schur algebras), M000514 (0-Schur
multiplication), M000814 (0-Schur algebra squaring), and M000815 (0-Schur algebra commutator).

The basis `e_A` is indexed by the `n × n` matrices `A` of nonnegative integers with entry sum `r`,
written row by row as in `Catalogue.SchurAlgebras`; as in the record, they are ordered
lexicographically by their lists of entries (`SchurAlgebras.matrices`). For a pair of flags
`(F, F')` in the orbit `A`, the dimension of `F_i ∩ F'_j` is the sum of the entries of `A` in its
first `i` rows and first `j` columns. The matrix `A * B` is computed from the intersection
dimensions `dim(F_i ∩ F''_l) := max_j (dim(F_i ∩ F'_j) + dim(F'_j ∩ F''_l) - dim F'_j)`. That these
are the intersection dimensions of the open orbit is not proved here; the tests check `A * B`
against the open orbits computed from the flags over `F_2` for `n, r ≤ 3`. The algebra is given by
the structure constants `e_A e_B := e_{A * B}` when the column sums of `A` equal the row sums of `B`
and `0` otherwise. No ring or algebra instance is given, since the associativity of this product is
not proved. -/

namespace Catalogue

open OpenTanuki Module

namespace ZeroSchurAlgebras

/-- The sum of the entries of the `n × n` matrix `A`, written row by row, in its first `i` rows
and first `j` columns: `dim(F_i ∩ F'_j)` for a pair of flags in the orbit `A`. -/
def corner (n : ℕ) (A : List ℕ) (i j : ℕ) : ℕ :=
  ((List.range i).flatMap fun k => (List.range j).map fun l => A.getD (n * k + l) 0).sum

/-- The row sums of an `n × n` matrix written row by row, the type of the first flag. -/
def rowSums (n : ℕ) (A : List ℕ) : List ℕ :=
  (List.range n).map fun i => ((List.range n).map fun j => A.getD (n * i + j) 0).sum

/-- The column sums of an `n × n` matrix written row by row, the type of the second flag. -/
def colSums (n : ℕ) (A : List ℕ) : List ℕ :=
  (List.range n).map fun j => ((List.range n).map fun i => A.getD (n * i + j) 0).sum

/-- The numbers `max_j (dim(F_i ∩ F'_j) + dim(F'_j ∩ F''_l) - dim F'_j)` for flag pairs `(F, F')`
in the orbit `A` and `(F', F'')` in the orbit `B`, taken as the intersection dimensions
`dim(F_i ∩ F''_l)` of the open orbit; the term `j = 0` is `0`. -/
def genericCorner (n : ℕ) (A B : List ℕ) (i l : ℕ) : ℕ :=
  ((List.range (n + 1)).map fun j => corner n A i j + corner n B j l - corner n A n j).foldr max 0

/-- The matrix `A * B` of the open orbit among the composites of flag pairs in the orbits `A` and
`B`, written row by row: its entry `(i, l)` is recovered from the numbers `genericCorner` by
inclusion and exclusion. -/
def star (n : ℕ) (A B : List ℕ) : List ℕ :=
  (List.range n).flatMap fun i => (List.range n).map fun l =>
    genericCorner n A B (i + 1) (l + 1) + genericCorner n A B i l - genericCorner n A B i (l + 1) -
      genericCorner n A B (i + 1) l

/-- The structure constants of `S_0(n, r)` in the basis `e_A`: `e_A e_B := e_{A * B}` when the
column sums of `A` equal the row sums of `B`, and `0` otherwise. -/
def tensor (n r : ℕ) (F : Type*) [Field F] :
    Tensor (SchurAlgebras.matrices n r).length (SchurAlgebras.matrices n r).length
      (SchurAlgebras.matrices n r).length F :=
  fun a b c =>
    let A := (SchurAlgebras.matrices n r).getD a []
    let B := (SchurAlgebras.matrices n r).getD b []
    if colSums n A = rowSums n B ∧ star n A B = (SchurAlgebras.matrices n r).getD c [] then 1
    else 0

end ZeroSchurAlgebras

/-- The 0-Schur algebra `S_0(n, r)` over a field `F`: the algebra with basis `e_A` for the `n × n`
matrices `A` of nonnegative integers with entry sum `r`, the orbits of pairs of `n`-step flags in an
`r`-dimensional space, and product `e_A e_B := e_{A * B}` when the column sums of `A` equal the row
sums of `B` and `0` otherwise. The record takes `n, r ≥ 1`; the definition also accepts `n = 0` and
`r = 0`. -/
abbrev ZeroSchurAlgebras (n r : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (ZeroSchurAlgebras.tensor n r F)

/-- The basis `e_A` of `S_0(n, r)`, in the lexicographic order of the entries of the matrices `A`
read row by row. -/
noncomputable def ZeroSchurAlgebras.basis (n r : ℕ) (F : Type*) [Field F] :
    Basis (Fin (SchurAlgebras.matrices n r).length) F (ZeroSchurAlgebras n r F) :=
  StructAlg.basis

/-- 0-Schur multiplication, the bilinear map `(x, y) ↦ xy` of `S_0(n, r)`. The record takes
`n, r ≥ 1`; the definition also accepts `n = 0` and `r = 0`. -/
noncomputable def zeroSchurMultiplication (n r : ℕ) (F : Type*) [Field F] :
    ZeroSchurAlgebras n r F →ₗ[F] ZeroSchurAlgebras n r F →ₗ[F] ZeroSchurAlgebras n r F :=
  LinearMap.mul F (ZeroSchurAlgebras n r F)

/-- Squaring in `S_0(n, r)`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis `e_A` as
polynomials in the coordinates of `x`. The record takes `n, r ≥ 1`; the definition also accepts
`n = 0` and `r = 0`. -/
noncomputable def zeroSchurSquaring (n r : ℕ) (F : Type*) [Field F] :
    Fin (SchurAlgebras.matrices n r).length →
      MvPolynomial (Fin (SchurAlgebras.matrices n r).length) F :=
  diagonalPolynomial (ZeroSchurAlgebras.basis n r F) (ZeroSchurAlgebras.basis n r F)
    (LinearMap.mul F (ZeroSchurAlgebras n r F))

/-- The commutator of `S_0(n, r)`, the bilinear map `(x, y) ↦ xy - yx`. The record takes `n, r ≥ 1`;
the definition also accepts `n = 0` and `r = 0`. -/
noncomputable def zeroSchurCommutator (n r : ℕ) (F : Type*) [Field F] :
    ZeroSchurAlgebras n r F →ₗ[F] ZeroSchurAlgebras n r F →ₗ[F] ZeroSchurAlgebras n r F :=
  LinearMap.mul F (ZeroSchurAlgebras n r F) - (LinearMap.mul F (ZeroSchurAlgebras n r F)).flip

end Catalogue
