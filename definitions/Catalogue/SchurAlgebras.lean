import Catalogue.Support.Combinatorial

/-! The Schur algebras and their maps: O000263 (Schur algebras), M000513 (Schur algebra
multiplication), M000812 (Schur algebra squaring), M000813 (Schur algebra commutator), and M000906
(Schur algebra anti-involution).

The elements of `I = {1, …, n}^r` are the words of length `r` over the letters `0, …, n - 1`, which
stand for `1, …, n`. The orbit of a pair `(i, j)` under the diagonal action of `S_r` is recorded by
the `n × n` matrix whose entry `(a, b)` counts the positions `t` with `i_t = a` and `j_t = b`,
written as the list of its entries row by row; two pairs lie in the same orbit exactly when their
matrices agree. The basis `ξ_A` is indexed by the matrices `A` of nonnegative integers with entry
sum `r`; as in the record, they are ordered lexicographically by their lists of entries. Their
number `C(n^2 + r - 1, r)` is proved for `n = 2, r ≤ 3` and `n = 3, r = 1` (`length_matrices`), not
in general. The representative pair of `A` lists the pairs `(a, b)` row by row, each `A_ab` times.
The algebra is given by the record's structure constants. No ring or algebra instance is given:
associativity, which holds because `S_F(n, r)` is an algebra of endomorphisms, is not proved. -/

namespace Catalogue

open OpenTanuki Module

namespace SchurAlgebras

/-- The matrix of the orbit of the pair `(i, j)` of words: the list, row by row, of the numbers of
positions `t` with `i_t = a` and `j_t = b`, for `0 ≤ a, b < n`. -/
def orbitMatrix (n : ℕ) (i j : List ℕ) : List ℕ :=
  (List.range n).flatMap fun a => (List.range n).map fun b =>
    ((List.zip i j).filter fun p => p.1 == a && p.2 == b).length

/-- The `n × n` matrices of nonnegative integers with entry sum `r`, written row by row, in
lexicographic order. -/
def matrices (n r : ℕ) : List (List ℕ) :=
  (words (List.range (r + 1)) (n * n)).filter fun A => A.sum == r

/-- The representative pair `(i, j)` of the orbit of the matrix `A`: the pairs `(a, b)` listed row
by row, each `A_ab` times. -/
def representative (n : ℕ) (A : List ℕ) : List ℕ × List ℕ :=
  let ps := (List.range n).flatMap fun a => (List.range n).flatMap fun b =>
    List.replicate (A.getD (n * a + b) 0) (a, b)
  (ps.map Prod.fst, ps.map Prod.snd)

/-- The coefficient of `ξ_C` in `ξ_A ξ_B`: the number of `s ∈ I` with `(p, s)` in the orbit of
`A` and `(s, q)` in the orbit of `B`, for the representative pair `(p, q)` of `C`. -/
def structureConstant (n r a b c : ℕ) : ℕ :=
  let pq := representative n ((matrices n r).getD c [])
  ((words (List.range n) r).filter fun s =>
    orbitMatrix n pq.1 s == (matrices n r).getD a [] &&
      orbitMatrix n s pq.2 == (matrices n r).getD b []).length

/-- The structure constants of `S_F(n, r)` in the basis `ξ_A`:
`ξ_A ξ_B = ∑_C #{s ∈ I : (p, s) ∼ A, (s, q) ∼ B} ξ_C` with `(p, q)` a representative of `C`. -/
def tensor (n r : ℕ) (F : Type*) [Field F] :
    Tensor (matrices n r).length (matrices n r).length (matrices n r).length F :=
  fun a b c => (structureConstant n r a b c : F)

/-- The transpose of an `n × n` matrix written row by row. -/
def transpose (n : ℕ) (A : List ℕ) : List ℕ :=
  (List.range n).flatMap fun a => (List.range n).map fun b => A.getD (n * b + a) 0

/-- For `n = 2` and `r ≤ 3`, and for `n = 3` and `r = 1`, there are `C(n^2 + r - 1, r)` matrices. -/
theorem length_matrices :
    (∀ r < 4, (matrices 2 r).length = (2 * 2 + r - 1).choose r) ∧
      (matrices 3 1).length = (3 * 3 + 1 - 1).choose 1 := by
  decide

end SchurAlgebras

/-- The Schur algebra `S_F(n, r) = End_{F S_r}((F^n)^{⊗r})` over a field `F`, with Green's basis
`ξ_A` indexed by the orbits of `S_r` on `I × I`, given by the structure constants `ξ_A ξ_B := ∑_C
#{s ∈ I : (p, s) ∼ A, (s, q) ∼ B} ξ_C`. The record takes `n, r ≥ 1`; the definition also accepts
`n = 0` and `r = 0`. -/
abbrev SchurAlgebras (n r : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (SchurAlgebras.tensor n r F)

/-- The basis `ξ_A` of `S_F(n, r)`, in the lexicographic order of the entries of the matrices `A`
read row by row. -/
noncomputable def SchurAlgebras.basis (n r : ℕ) (F : Type*) [Field F] :
    Basis (Fin (SchurAlgebras.matrices n r).length) F (SchurAlgebras n r F) :=
  StructAlg.basis

/-- The index `a` of a basis element of `S_F(n, r)`, given as a natural number below the number of
matrices, which for small `n` and `r` is checked by `decide`. -/
def SchurAlgebras.index (n r a : ℕ) (h : a < (SchurAlgebras.matrices n r).length := by decide) :
    Fin (SchurAlgebras.matrices n r).length :=
  ⟨a, h⟩

/-- Schur algebra multiplication, the bilinear map `(x, y) ↦ xy` of `S_F(n, r)`. The record takes
`n, r ≥ 1`; the definition also accepts `n = 0` and `r = 0`. -/
noncomputable def schurAlgebraMultiplication (n r : ℕ) (F : Type*) [Field F] :
    SchurAlgebras n r F →ₗ[F] SchurAlgebras n r F →ₗ[F] SchurAlgebras n r F :=
  LinearMap.mul F (SchurAlgebras n r F)

/-- Squaring in `S_F(n, r)`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis `ξ_A` as
polynomials in the coordinates of `x`. The record takes `n, r ≥ 1`; the definition also accepts
`n = 0` and `r = 0`. -/
noncomputable def schurAlgebraSquaring (n r : ℕ) (F : Type*) [Field F] :
    Fin (SchurAlgebras.matrices n r).length →
      MvPolynomial (Fin (SchurAlgebras.matrices n r).length) F :=
  diagonalPolynomial (SchurAlgebras.basis n r F) (SchurAlgebras.basis n r F)
    (LinearMap.mul F (SchurAlgebras n r F))

/-- The commutator of `S_F(n, r)`, the bilinear map `(x, y) ↦ xy - yx`. The record takes `n, r ≥ 1`;
the definition also accepts `n = 0` and `r = 0`. -/
noncomputable def schurAlgebraCommutator (n r : ℕ) (F : Type*) [Field F] :
    SchurAlgebras n r F →ₗ[F] SchurAlgebras n r F →ₗ[F] SchurAlgebras n r F :=
  LinearMap.mul F (SchurAlgebras n r F) - (LinearMap.mul F (SchurAlgebras n r F)).flip

/-- The transpose `x^T := ∑ x_{i,j} ξ_{j,i}` on `S_F(n, r)`: the linear map that sends each `ξ_A` to
the sum of the basis elements `ξ_B` with `B = A^T`, which is `ξ_{A^T}`, since the orbit of `(j, i)`
has the transposed matrix of the orbit of `(i, j)`. The record takes `n, r ≥ 1`; the definition also
accepts `n = 0` and `r = 0`. -/
noncomputable def schurAlgebraAntiInvolution (n r : ℕ) (F : Type*) [Field F] :
    SchurAlgebras n r F →ₗ[F] SchurAlgebras n r F :=
  basisRelabel (SchurAlgebras.basis n r F) fun a c =>
    SchurAlgebras.transpose n ((SchurAlgebras.matrices n r).getD a []) ==
      (SchurAlgebras.matrices n r).getD c []

end Catalogue
