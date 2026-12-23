import Catalogue.Support.HopfQuiverLocal
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists

/-! The cohomology algebras of the Grassmannians and their maps: O000121 (Grassmannian cohomology
algebras), M000321 (Grassmannian cohomology multiplication), and M000680 (Grassmannian cohomology
squaring).

The algebra `H^*(Gr(k, n); R)` has the basis `σ_λ` for the partitions `λ` with at most `k` parts,
each at most `n - k`, ordered by the size `|λ|` and then in reverse lexicographic order (larger
partitions first), and the product `σ_λ σ_μ := ∑_ν c^ν_{λμ} σ_ν` with the Littlewood-Richardson
coefficients. A partition is written as the list of its `k` parts, padded with zeros. The partitions
are those of the `k`-element subsets `{s_1 < ⋯ < s_k}` of `{0, …, n - 1}`, through
`λ_i := s_{k+1-i} - (k - i)`, so there are `binom(n, k)` of them (`length_partitions`). The
coefficient `c^ν_{λμ}` is computed by the Littlewood-Richardson rule, as the number of semistandard
fillings of the skew shape `ν/λ` with content `μ` whose reverse reading word is a lattice word
(`GrassmannianCohomologyAlgebras.lrCoeff`); the tests compare these numbers with the coefficients of
products of Schur polynomials computed outside Lean. No `Ring` instance is given: associativity is
not proved here. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module HopfQuiverLocal

namespace GrassmannianCohomologyAlgebras

/-- The partition, as a list of `k` parts, of the subset `s = {s_1 < ⋯ < s_k}` given as an
increasing list: `λ_i := s_{k+1-i} - (k - i)`. -/
def ofSubset (s : List ℕ) : List ℕ :=
  (s.zipIdx.map fun x => x.1 - x.2).reverse

/-- The order of the basis: `λ` comes before `μ` when `|λ| < |μ|`, or `|λ| = |μ|` and `λ` is
lexicographically at least `μ`. -/
def before (lam mu : List ℕ) : Bool :=
  lam.sum < mu.sum || (lam.sum == mu.sum && decide (mu ≤ lam))

/-- The partitions with at most `k` parts, each at most `n - k`, as lists of `k` parts, ordered
by size and then in reverse lexicographic order. -/
def partitions (k n : ℕ) : List (List ℕ) :=
  (((List.range n).sublistsLen k).map ofSubset).insertionSort fun lam mu => before lam mu

/-- There are `binom(n, k)` partitions in the `k × (n - k)` box. -/
theorem length_partitions (k n : ℕ) : (partitions k n).length = n.choose k := by
  rw [partitions, List.length_insertionSort, List.length_map, List.length_sublistsLen,
    List.length_range]

/-- The weakly increasing lists of length `len` with entries in `[lo, hi]`. -/
def incLists : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | len + 1, lo, hi => (List.range' lo (hi + 1 - lo)).flatMap fun x => (incLists len x hi).map (x :: ·)

/-- Reading the entries `w` of a row in the reading order (from right to left), update the counts
of the entries (`cnt`, entry `x` counted at position `x - 1`) and check the lattice condition:
after each entry `x ≥ 2`, there are at least as many entries `x - 1` as entries `x`. -/
def readRow (cnt : List ℕ) : List ℕ → Option (List ℕ)
  | [] => some cnt
  | x :: w =>
    let cnt' := cnt.modify (x - 1) (· + 1)
    if 2 ≤ x ∧ cnt'.getD (x - 2) 0 < cnt'.getD (x - 1) 0 then none else readRow cnt' w

/-- The number of ways to fill the rows `r, r + 1, …` of the skew shape `ν/λ`, the rows above being
filled already, the row above with the entries `above` in the columns from `λ_{r-1}` on: each row
is weakly increasing with entries in `[1, k]`, strictly greater than the entry above it, and the
counts `cnt` of the reverse reading word stay a lattice word; at the end the counts must be `μ`. -/
def fillings (k : ℕ) (mu : List ℕ) : List ℕ → List ℕ → ℕ → List ℕ → List ℕ → ℕ
  | [], [], _, _, cnt => if cnt = mu then 1 else 0
  | l :: lam, v :: nu, lprev, above, cnt =>
    if v < l then 0 else
      ((incLists (v - l) 1 k).filter fun row =>
        (List.range (v - l)).all fun t =>
          let col := l + t
          if lprev ≤ col ∧ col < lprev + above.length then
            decide (above.getD (col - lprev) 0 < row.getD t 0) else true).foldl
        (fun acc row => match readRow cnt row.reverse with
          | some cnt' => acc + fillings k mu lam nu l row cnt'
          | none => acc) 0
  | _, _, _, _, _ => 0

/-- The Littlewood-Richardson coefficient `c^ν_{λμ}` for partitions with `k` parts: the number of
semistandard fillings of `ν/λ` with content `μ` whose reverse reading word is a lattice word, `0`
when `λ` is not contained in `ν`. -/
def lrCoeff (k : ℕ) (lam mu nu : List ℕ) : ℕ :=
  fillings k mu lam nu 0 [] (List.replicate k 0)

/-- The structure constants of `H^*(Gr(k, n); R)` in the basis of Schubert classes: the coefficient
of `σ_ν` in `σ_λ σ_μ` is `c^ν_{λμ}`. -/
def tensor (k n : ℕ) (R : Type*) [CommRing R] : Tensor (n.choose k) (n.choose k) (n.choose k) R :=
  fun a b c => (lrCoeff k ((partitions k n).getD a []) ((partitions k n).getD b [])
    ((partitions k n).getD c []) : R)

end GrassmannianCohomologyAlgebras

/-- The cohomology algebra `H^*(Gr(k, n); R)` of the Grassmannian, over a commutative ring `R`: the
free `R`-module with basis the Schubert classes `σ_λ` for the partitions `λ` in the `k × (n - k)`
box and the product `σ_λ σ_μ := ∑_ν c^ν_{λμ} σ_ν` with the Littlewood-Richardson coefficients. The
record takes `1 ≤ k ≤ n`; the definition also allows `k = 0` and `k > n` (where `binom(n, k) = 0`). -/
abbrev GrassmannianCohomologyAlgebras (k n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  StructAlg R (GrassmannianCohomologyAlgebras.tensor k n R)

/-- The basis of Schubert classes of `H^*(Gr(k, n); R)`: the element with index `a` is `σ_λ` for
`λ := (GrassmannianCohomologyAlgebras.partitions k n).getD a []`. -/
noncomputable def GrassmannianCohomologyAlgebras.basis (k n : ℕ) (R : Type*) [CommRing R] :
    Basis (Fin (n.choose k)) R (GrassmannianCohomologyAlgebras k n R) :=
  StructAlg.basis

/-- Grassmannian cohomology multiplication, the bilinear map with coordinates
`z_ν := ∑_{λ, μ} c^ν_{λμ} x_λ y_μ`. -/
noncomputable def grassmannianCohomologyMultiplication (k n : ℕ) (R : Type*) [CommRing R] :
    GrassmannianCohomologyAlgebras k n R →ₗ[R] GrassmannianCohomologyAlgebras k n R →ₗ[R]
      GrassmannianCohomologyAlgebras k n R :=
  LinearMap.mul R (GrassmannianCohomologyAlgebras k n R)

/-- Grassmannian cohomology squaring: the coordinates `z_ν := ∑_{λ, μ} c^ν_{λμ} x_λ x_μ` of the
square, as polynomials in the coordinates of `x`. -/
noncomputable def grassmannianCohomologySquaring (k n : ℕ) (R : Type*) [CommRing R] :
    Fin (n.choose k) → MvPolynomial (Fin (n.choose k)) R :=
  diagonalPolynomial (GrassmannianCohomologyAlgebras.basis k n R)
    (GrassmannianCohomologyAlgebras.basis k n R) (LinearMap.mul R (GrassmannianCohomologyAlgebras k n R))

end Catalogue
