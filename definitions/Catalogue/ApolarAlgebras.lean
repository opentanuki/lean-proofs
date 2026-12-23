import Catalogue.Support.HopfQuiverLocal
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.BigOperators.Intervals

/-! The apolar algebras and their maps: O000120 (Apolar algebras), M000320 (Apolar algebra
multiplication), M000679 (Apolar algebra squaring), M001008 (Apolar algebra multiplication for the
generic Hafnian), M001009 (Apolar algebra multiplication for the generic determinant), and M001010
(Apolar algebra multiplication for the generic permanent).

Let `S := K[x_1, …, x_r]` act on `K[y_1, …, y_r]` by letting `x_i` act as `∂/∂y_i`, and write
`θ ∘ F` for the action of `θ` on a polynomial `F`. The apolar algebra is `A_F := S/Ann(F)`. As in
the record, its basis consists of the monomials `x^α` such that `x^α ∘ F` is not in the span of the
`x^β ∘ F` with `x^β` smaller than `x^α` in the graded reverse lexicographic order with
`x_1 > ⋯ > x_r`, listed in increasing order from `1`, and the product of two basis elements `x^α` and
`x^γ` is the unique combination `∑_β c_β x^β` of basis elements with
`(x^α x^γ) ∘ F = ∑_β c_β x^β ∘ F`.

Here both are computed by Gaussian elimination. The monomials `x^α` of degree at most `D`, the total
degree of `F`, are taken in increasing order, and `x^α ∘ F` is written by its coordinates at the
monomials `y^μ` of degree at most `D`; this suffices, since `x^α ∘ F = 0` when `|α| > D`. A monomial
is kept when the residual of `x^α ∘ F` after reduction by the rows kept so far is not zero, and then
the residual, scaled to have entry `1` at its first nonzero position, becomes a new row. Each row
records its expression in the vectors `x^β ∘ F` of the kept monomials, so that reducing
`(x^α x^γ) ∘ F` by the rows gives the coefficients `c_β`. The tests compare the basis and the
products with those computed outside Lean from a Gröbner basis of `Ann(F)`.

The record takes `K` of characteristic `0` and `F ≠ 0`. The definitions are given for every field
`K` with decidable equality and every `F`; for `F = 0` the algebra is `0`. No `Ring` instance is
given: that the products are associative, which holds because they are those of `S/Ann(F)`, is not
proved here. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module HopfQuiverLocal

namespace ApolarAlgebras

/-- The exponent vectors of the monomials of degree `d` in `r` variables, as lists of length `r`,
in increasing graded reverse lexicographic order with `x_1 > ⋯ > x_r`: by the exponent of `x_r`,
decreasing, and then in the same order in `x_1, …, x_(r-1)`. -/
def compositions : ℕ → ℕ → List (List ℕ)
  | 0, d => if d = 0 then [[]] else []
  | r + 1, d =>
    (List.range (d + 1)).reverse.flatMap fun a => (compositions r (d - a)).map (· ++ [a])

/-- The exponent vectors of the monomials of degree at most `D` in `r` variables, in increasing
graded reverse lexicographic order. -/
def monomials (r D : ℕ) : List (List ℕ) :=
  (List.range (D + 1)).flatMap (compositions r)

/-- The coefficient of `y^μ` in `F`, for an exponent vector `μ` given as a list. -/
noncomputable def coeffFn (r : ℕ) {K : Type*} [Field K] (F : MvPolynomial (Fin r) K)
    (μ : List ℕ) : K :=
  F.coeff (Finsupp.equivFunOnFinite.symm fun i => μ.getD i 0)

/-- The coordinates of `x^α ∘ F` at the monomials `y^μ` of `ms`, for the polynomial `F` with the
coefficients `c`: the coefficient of `y^μ` is `(∏_i (μ_i + α_i)! / μ_i!) c(μ + α)`. -/
def derivative {K : Type*} [Field K] (c : List ℕ → K) (ms : List (List ℕ)) (α : List ℕ) :
    List K :=
  ms.map fun μ =>
    (List.zipWith (fun m a => ((m + a).descFactorial a : K)) μ α).prod * c (List.zipWith (· + ·) μ α)

/-- The sum of two coordinate lists, the shorter one padded with zeros. -/
def addPad {K : Type*} [Add K] : List K → List K → List K
  | [], v => v
  | u, [] => u
  | a :: u, b :: v => (a + b) :: addPad u v

/-- The reduction of `v` by the rows `(p, w, e)`, where `w` has entry `1` at `p` and `0` at the
pivots of the earlier rows, and `w = ∑_j e_j b_j` for the vectors `b_j := x^(β_j) ∘ F` of the kept
monomials: subtracting `t w`, with `t` the entry of the current vector at `p`, for each row in turn
gives the residual, and adding `t e` gives coefficients `a_j` with `v = residual + ∑_j a_j b_j`. -/
def reduce {K : Type*} [Field K] (rows : List (ℕ × List K × List K)) (v : List K) :
    List K × List K :=
  rows.foldl (fun s row =>
    let t := s.1.getD row.1 0
    (List.zipWith (fun a b => a - t * b) s.1 row.2.1, addPad s.2 (row.2.2.map (t * ·)))) (v, [])

/-- One step of the elimination, for the monomial `x^α`: when the residual of `x^α ∘ F` is not
zero, `α` is kept and the residual, scaled to have entry `1` at its first nonzero position, is added
as a row, with its expression `x^α ∘ F - ∑_j a_j b_j` in the vectors of the kept monomials. -/
def step {K : Type*} [Field K] [DecidableEq K] (c : List ℕ → K) (ms : List (List ℕ))
    (s : List (List ℕ) × List (ℕ × List K × List K)) (α : List ℕ) :
    List (List ℕ) × List (ℕ × List K × List K) :=
  let res := reduce s.2 (derivative c ms α)
  match res.1.findIdx? (fun a => decide (a ≠ 0)) with
  | none => s
  | some p =>
    let t := (res.1.getD p 0)⁻¹
    (s.1 ++ [α], s.2 ++ [(p, res.1.map (t * ·),
      (addPad (res.2.map (- ·)) (List.replicate s.1.length 0 ++ [1])).map (t * ·))])

/-- The elimination over the monomials of degree at most `D` in increasing order: the exponent
vectors of the basis monomials, in increasing order, and the rows. -/
def elimination {K : Type*} [Field K] [DecidableEq K] (r D : ℕ) (c : List ℕ → K) :
    List (List ℕ) × List (ℕ × List K × List K) :=
  (monomials r D).foldl (step c (monomials r D)) ([], [])

/-- The exponent vectors of the basis monomials, in increasing graded reverse lexicographic order,
for the polynomial with the coefficients `c` and total degree at most `D`. -/
def standardMonomials {K : Type*} [Field K] [DecidableEq K] (r D : ℕ) (c : List ℕ → K) :
    List (List ℕ) :=
  (elimination r D c).1

/-- The products of the basis monomials: the entry `(i, j)` lists the coordinates `c_β` of the
product of the basis monomials `i` and `j`, with `(x^α x^γ) ∘ F = ∑_β c_β x^β ∘ F`. -/
def table {K : Type*} [Field K] [DecidableEq K] (r D : ℕ) (c : List ℕ → K) : List (List (List K)) :=
  let s := elimination r D c
  s.1.map fun α => s.1.map fun γ =>
    let a := (reduce s.2 (derivative c (monomials r D) (List.zipWith (· + ·) α γ))).2
    (List.range s.1.length).map fun k => a.getD k 0

/-- The coefficient of the basis monomial `w` in the product of the basis monomials `u` and `v`. -/
def entry {K : Type*} [Field K] [DecidableEq K] (r D : ℕ) (c : List ℕ → K) (u v w : ℕ) : K :=
  (((table r D c).getD u []).getD v []).getD w 0

/-- The dimension of `A_F`, the number of basis monomials. -/
noncomputable def dim (r : ℕ) (K : Type*) [Field K] [DecidableEq K] (F : MvPolynomial (Fin r) K) :
    ℕ :=
  (standardMonomials r F.totalDegree (coeffFn r F)).length

/-- The structure constants of `A_F` in the basis of standard monomials. -/
noncomputable def tensor (r : ℕ) (K : Type*) [Field K] [DecidableEq K] (F : MvPolynomial (Fin r) K) :
    Tensor (dim r K F) (dim r K F) (dim r K F) K :=
  fun u v w => entry r F.totalDegree (coeffFn r F) u v w

/-- The exponent vector `α` of the basis monomial `x^α` with index `u`. -/
noncomputable def basisMonomial (r : ℕ) (K : Type*) [Field K] [DecidableEq K]
    (F : MvPolynomial (Fin r) K) (u : Fin (dim r K F)) : Fin r → ℕ :=
  fun i => ((standardMonomials r F.totalDegree (coeffFn r F)).getD u []).getD i 0

/-- The number of pairs `(a, b)` with `a < b < n` and `a < i`, the position of the first pair
`(i, i + 1)` in the lexicographic order. -/
def pairOffset (n i : ℕ) : ℕ := ∑ a ∈ range i, (n - 1 - a)

/-- There are `n(n - 1)/2` pairs `(a, b)` with `a < b < n`. -/
theorem pairOffset_n (n : ℕ) : pairOffset n n = n * (n - 1) / 2 := by
  rw [pairOffset, ← Finset.sum_range_id]
  exact Finset.sum_range_reflect (fun a => a) n

/-- The position `pairOffset n i + (j - i - 1)` of the pair `(i, j)` with `i < j < n` in the
lexicographic order is less than `n(n - 1)/2`. -/
theorem pairOffset_add_lt {n i j : ℕ} (hij : i < j) (hj : j < n) :
    pairOffset n i + (j - i - 1) < n * (n - 1) / 2 := by
  have h1 : pairOffset n i + (j - i - 1) < pairOffset n (i + 1) := by
    rw [pairOffset, pairOffset, Finset.sum_range_succ]
    omega
  have h2 : pairOffset n (i + 1) ≤ pairOffset n n :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
  rw [← pairOffset_n]
  omega

/-- The variable `y_ij` of the generic symmetric `n × n` matrix, for `i < j`, at its position in the
lexicographic order of the pairs `(i, j)` with `i < j`. -/
def pairVar (n : ℕ) (i j : Fin n) (h : i < j) : Fin (n * (n - 1) / 2) :=
  ⟨pairOffset n i + (j - i - 1), pairOffset_add_lt h j.2⟩

end ApolarAlgebras

/-- The apolar algebra `A_F := S/Ann(F)` of a polynomial `F` in `K[y_1, …, y_r]`, for
`S := K[x_1, …, x_r]` acting by `x_i ↦ ∂/∂y_i`: the algebra with the basis of standard monomials
`x^α` of the module docstring and the products `(x^α x^γ) ∘ F = ∑_β c_β x^β ∘ F`. -/
abbrev ApolarAlgebras (r : ℕ) (K : Type*) [Field K] [DecidableEq K] (F : MvPolynomial (Fin r) K) :
    Type _ :=
  StructAlg K (ApolarAlgebras.tensor r K F)

/-- The basis of `A_F` by the standard monomials in increasing graded reverse lexicographic order
with `x_1 > ⋯ > x_r`; the element with index `u` is `x^α` for `α := basisMonomial r K F u`. -/
noncomputable def ApolarAlgebras.basis (r : ℕ) (K : Type*) [Field K] [DecidableEq K]
    (F : MvPolynomial (Fin r) K) : Basis (Fin (ApolarAlgebras.dim r K F)) K (ApolarAlgebras r K F) :=
  StructAlg.basis

/-- Apolar algebra multiplication `(u, v) ↦ NF(uv)`, the bilinear map of the product of `A_F`. -/
noncomputable def apolarAlgebraMultiplication (r : ℕ) (K : Type*) [Field K] [DecidableEq K]
    (F : MvPolynomial (Fin r) K) :
    ApolarAlgebras r K F →ₗ[K] ApolarAlgebras r K F →ₗ[K] ApolarAlgebras r K F :=
  LinearMap.mul K (ApolarAlgebras r K F)

/-- Apolar algebra squaring `u ↦ NF(uu)`: the coordinates of `u^2` in the basis of standard
monomials, as polynomials in the coordinates of `u`. -/
noncomputable def apolarAlgebraSquaring (r : ℕ) (K : Type*) [Field K] [DecidableEq K]
    (F : MvPolynomial (Fin r) K) :
    Fin (ApolarAlgebras.dim r K F) → MvPolynomial (Fin (ApolarAlgebras.dim r K F)) K :=
  diagonalPolynomial (ApolarAlgebras.basis r K F) (ApolarAlgebras.basis r K F)
    (LinearMap.mul K (ApolarAlgebras r K F))

/-- The Hafnian of the generic symmetric `n × n` matrix, whose entries `y_ij = y_ji` with `i < j`
are the variables in the lexicographic order of the pairs `(i, j)`: the sum over the perfect
matchings of `{0, …, n - 1}`, given as the permutations `σ` with `σ(i) ≠ i` and `σ(σ(i)) = i` for
every `i`, of the products `∏_(i < σ(i)) y_(i σ(i))` of the matched entries. -/
noncomputable def genericHafnian (n : ℕ) (K : Type*) [CommRing K] :
    MvPolynomial (Fin (n * (n - 1) / 2)) K :=
  ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, σ i ≠ i ∧ σ (σ i) = i),
    ∏ i, if h : i < σ i then X (ApolarAlgebras.pairVar n i (σ i) h) else 1

/-- The determinant of the generic `n × n` matrix, whose entries `y_ij` are the `n^2 = n * n`
variables in row-major order, `y_ij` having the index `n i + j`. -/
noncomputable def genericDeterminant (n : ℕ) (K : Type*) [CommRing K] : MvPolynomial (Fin (n * n)) K :=
  (Matrix.of fun i j : Fin n => (X (finProdFinEquiv (i, j)) : MvPolynomial (Fin (n * n)) K)).det

/-- The permanent of the generic `n × n` matrix, whose entries `y_ij` are the `n^2 = n * n`
variables in row-major order, `y_ij` having the index `n i + j`. -/
noncomputable def genericPermanent (n : ℕ) (K : Type*) [CommRing K] : MvPolynomial (Fin (n * n)) K :=
  (Matrix.of fun i j : Fin n => (X (finProdFinEquiv (i, j)) : MvPolynomial (Fin (n * n)) K)).permanent

/-- Apolar algebra multiplication for the Hafnian of the generic symmetric `n × n` matrix, a form
in `r = n(n - 1)/2` variables; the record takes `n` even, and for odd `n` the Hafnian is `0`. -/
noncomputable def genericHafnianApolarMultiplication (n : ℕ) (K : Type*) [Field K] [DecidableEq K] :
    ApolarAlgebras (n * (n - 1) / 2) K (genericHafnian n K) →ₗ[K]
      ApolarAlgebras (n * (n - 1) / 2) K (genericHafnian n K) →ₗ[K]
        ApolarAlgebras (n * (n - 1) / 2) K (genericHafnian n K) :=
  apolarAlgebraMultiplication (n * (n - 1) / 2) K (genericHafnian n K)

/-- Apolar algebra multiplication for the determinant of the generic `n × n` matrix, a form in
`r = n^2` variables. -/
noncomputable def genericDeterminantApolarMultiplication (n : ℕ) (K : Type*) [Field K]
    [DecidableEq K] :
    ApolarAlgebras (n * n) K (genericDeterminant n K) →ₗ[K]
      ApolarAlgebras (n * n) K (genericDeterminant n K) →ₗ[K]
        ApolarAlgebras (n * n) K (genericDeterminant n K) :=
  apolarAlgebraMultiplication (n * n) K (genericDeterminant n K)

/-- Apolar algebra multiplication for the permanent of the generic `n × n` matrix, a form in
`r = n^2` variables. -/
noncomputable def genericPermanentApolarMultiplication (n : ℕ) (K : Type*) [Field K]
    [DecidableEq K] :
    ApolarAlgebras (n * n) K (genericPermanent n K) →ₗ[K]
      ApolarAlgebras (n * n) K (genericPermanent n K) →ₗ[K]
        ApolarAlgebras (n * n) K (genericPermanent n K) :=
  apolarAlgebraMultiplication (n * n) K (genericPermanent n K)

end Catalogue
