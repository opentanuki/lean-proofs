import Catalogue.Support.Combinatorial

/-! The Terwilliger algebras of the Hamming schemes and their maps: O000284 (Terwilliger algebras of
the Hamming schemes), M000534 (Multiplication of the Terwilliger algebras of the Hamming schemes),
M000867 (Hamming Terwilliger algebra squaring), M000868 (Hamming Terwilliger algebra commutator),
and M000910 (Hamming Terwilliger algebra anti-involution).

The words of length `n` over `{0, …, q - 1}` are lists of natural numbers. For words `u` and `v`,
the list `[i, j, t, p]` records `|S(u)| = i`, `|S(v)| = j`, `|S(u) ∩ S(v)| = t`, and `|{k : u_k =
v_k ≠ 0}| = p`, so that `M^{t,p}_{i,j}` has entry `1` at `(u, v)` exactly when the list of `(u, v)`
is `[i, j, t, p]`. The basis is the nonzero matrices `M^{t,p}_{i,j}`, those whose list occurs for
some pair of words; as in the record, they are ordered lexicographically by `(i, j, t, p)`. Their
number, `C(n + 3, 3)` for `q = 2` and `C(n + 4, 4)` for `q ≥ 3`, is proved for `n ≤ 2` and
`q = 2, 3` (`length_quads`), not in general. The coefficient of `M_c` in the product `M_a M_b` is
the entry of the product at a representative pair `(u, v)` of `M_c`, the first pair of words in
lexicographic order whose list is that of `M_c`: the number of words `w` with `(u, w)` in `M_a` and
`(w, v)` in `M_b`. The record asks for `q ≥ 2`, which is the hypothesis `2 ≤ q`. No ring or algebra
instance is given: associativity, which holds because the products are those of matrices, is not
proved. -/

namespace Catalogue

open OpenTanuki Module

namespace HammingTerwilligerAlgebras

/-- The size `|S(u)|` of the support of a word `u`, its number of nonzero letters. -/
def suppSize (u : List ℕ) : ℕ :=
  (u.filter (· != 0)).length

/-- The parameters `[i, j, t, p]` of a pair of words: `i := |S(u)|`, `j := |S(v)|`,
`t := |S(u) ∩ S(v)|`, and `p := |{k : u_k = v_k ≠ 0}|`. -/
def params (u v : List ℕ) : List ℕ :=
  [suppSize u, suppSize v, ((List.zipWith (fun a b => a != 0 && b != 0) u v).filter id).length,
    ((List.zipWith (fun a b => a != 0 && a == b) u v).filter id).length]

/-- The pairs of words of length `n` over `{0, …, q - 1}`, in lexicographic order. -/
def wordPairs (n q : ℕ) : List (List ℕ × List ℕ) :=
  (words (List.range q) n).flatMap fun u => (words (List.range q) n).map fun v => (u, v)

/-- The parameters `[i, j, t, p]` of the nonzero matrices `M^{t,p}_{i,j}`, those that occur for
some pair of words, in lexicographic order. -/
def quads (n q : ℕ) : List (List ℕ) :=
  (words (List.range (n + 1)) 4).filter fun s => (wordPairs n q).any fun uv => params uv.1 uv.2 == s

/-- The first pair of words, in lexicographic order, whose parameters are `s`. -/
def representative (n q : ℕ) (s : List ℕ) : List ℕ × List ℕ :=
  ((wordPairs n q).find? fun uv => params uv.1 uv.2 == s).getD ([], [])

/-- The coefficient of `M_c` in `M_a M_b`: the number of words `w` with `(u, w)` in `M_a` and
`(w, v)` in `M_b` for the representative pair `(u, v)` of `M_c`. -/
def structureConstant (n q a b c : ℕ) : ℕ :=
  let uv := representative n q ((quads n q).getD c [])
  ((words (List.range q) n).filter fun w =>
    params uv.1 w == (quads n q).getD a [] && params w uv.2 == (quads n q).getD b []).length

/-- The structure constants of the Terwilliger algebra in the basis of nonzero matrices
`M^{t,p}_{i,j}`. -/
def tensor (n q : ℕ) (F : Type*) [Field F] :
    Tensor (quads n q).length (quads n q).length (quads n q).length F :=
  fun a b c => (structureConstant n q a b c : F)

/-- For `n ≤ 2` there are `C(n + 3, 3)` nonzero matrices when `q = 2` and `C(n + 4, 4)` when
`q = 3`. -/
theorem length_quads :
    (∀ n < 3, (quads n 2).length = (n + 3).choose 3) ∧
      ∀ n < 3, (quads n 3).length = (n + 4).choose 4 := by
  decide

end HammingTerwilligerAlgebras

/-- The Terwilliger algebra `𝒜_{q,n}` of the Hamming scheme over a field `F`, for an alphabet of
size `q ≥ 2`: the span of the nonzero matrices `M^{t,p}_{i,j}` under matrix multiplication, given by
its structure constants in that basis. The record takes `n ≥ 1`; the definition also accepts
`n = 0`. -/
abbrev HammingTerwilligerAlgebras (n q : ℕ) (_hq : 2 ≤ q) (F : Type*) [Field F] : Type _ :=
  StructAlg F (HammingTerwilligerAlgebras.tensor n q F)

/-- The basis of nonzero matrices `M^{t,p}_{i,j}` of `𝒜_{q,n}`, in the lexicographic order of
`(i, j, t, p)`. -/
noncomputable def HammingTerwilligerAlgebras.basis (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] :
    Basis (Fin (HammingTerwilligerAlgebras.quads n q).length) F
      (HammingTerwilligerAlgebras n q hq F) :=
  StructAlg.basis

/-- The index `a` of a basis matrix of `𝒜_{q,n}`, given as a natural number below the number of
nonzero matrices, which for small `n` and `q` is checked by `decide`. -/
def HammingTerwilligerAlgebras.index (n q a : ℕ)
    (h : a < (HammingTerwilligerAlgebras.quads n q).length := by decide) :
    Fin (HammingTerwilligerAlgebras.quads n q).length :=
  ⟨a, h⟩

/-- Multiplication of the Terwilliger algebra of the Hamming scheme, the bilinear map `(x, y) ↦ xy`
of `𝒜_{q,n}`. The record takes `n ≥ 1`; the definition also accepts `n = 0`. -/
noncomputable def hammingTerwilligerMultiplication (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] :
    HammingTerwilligerAlgebras n q hq F →ₗ[F] HammingTerwilligerAlgebras n q hq F →ₗ[F]
      HammingTerwilligerAlgebras n q hq F :=
  LinearMap.mul F (HammingTerwilligerAlgebras n q hq F)

/-- Squaring in `𝒜_{q,n}`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis of nonzero
matrices as polynomials in the coordinates of `x`. The record takes `n ≥ 1`; the definition also
accepts `n = 0`. -/
noncomputable def hammingTerwilligerSquaring (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] :
    Fin (HammingTerwilligerAlgebras.quads n q).length →
      MvPolynomial (Fin (HammingTerwilligerAlgebras.quads n q).length) F :=
  diagonalPolynomial (HammingTerwilligerAlgebras.basis n q hq F)
    (HammingTerwilligerAlgebras.basis n q hq F)
    (LinearMap.mul F (HammingTerwilligerAlgebras n q hq F))

/-- The commutator of `𝒜_{q,n}`, the bilinear map `(x, y) ↦ xy - yx`. The record takes `n ≥ 1`; the
definition also accepts `n = 0`. -/
noncomputable def hammingTerwilligerCommutator (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] :
    HammingTerwilligerAlgebras n q hq F →ₗ[F] HammingTerwilligerAlgebras n q hq F →ₗ[F]
      HammingTerwilligerAlgebras n q hq F :=
  LinearMap.mul F (HammingTerwilligerAlgebras n q hq F) -
    (LinearMap.mul F (HammingTerwilligerAlgebras n q hq F)).flip

/-- The transpose `x^T := ∑ x^{t,p}_{i,j} M^{t,p}_{j,i}` on `𝒜_{q,n}`: the linear map that sends
each basis matrix `M^{t,p}_{i,j}` to the sum of the basis matrices with parameters `(j, i, t, p)`,
which is `M^{t,p}_{j,i}`. The record takes `n ≥ 1`; the definition also accepts `n = 0`. -/
noncomputable def hammingTerwilligerAntiInvolution (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] :
    HammingTerwilligerAlgebras n q hq F →ₗ[F] HammingTerwilligerAlgebras n q hq F :=
  basisRelabel (HammingTerwilligerAlgebras.basis n q hq F) fun a c =>
    let s := (HammingTerwilligerAlgebras.quads n q).getD a []
    [s.getD 1 0, s.getD 0 0, s.getD 2 0, s.getD 3 0] ==
      (HammingTerwilligerAlgebras.quads n q).getD c []

end Catalogue
