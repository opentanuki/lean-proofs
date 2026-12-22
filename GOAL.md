# Goal and working rules

This repository holds Lean proofs of results in the Open TANUKI catalogue, built on the shared
library `OpenTanuki` in `lean/`. The goal of the current work is to extend that library with the
core theorems of algebraic complexity theory listed below, so that proofs of catalogue results can
apply them instead of repeating their arguments, and to prove catalogue results in `results/`.

## What the library contains

Each module states in its docstring what it proves. Read the relevant modules before writing new
code, and reuse their definitions rather than introducing parallel ones.

| Module | Contents |
| --- | --- |
| `Tensor/Basic`, `Tensor/Rank` | Coordinate tensors `Tensor m n k R`, `Vec`, `dot`, `Tensor.eval`, `Tensor.pure`, `swap`, `cycle`; `Decomposition`, `HasDecomposition`, `tensorRank` and its basic lemmas |
| `Tensor/Transform` | Linear maps on each mode (`mapFirst`, `mapSecond`, `mapThird`, `transform`), `reindex`, `IsRestriction`, `Equivalent`, monotonicity and invariance of rank |
| `Tensor/Sum`, `Tensor/Kronecker` | `directSum`, `kron`, the unit tensor, subadditivity and submultiplicativity of rank |
| `Tensor/Flattening` | `flatFirst`, `flatSecond`, `flatThird`, `FlatteningMethod`, minor certificates `le_rank_of_det_submatrix_ne_zero`, `IsConcise` |
| `Tensor/Koszul` | The Koszul flattening with p = 1 and its bound with factor m − 1 |
| `Tensor/Substitution` | The killed-terms lemma and the substitution method in all three modes |
| `Border/Basic`, `Border/Transform` | Border rank as the secant ideal (`BorderRankLE`, `borderRank`), monotonicity under restriction and cycling |
| `Border/Degeneration`, `Border/Specialization` | Polynomial and Laurent degenerations and their closure under sums and Kronecker products; the valuative form |
| `Border/Flattening` | `NaturalFlattening`: flattening and Koszul minors as border rank bounds |
| `Bilinear`, `Algebra/Structure` | `bilinearTensor`, `bilinearRank`, basis independence; `structureTensor`, `algebraRank`, isomorphism invariance, retracts, products of algebras |
| `Polynomial/Waring` | `WaringDecomposition`, `waringRank`, catalecticants and the catalecticant bound in every characteristic |
| `Standard/*` | ⟨m,n,p⟩ with `eval_matMul`, the exponent ω, polynomial multiplication, cyclic and dyadic convolution, Walsh-Hadamard, twisted group algebras, Cayley-Dickson algebras, quotients R[x]/(f) |
| `Complexity/StraightLine` | Straight-line programs with formal semantics, `Costs`, `Computes`, `complexity`, multiplicative and total complexity |
| `Complexity/Division` | Straight-line programs with divisions over rational functions, `Defined`, towers, homogeneity and gate bounds, the pole-count lemma |
| `Complexity/Dyadic`, `Complexity/Pareto` | Dyadic circuits and programs; `IsFront`, `ParetoOptimal`, `OptimalTotal` |

## Theorems to add

The following results would make catalogue proofs shorter and more uniform. Each should be stated
in the generality of the literature, over fields or commutative rings as the mathematics allows, in
terms of the existing definitions.

### Tier 0: infrastructure

- **Integer-minor transfer.** A flattening or Koszul bound proved by one nonzero integer minor holds
  over every field in which that integer is nonzero, so that a single certificate covers ℚ, ℝ, ℂ, and
  the admissible finite fields.
- **Rank certificates by inverses.** A submatrix together with an exhibited inverse, checked by
  matrix multiplication, certifies a lower bound on rank, which scales to matrices for which
  determinant computation is too slow.
- **Sparse decomposition checker.** A verified checker for decompositions with hundreds of terms and
  sparse integer or rational factors, such as the schemes in
  `/hdd/math/opentanuki/.algebra-search/sources/orly-schemes/`, whose soundness theorem produces a
  `Decomposition` without term-by-term proofs.

### Tier 1: classical structure theorems

- **Multiplicative complexity and rank.** For a bilinear map, the multiplicative complexity `C`
  satisfies `C ≤ R ≤ 2C`, in the models of `Complexity/StraightLine`.
- **Strassen's division elimination.** Over an infinite field, divisions do not decrease the number
  of nonscalar operations needed to compute polynomials, linking `Complexity/Division` to
  `Complexity/StraightLine`.
- **Taylor and homogenization lemmas.** The degree-two Strassen bound: the quadratic parts of the
  values of a program lie in the span of products of linear forms indexed by its nonscalar
  operations.
- **de Groote's bound.** A division algebra of dimension n has rank at least 2n − 1.
- **Wedderburn and Chinese remainder reductions.** Semisimple algebras and polynomial quotients split
  into products of simple factors, with the corresponding rank bounds through `Algebra/Structure`.
- **Fourier transforms of group algebras.** Over ℂ, Maschke's theorem and the isomorphism
  ℂ[G] ≅ ⊕ M_{d_i}(ℂ) give rank bounds for group algebras through their matrix blocks.
- **Bini–Capovani–Lotti–Romani.** Border rank r with error degree h implies rank at most
  C(h + 2, 2)·r.
- **Strassen's algorithm and ω ≤ log₂ 7**, through the Kronecker lemmas and `Standard/Exponent`.

### Tier 2: major lower-bound theorems

- **Alder–Strassen.** For a finite-dimensional associative algebra A, R(A) ≥ 2·dim A − t(A), where
  t(A) is the number of maximal two-sided ideals, together with its consequences for polynomial
  quotients and simple algebras.
- **Koszul and Young flattenings of every degree** (Landsberg–Ottaviani), extending
  `Tensor/Koszul` and `Border/Flattening` beyond p = 1.
- **Rank of ⟨2,2,m⟩.** R(⟨2,2,m⟩) = ⌈7m/2⌉ over every field. A short proof of the lower bound by
  Shitov, restated by Yang (arXiv:2609.14393, Section 2), is formalized for the quaternionic inner
  product in the `quaternion-complexity` repository and can be generalized.
- **Bläser's bounds** for ⟨n,m,n⟩ and for square matrices.
- **Morgenstern's bound** on additions for linear maps with bounded coefficients.
- **Baur–Strassen**: computing f and all its partial derivatives costs a constant multiple of
  computing f.

### Tier 3: longer-range results

- The apolarity lemma and the Ranestad–Schreyer cactus bound.
- Strassen's degree bound, which needs Bézout's theorem.
- Chudnovsky–Chudnovsky bounds for finite field extensions, which need Riemann–Roch over finite
  fields.
- Schönhage's τ-theorem, the laser method, and bounds on ω.
- The border rank of ⟨2,2,2⟩.

## Catalogue results

A result proved here lives in `results/<Object>/<Result>/`, with CamelCase directory names that are
also its Lean module path, and is imported from `results/Results.lean`. Copy `templates/result/`:
`Main.lean` states the result, and `result.yml` gives the catalogue result ID, the object ID, and the
full names of the theorems that state the result.

The catalogue records are in `/hdd/math/opentanuki/database`. Every row of the survey
`/hdd/math/opentanuki/.algebra-search/algebras.csv` is assigned to a record with parameter values in
the files of `/hdd/math/opentanuki/opentanuki.com/preview/promoted/`, which give the map that a
result attaches to. `/hdd/math/opentanuki/.algebra-search/easy-formalizations.md` lists results that
the library already covers well, with their local sources.

## Lean style

- Framework code is in the namespace `OpenTanuki` under `lean/OpenTanuki/<Area>/`, and every new
  module is imported from `lean/OpenTanuki.lean`. Result code uses a namespace named after its
  directory, `<Object>.<Result>`.
- A module starts with a docstring of a few sentences stating what the file defines and proves. Main
  definitions and theorems carry a one-sentence docstring saying what they are. Docstrings are
  mathematical statements in plain English with sentences of moderate length, written without
  history, motivation, or commentary on how the proof was found.
- Follow the existing files in naming (`tensorRank_transform_le`, `Decomposition.directSum`),
  argument order, and the use of `variable` blocks with `omit … in` where a section variable is
  unused.
- No `sorry`, `admit`, `native_decide`, `axiom`, or `set_option` that weakens checking. Large finite
  computations use `decide` or verified checkers. Resource limits such as `maxHeartbeats` and
  `maxRecDepth` may be raised to finite values where a proof needs it, scoped with `in` to the one
  declaration that needs them; they are never set to `0`.
- Warnings are errors (`-DwarningAsError=true` in `lakefile.toml`), including unused `simp` arguments
  and unused section variables, so prefer `simp only [...]` with exactly the lemmas used.
- Statements are not weakened to make a proof go through. When a statement cannot be proved, the
  agent reports exactly what remains instead.

## Building

- The server's out-of-memory killer does not work. Run at most one Lean process per agent, and always
  cap it: `LEAN_NUM_THREADS=1 prlimit --as=14000000000 -- lake build <Module>` for a module, or
  `.lake/check.sh <file>` to elaborate one file whose imports are built.
- `python3 code/check_lean.py --jobs 1 --memory 14` builds the three libraries, `OpenTanuki`,
  `Results`, and `Tests`, and audits the axioms of every declaration and of every theorem named in a
  `result.yml`. `--replay` adds a kernel replay. A test that applies a certificate of the framework to
  a concrete tensor goes in `tests/Tests/` and is imported from `tests/Tests.lean`.
- Agents working in parallel use separate copies of the repository so that their Lake builds do not
  collide, and their work is merged back afterwards. A copy can reuse the compiled library by copying
  `.lake/build`.

## What not to change

- Do not edit `README.md`. Its list of results is updated separately.
- Do not write notes, guides, proof write-ups, or other documentation files. The only prose in the
  repository is the docstrings described above and the `result.yml` fields.
- Do not commit or push.
- Do not change existing definitions or theorem statements in the framework without saying so in the
  report, and do not edit files that another agent owns.
- Do not edit the catalogue database, the website, or other repositories.
