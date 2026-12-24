# Goal: groups, loops, quasigroups, magmas, rings, and fields

The catalogue is growing from algebras to the other finitely generated structures of algebra: groups
(every family of finite simple groups among them), loops, quasigroups, magmas, semigroups, monoids,
quandles, rings, and fields. Each structure gets a page with its Lean definition, its maps, and a
proof graph of its properties, as every algebra now has, and the algebra R[S] of every structure S
that the catalogue records is recorded too, as an object of its own. The work below builds the Lean
infrastructure that these definitions, properties, and complexity results need, and proves the
group-, ring-, and field-theoretic results that they rest on.

The working rules of `GOAL.md` (Lean style, building, and what not to change) apply in full. The
section "Architecture" below is binding: it fixes the representation, location, and name of every
new concept, so that the work does not have to be rewired when the catalogue's definitions, property
proofs, and graphs are built on it. Where a decision there turns out to be unworkable, stop that
item and report why instead of choosing a different design.

A structure enters the catalogue through the multilinear and polynomial maps its operations induce
over a base ring: the product of its algebra, the linear maps of conjugation and inversion on that
algebra, Fourier transforms over a group, the group law of a matrix group in coordinates, and
multiplication, inversion, norm, and trace in a ring or field. New models of computation, such as
straight-line programs inside a group, are out of scope.

## What exists

- **This repository.** The framework `lean/OpenTanuki` (tensors, rank, border rank, straight-line
  programs, programs with division; see `GOAL.md`), and the library `Catalogue` in `definitions/`:
  one definition per catalogue record, with the generic layer `Catalogue/Basic.lean`
  (`StructAlg R T`, the algebra on `Fin d → R` with product `T.eval`; `StructAlg.basis`;
  `structureTensor_basis`; `StructAlg.ring` and `StructAlg.lieRing` from proofs of the axioms;
  `tensorBilin`; `diagonalPolynomial`; `inverseRational`; `monicQuotientBasis`), the group algebras
  `Catalogue.GroupAlgebras G R := MonoidAlgebra R G` with `GroupAlgebras.basis G R e` for an
  enumeration `e : G ≃ Fin N`, and the property layer `Catalogue/Properties/` (`Basic.lean`: the
  predicates `IsUnital`, `IsCommutative`, `IsAssociative`, `IsAlternative`, `IsFlexible`,
  `IsPowerAssociative`, `IsAnticommutative`, `IsLie`, `IsJordan`, `IsDivisionAlgebra`, `IsField`,
  `IsLocal`, `IsFrobenius`, `IsSimple`, `IsSimpleLie`, `IsSemisimple`, `IsSemisimpleLie`,
  `IsNilpotentAlgebra`, `IsNilpotentLie`, most of them stated for any type with `Mul`;
  `Lemmas.lean` and `Transfer.lean`: transfer along `MulEquiv` and injective multiplicative maps,
  and tensor criteria for `StructAlg`). The Cayley-Dickson pilot
  `Properties/CayleyDicksonAlgebras.lean` and its graph
  `/hdd/math/opentanuki/proof-graphs/graphs/cayley-dickson-properties/` show the pattern of a
  property module and its graph.
- **Mathlib** (checked against a recent checkout). It has `alternatingGroup.isSimpleGroup` for every
  n ≥ 5, through the Iwasawa criterion `MulAction.IwasawaStructure.isSimpleGroup`;
  `Matrix.ProjectiveSpecialLinearGroup.rank_two_simple` for PSL₂(F) with |F| ≥ 4; `card_GL_field`;
  the Sylow theorems; `PresentedGroup`; `FreeGroup` with decidable equality; `CoxeterMatrix` and
  `CoxeterSystem`; `DihedralGroup`; `QuaternionGroup`; `MonoidAlgebra` (whose product needs only
  `Mul`, so it covers magma algebras); Maschke's theorem; `IsCyclic`, `Group.IsNilpotent`,
  `IsSolvable`, `IsSimpleGroup`, `IsPGroup`, `Monoid.exponent`; `GaloisField`; `CyclotomicField`;
  `IsCyclotomicExtension`; `NumberField`; `AdjoinRoot`; `GaussianInt` and `Zsqrtd`;
  `LaurentPolynomial` in one variable; noncomputable Smith normal form; and the existence half of the
  structure theorem for finitely generated abelian groups in prime-power form
  (`AddCommGroup.equiv_free_prod_directSum_zmod`). It has no class for quasigroups or loops
  (Mathlib's hierarchy notes say so), nothing on Moufang loops, Latin squares, or sporadic groups, no
  simplicity of PSL_n(q) for n ≥ 3, and no order formulas for SL_n(q) or PSL_n(q).

## Architecture

### Principles

1. **One representation per concept.** Use Mathlib's notion when it has exactly the meaning needed,
   then the existing definitions of `OpenTanuki` and `Catalogue`, and introduce a new definition only
   for a missing concept, with a docstring that says what it is. Never define a second version of a
   concept that already exists (a second tensor type, group class, algebra construction, or property
   predicate), and never wrap a definition only to rename it.
2. **Framework and catalogue are separate.** Generic constructions and theorems, stated for
   abstract types, go in the framework `lean/OpenTanuki/`. Concrete catalogue structures (a named
   group, loop, ring, or field, with its parameters) go in `definitions/Catalogue/`, one module per
   record, and are written later by other agents on top of the framework. The framework never
   defines a concrete catalogue structure; examples for tests go in `tests/Tests/`.
3. **Abstract statements first.** Every theorem is stated for abstract classes (`[Group G]`,
   `[Loop L]`, `[Mul M]`, `[CommRing R]`, `[Field K]`), with the weakest hypotheses the mathematics
   allows. Tables, permutation groups, and computable models are instances, connected to the abstract
   notions by equivalence lemmas; a decision procedure is a means of proving an abstract property of
   a concrete instance, never a replacement for the abstract statement.
4. **Computable carriers, abstract algebras.** Every concrete carrier (a table, a permutation group,
   a finite field model, a finitely generated abelian group) is computable, with `DecidableEq` and
   `Fintype` instances that reduce in the kernel and use no choice in their data. Algebras over a
   base ring may be noncomputable (`MonoidAlgebra` is), but every algebra comes with `_apply` lemmas
   for products of basis elements, so that tests and proofs reduce to computations on the carrier.
5. **Enumerations fix bases.** Every finite structure that a catalogue record uses comes with an
   enumeration `e : S ≃ Fin n`, which is data of the record and fixes the order of every basis built
   from S, exactly as `Catalogue.GroupAlgebras.basis G R e` does now. All bases of algebras of
   structures are `(MonoidAlgebra.basis S R).reindex e` or a `StructAlg` basis, never ad hoc.
6. **Maps in the catalogue's forms.** Maps follow `/hdd/math/opentanuki/.agent-work/LEAN-DEFS-BRIEF.md`:
   a bilinear map is `M →ₗ[R] N →ₗ[R] P`; a polynomial map is `Fin k → MvPolynomial (Fin N) R`, with
   the coordinates of the inputs concatenated in order; a rational map is over a field, in
   `OpenTanuki.StraightLine.Division.RatFun N F`; matrices are flattened row-major. Generic maps are
   defined by the same terms the catalogue already uses (for instance `LinearMap.mul R A` for a
   product), so that the catalogue's definitions and the framework's coincide by `rfl`.
7. **Certificates are data checked by a verified checker.** A computation done outside Lean (a
   Schreier–Sims base and strong generating set, a coset table, conjugacy classes, a factorization)
   is stored as a Lean data module of literals (`Array Nat`, `List (Fin n)`), generated by a script
   in `code/` that is committed with it, and checked by a checker whose soundness theorem is proved
   once in the framework. A concrete theorem is then the soundness theorem applied to
   `by decide +kernel`. Data modules for concrete structures live with the structure that uses them
   (under `definitions/Catalogue/Data/`, later); the framework holds only checkers, soundness
   theorems, and small test data. A check must run under the build cap of `GOAL.md`; measure the
   largest instance each checker handles and report it.
8. **Interfaces first.** Each workstream below first lands its interface module (types, classes,
   instances, main definitions, and the statements of its key lemmas, all proved), and builds on it.
   No workstream changes another's interface; if it needs a change, it reports the need instead.
9. **Names.** Mathlib's naming conventions; classes and structures in UpperCamelCase, predicates
   `Is…`, theorems named by their statement (`isMoufang_of_isBol_of_isFlexible`); one concept per
   file; namespaces as given below.

### Fixed decisions

| Concept | Representation | Location | Name |
| --- | --- | --- | --- |
| Magma | Mathlib's `Mul M`; morphisms `MulHom`, `MulEquiv` | Mathlib | (none new) |
| Semigroup, monoid, group | Mathlib's `Semigroup`, `Monoid`, `Group` | Mathlib | (none new) |
| Quasigroup | class extending `Mul` with divisions `ldiv`, `rdiv` and four axioms | `lean/OpenTanuki/Structures/Quasigroup.lean` | `OpenTanuki.Structures.Quasigroup` |
| Loop | class extending `Quasigroup` and `MulOneClass` | `Structures/Loop.lean` | `OpenTanuki.Structures.Loop` |
| Loop varieties | `Prop`-valued mixin classes on `[Loop L]` | `Structures/LoopVarieties.lean` | `IsMoufangLoop`, `IsLeftBolLoop`, `IsRightBolLoop`, `IsBruckLoop`, `IsIPLoop`, `IsCLoop`, `IsCCLoop`, `IsALoop`, `IsDiassociative` |
| Finite operation table | `structure OpTable (n : ℕ)` with a computable `get : Fin n → Fin n → Fin n` built from a row-major `Array Nat` | `Structures/Table.lean` | `OpenTanuki.Structures.OpTable` |
| Carrier of a table | type synonym `OpTable.Carrier t := Fin n` carrying the table's `Mul` | `Structures/Table.lean` | `OpTable.Carrier` |
| Algebra of a magma | `MonoidAlgebra R M` for `[Mul M]`, basis reindexed by `e` | `Structures/MagmaAlgebra.lean` | `OpenTanuki.Structures.MagmaAlgebra`, `MagmaAlgebra.basis` |
| Its structure tensor | the 0/1 tensor of the operation in the enumeration `e` | `Structures/MagmaAlgebra.lean` | `tableTensor`, `structureTensor_magmaAlgebra_basis` |
| Twisted magma algebra | `StructAlg R (twistTensor e σ)` with σ : M → M → R | `Structures/TwistedAlgebra.lean` | `TwistedMagmaAlgebra` |
| Maps of a group algebra | `LinearMap` and bilinear maps on `MonoidAlgebra R G` | `lean/OpenTanuki/GroupTheory/GroupAlgebra.lean` | `groupAlgebraMul`, `conj`, `conjAction`, `invol`, `commutatorMap`, `fourier` |
| Permutation group from generators | subtype of `Equiv.Perm (Fin n)` given by a generating list and a certificate | `GroupTheory/PermGroup.lean` | `OpenTanuki.GroupTheory.PermGroup` |
| Finite field model | `StructAlg (ZMod p) (quotientTensor f)` with a `Field` instance from an irreducibility certificate | `lean/OpenTanuki/FieldTheory/FiniteFieldModel.lean` | `OpenTanuki.FieldTheory.FFModel` |
| Finitely generated abelian group | `(Fin r → ℤ) × ((i : Fin k) → ZMod (d i))` | `GroupTheory/FGAbelian.lean` | `OpenTanuki.GroupTheory.FGAb r d` |
| Group law in coordinates | `Fin k → MvPolynomial (Fin N) R` or `RatFun` | `GroupTheory/Coordinates/` | `glMulPoly`, `slInvPoly`, … |
| Property predicates for structures | `Prop` definitions wrapping Mathlib where it has the notion | `definitions/Catalogue/Properties/{Groups,Loops,Rings,Fields}.lean` (new files only) | namespace `Catalogue.Properties` |
| Cyclotomic field model | `StructAlg ℚ (quotientTensor (cyclotomic m ℚ))` with power basis 1, ζ, …, ζ^{φ(m)−1}, a `Field` instance, complex conjugation ζ ↦ ζ⁻¹, and an isomorphism with `CyclotomicField m ℚ` | `lean/OpenTanuki/FieldTheory/CyclotomicModel.lean` | `OpenTanuki.FieldTheory.CycModel m` |
| Character table certificate | conjugacy classes (representatives, sizes, an enumeration of each class), power maps, and the table with entries in `CycModel m`, m the exponent of G | `GroupTheory/Characters/Table.lean` | `CharTableCert G` |
| Representation certificate | for each irreducible, matrices over `CycModel m` (or a subfield) for every element or for generators with a presentation | `GroupTheory/Characters/Representation.lean` | `RepCert G` |
| Algebra decomposition certificate | an explicit isomorphism R[S] ≅ ∏ components, given by the images of the basis and the inverse matrix | `Structures/Decomposition.lean` | `DecompositionCert` |
| Representation of a monoid or group | Mathlib's `Representation k G V`; categorical statements through Mathlib's `FDRep k G` and `Rep k G` | Mathlib | (none new) |
| Matrix representation | `G →* Matrix (Fin d) (Fin d) k` with its `Representation k G (Fin d → k)` | `lean/OpenTanuki/RepresentationTheory/Matrix.lean` | `MatrixRep k G d` |
| Equivariant multilinear map | bilinear (and trilinear) maps between representation spaces commuting with the actions | `RepresentationTheory/Equivariant.lean` | `EquivariantBilin`, `Intertwiner` (or Mathlib's, if it has one) |
| Lie algebra representation | Mathlib's `LieModule R L M`; matrix form as a Lie algebra homomorphism into `Matrix (Fin d) (Fin d) R` | `RepresentationTheory/Lie.lean` | `LieMatrixRep R L d` |
| Weights and formal characters | `(Fin l → ℤ) →₀ ℕ` (weight multiset), with the Laurent polynomial it defines | `RepresentationTheory/Weights.lean` | `FormalCharacter l` |
| Affine algebraic group | a subgroup of GL_n cut out by polynomials in the n² entries with integer (or R-) coefficients, with its points over every commutative R-algebra as a `Subgroup (GL (Fin n) S)` | `lean/OpenTanuki/AlgebraicGroups/Basic.lean` | `MatrixAlgGroup R n` |
| Irreducible representations of SU(2) and SO(3) | binary forms of degree 2j over ℚ(i) (on which sl₂ acts by integer matrices) and harmonic polynomials of degree l in x, y, z over ℚ, each with a fixed basis | `RepresentationTheory/SU2.lean`, `SO3.lean` | `SU2Rep j`, `SO3Rep l` |
| Clebsch-Gordan tensor | the equivariant bilinear map V_l × V_m → V_k in the fixed rational bases, and its normalizations | `RepresentationTheory/ClebschGordan.lean` | `clebschGordan l m k`, `CGNormalization` |
| Association scheme | relations partitioning `Fin n × Fin n` with computable intersection numbers, its Bose-Mesner algebra, and its eigenmatrices | `lean/OpenTanuki/Combinatorics/AssociationScheme.lean` | `AssocScheme n` |
| Multiquadratic field model | `StructAlg ℚ T` for ℚ(√a₁, …, √a_k) with a `Field` instance from a certificate | `FieldTheory/MultiquadraticModel.lean` | `MultiQuadModel a` |

The property predicates go into the catalogue's vocabulary, next to `Properties/Basic.lean`, so that
records and graphs use one vocabulary; create only these four new files there, and never edit
`Basic.lean`, `Lemmas.lean`, `Transfer.lean`, or any per-object property module (other agents own
them). The existing predicates already apply to any type with `Mul`, so `IsAssociative L` or
`IsCommutative G` for a loop or a group is stated with them, not with new predicates.

## Tier 0: infrastructure

### Finite structures as tables (`Structures/Table.lean`, `Structures/TableChecks.lean`)

- **The table type.** `OpTable n` stores the table as a row-major `Array Nat` of length n² with a
  proof that every entry is below n, and exposes `get i j : Fin n`. The carrier
  `OpTable.Carrier t := Fin n` gets `Mul`, `DecidableEq`, and `Fintype` instances; never declare a
  `Mul` instance on `Fin n` itself, which already has modular arithmetic. Benchmark the
  representation against `decide +kernel` on tables of order 8, 16, 32, and 64 before building on
  it, and report the timings; if another literal representation is much faster, use it behind the
  same interface.
- **Decidable checks.** Boolean functions on `OpTable n`, each with a theorem equating it to the
  abstract property of `OpTable.Carrier t`: associativity, a two-sided identity (and which element),
  commutativity, the Latin property (rows and columns are permutations), two-sided inverses,
  idempotence, and the defining identities of every loop variety below. The theorems are stated in
  terms of the catalogue's predicates where one exists (`Catalogue.Properties.IsAssociative`, …).
- **From tables to structures.** When the checks pass, the `Semigroup`, `Monoid`, `Group`,
  `Quasigroup`, or `Loop` instance on the carrier, built so that its `Mul` is the table's (no
  diamond); conversely, the table of a finite structure with an enumeration `e`, and the
  `MulEquiv` between the structure and the carrier of its table.
- **Isomorphism, isotopy, parastrophy.** A table isomorphism is a permutation of `Fin n` carrying
  one table to the other, with a checker and the induced `MulEquiv`. An isotopy is a triple of
  permutations (α, β, γ) with γ(x · y) = α(x) ∘ β(y); a parastrophe permutes the three roles of a
  Latin square. Each gets a checker and the theorem that the tables' tensors are equivalent
  (`OpenTanuki.Tensor.Equivalent`, through `reindex`, `swap`, and `cycle`), hence of equal rank and
  border rank. This is what makes a rank census of quasigroups indexable by main classes.
- **Canonical forms for censuses.** A computable canonical form of a table under relabeling (the
  lexicographically least relabeled table), with the theorems that it is isomorphic to the table and
  that two tables are isomorphic exactly when their canonical forms agree. It is used to index the
  census of small structures and their algebras; for orders where n! relabelings are too many for
  the kernel, accept an isomorphism certificate instead.

### Quasigroups and loops (`Structures/Quasigroup.lean`, `Loop.lean`, `LoopVarieties.lean`, `LoopConstructions.lean`)

- **Classes.** As fixed above:
  ```lean
  class Quasigroup (Q : Type*) extends Mul Q where
    ldiv : Q → Q → Q
    rdiv : Q → Q → Q
    mul_ldiv : ∀ a b, a * ldiv a b = b
    ldiv_mul : ∀ a b, ldiv a (a * b) = b
    rdiv_mul : ∀ a b, rdiv a b * b = a
    mul_rdiv : ∀ a b, rdiv (a * b) b = a

  class Loop (L : Type*) extends Quasigroup L, MulOneClass L
  ```
  with scoped notation for the divisions in the namespace `OpenTanuki.Structures` (not `/` and `\`,
  which mean group division and set difference in Mathlib). Every group is a loop, with
  `ldiv a b = a⁻¹ * b` and `rdiv a b = a * b⁻¹`, by an instance of low priority built from the
  group's own `Mul` and `One`, and a lemma `rdiv_eq_div` for groups. Prove: a finite type with a
  `Mul` whose left and right multiplications are bijective carries a unique `Quasigroup` structure;
  `MulHom`s between quasigroups preserve both divisions; subquasigroups (closed under the product and
  both divisions), normal subloops, quotients by them, and products.
- **Varieties** as `Prop` mixins on `[Loop L]`: Moufang (stated with one identity,
  (x * y) * (z * x) = x * ((y * z) * x), with theorems giving the other three standard forms), left
  and right Bol, Bruck (left Bol with the automorphic inverse property), inverse property, C, CC, A
  (inner mappings are automorphisms, which needs the inner mapping group below), and diassociative.
  Prove the standard implications among them (Moufang implies left and right Bol, inverse property,
  and flexible; a Bol loop with the automorphic inverse property is Bruck; a group is Moufang, Bol,
  inverse property, C, CC, A, and diassociative, while it has the automorphic inverse property, and
  so is Bruck, exactly when it is abelian, since (xy)⁻¹ = y⁻¹x⁻¹). State Moufang's theorem (Moufang
  loops are diassociative); prove it if it is within reach,
  otherwise report it as open.
- **Constructions.** The multiplication group and inner mapping group (as subgroups of
  `Equiv.Perm L`), the nucleus, commutant, and center; isotopes of a quasigroup; Chein loops
  M(G, 2) from a group G (with the theorem that they are Moufang); the loop of norm-one units of an
  alternative ring over a ring with an involution (for octonion loops; needs only the alternative
  laws from `Catalogue.Properties`); Steiner loops from Steiner triple systems given as tables; code
  loops from a doubly even binary code, stated as a construction with its loop axioms.

### The algebra of every structure (`Structures/MagmaAlgebra.lean`, `Structures/TwistedAlgebra.lean`)

The catalogue records, for every structure S it lists (group, loop, quasigroup, magma, semigroup,
monoid, quandle, rack), the algebra R[S] over a base ring, up to isomorphism of S; this layer makes
that one line per structure.

- `MagmaAlgebra R M := MonoidAlgebra R M` for `[CommRing R] [Mul M]`, with
  `MagmaAlgebra.basis R M e := (MonoidAlgebra.basis M R).reindex e`, the lemma that basis elements
  multiply as the structure does, and `structureTensor_magmaAlgebra_basis`: the structure tensor in
  this basis is `tableTensor e`, the tensor with entry 1 at (i, j, k) when
  e.symm i * e.symm j = e.symm k and 0 otherwise. When S is a group, `MagmaAlgebra R S` is by
  definition `Catalogue.GroupAlgebras S R`, so the two agree by `rfl`.
- **Invariance.** A `MulEquiv` S ≃* S' induces an isomorphism of the algebras and an equivalence of
  their tensors (so equal rank and border rank); an isotopy of quasigroups induces an equivalence of
  tensors (not of algebras). Properties transfer as follows, and only as follows.
  - An identity that is multilinear (each variable occurs exactly once in each term), such as
    associativity or commutativity, holds in R[S] exactly when it holds in S, for a nontrivial ring
    R: one direction by bilinearity, the other on basis elements.
  - If S has a two-sided identity, R[S] is unital; the converse fails. The algebra of a finite
    semilattice is isomorphic to R^{|S|} (Solomon), so the semilattice {a, b, 0} with ab = 0, which
    has no identity, has a unital algebra with unit a + b − 0. Prove the one direction and put this
    counterexample in the tests.
  - An identity that is not multilinear (flexible, alternative, power-associative, Jordan, the
    Moufang and Bol identities) can hold in S and fail in R[S], because R[S] must satisfy its
    linearizations on basis elements, which S need not. The loop algebra of a Moufang loop is
    alternative only for RA loops (Goodaire, Jespers, and Polcino Milies), so a Moufang loop that is
    not RA gives the counterexample for alternativity. State such transfers only in the direction and
    under the hypotheses that are proved (for instance: R[S] satisfies an identity if and only if S
    satisfies all of its linearizations), and never reduce a predicate on R[S] to the same predicate
    on S without that theorem.
- **Twisted algebras.** `TwistedMagmaAlgebra R M e σ := StructAlg R (twistTensor e σ)` with
  e_x e_y = σ(x, y) e_{xy} for σ : M → M → R, the general form of the Cayley-Dickson algebras (σ the
  Cayley-Dickson sign on (ℤ/2)ⁿ, a bridge lemma to the library's `Tensor.cayleyDickson` to prove)
  and of twisted group algebras (a bridge to the library's `Tensor.twistedGroup`).
- **Maps of the algebra of a structure**, generic in S: the product (`LinearMap.mul`), squaring
  (`diagonalPolynomial`), the commutator and the associator (as in the catalogue's existing maps),
  and, for a group, the maps of the next item. A catalogue record of R[S] then instantiates these.

### Maps of a group algebra (`GroupTheory/GroupAlgebra.lean`)

For a finite group G, a commutative ring R, and an enumeration `e`, with the bases of the item above:
- `groupAlgebraMul G R := LinearMap.mul R (MonoidAlgebra R G)`, the bilinear extension of the group
  operation (the catalogue calls it the group algebra product);
- `conj g : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G`, conjugation x ↦ g x g⁻¹, a permutation matrix
  in the basis, and `conjAction`, the bilinear map (x, y) ↦ Σ_g x_g · g y g⁻¹;
- `invol`, the linear involution g ↦ g⁻¹, and `commutatorMap` (x, y) ↦ xy − yx;
- `fourier ρ`, the Fourier transform onto ∏ M_{d_i}(K) for a family ρ of representations
  `ρ i : G →* Matrix (Fin (d i)) (Fin (d i)) K`, with the output flattened in the catalogue's order
  (factor by factor, each row-major), and the theorem that it is an algebra isomorphism when ρ is a
  complete set of irreducible representations over an algebraically closed field of characteristic
  not dividing |G| (needs Tier 1 character theory).
Each with its matrix or tensor in the basis, as `_apply` lemmas.

### Group laws in coordinates (`GroupTheory/Coordinates/`)

For GL_n, SL_n, O_n and SO_n (for a symmetric form given as a matrix), Sp_{2n} (for the standard
alternating form), U_n (over a ring with an involution), the Heisenberg groups
(x, y, z)(x', y', z') = (x + x', y + y', z + z' + x·y'), the affine groups AGL_n, and SE(n): the group
law, the inverse, and conjugation, as polynomial maps (the inverse of GL_n as a rational map; of
SL_n through the adjugate; of O_n and Sp_{2n} through the form), with inputs and outputs flattened
row-major and the theorem that evaluation at the coordinates of group elements gives the coordinates
of the product, inverse, or conjugate in Mathlib's group.

### Group-theoretic certificates (`GroupTheory/Certificates/`)

- **Permutation groups.** `PermGroup n gens` for a list `gens` of permutations of `Fin n`, with a
  verified Schreier–Sims checker: a base and strong generating set with transversals, computed by a
  script in `code/`, certify the order of the generated subgroup, give a computable membership test
  with witness words, and give a computable enumeration `PermGroup n gens ≃ Fin (order)` through the
  stabilizer chain. arXiv:2609.38492 reports a Lean Schreier–Sims library; check whether its code is
  public and its license compatible before writing a new one, and reuse its interface if so.
- **Presentations.** A coset-table checker for `PresentedGroup`: a table computed by Todd–Coxeter
  certifies the index of a subgroup and so bounds the order; a checker that images of the generators
  in a permutation group satisfy the relations gives a homomorphism, which with matching orders is
  an isomorphism.
- **Simplicity.** A certificate of simplicity for a finite group: the conjugacy classes with their
  sizes, and either normal closures of class representatives equal to the whole group, or the check
  that no union of classes containing 1 has size a proper divisor of |G| other than 1. Reuse
  Mathlib's Iwasawa criterion where it applies.

### Finitely generated abelian groups (`GroupTheory/FGAbelian.lean`)

- `FGAb r d := (Fin r → ℤ) × ((i : Fin k) → ZMod (d i))` for `d : Fin k → ℕ`, computable with
  decidable equality; the invariant-factor conditions (2 ≤ d i, d i ∣ d (i + 1)) are hypotheses of
  theorems, not part of the type.
- The invariant-factor form of the structure theorem (every finitely generated abelian group is
  isomorphic to some `FGAb r d` with the conditions), from Mathlib's prime-power form, and its
  uniqueness; the conversion between invariant factors and elementary divisors.
- A computable Smith normal form with a checker (unimodular matrices exhibited and multiplied out),
  certifying the invariant factors of a finitely presented abelian group.
- The group algebra of `FGAb r d` as `AddMonoidAlgebra R (Fin r → ℤ)` modulo y_i^{d_i} − 1, its
  finite truncations (support in a given finite set with an enumeration) as the catalogue's
  multivariate polynomial products, and the multidimensional cyclic convolutions of the torsion part.

### Property vocabulary for structures (`definitions/Catalogue/Properties/{Groups,Loops,Rings,Fields}.lean`)

- **Groups:** abelian (the existing `IsCommutative`), cyclic, nilpotent, solvable, supersolvable,
  simple, perfect, p-group, and the order and exponent, each the Mathlib notion where it exists
  (`IsCyclic`, `Group.IsNilpotent`, `IsSolvable`, `IsSimpleGroup`, `IsPGroup`,
  `Monoid.exponent`, `Nat.card`), with the transfer lemma along `MulEquiv`.
- **Loops and quasigroups:** the varieties above (re-exported, not redefined), simple loop, and the
  existing `IsAssociative`, `IsCommutative`, `IsFlexible`, `IsPowerAssociative`.
- **Rings:** commutative, integral domain, field, division ring, reduced, local, Artinian,
  Noetherian, PID, UFD, Euclidean, Dedekind, semisimple, simple, Frobenius, finite, and the
  characteristic, reusing Mathlib and the existing `IsField`, `IsLocal`, `IsSemisimple`, `IsSimple`,
  `IsFrobenius`.
- **Field extensions:** finite, separable, normal, Galois, simple, and the degree.

### Tooling for property graphs (`code/property_graph.py`)

A generator that writes a proof-graph manifest from a YAML description: the graph's ID and slug, the
Lean modules, and for each node its ID, title, Lean declaration, one-sentence informal statement of
the form "Let … Then …", and catalogue records; and for each definition node its declaration and
informal description. It writes the preview form (local working tree, no `lean.repository`) and,
with `--rev`, the final form, following `/hdd/math/opentanuki/proof-graph/docs/graphs.md` and the
pilot `/hdd/math/opentanuki/proof-graphs/graphs/cayley-dickson-properties/manifest.json` (its
generator is `/hdd/math/opentanuki/.agent-work/properties/cayley-dickson/make_manifest.py`). Test it
by regenerating the pilot's manifest byte for byte.

## Fixes to Tier 0 before Tier 0.5

A review of the Tier 0 code found no false statement and no forbidden construct, and every module
builds, but these must be fixed before Tier 0.5 builds on them.

1. **One algebra of a structure.** `FGAbAlgebra := AddMonoidAlgebra R (FGAb r d)`
   (`GroupTheory/FGAbelianAlgebra.lean`) is a second representation: use
   `MagmaAlgebra R (Multiplicative (FGAb r d))`, or add the `AlgEquiv` bridge and use it everywhere.
   `GroupTheory.commutatorMap` duplicates `MagmaAlgebra.commutatorMap`: define one from the other.
   `tableTensor` duplicates the library's `Tensor.groupAlgebra` (`Standard/Convolution.lean`): prove
   `tableTensor = Tensor.groupAlgebra` and `twistTensor … 1 = tableTensor`. Bridge
   `torsionConvolution` to the catalogue's multidimensional cyclic convolution.
2. **`rfl` tests against the catalogue's terms:** `MagmaAlgebra.basis R G e = GroupAlgebras.basis G R e`,
   and `groupAlgebraMul`, `invol`, `commutatorMap`, and `fourier` against the catalogue's
   definitions.
3. **Matrices in the basis.** `_apply` lemmas in the basis given by `e` (matrices or tensors) for
   `conj`, `conjAction`, `commutatorMap`, and `fourier`, not only on `single`. Replace the Fourier
   theorem that some family of representations gives an isomorphism by the theorem that a given
   complete family of pairwise inequivalent irreducible representations does.
4. **Coordinates:** add GL_n conjugation, the AGL_n inverse and conjugation, and the U_n inverse and
   conjugation.
5. **Simplicity certificates:** state them on generators, connect them to `PermGroup`, add the
   class-size route and the reuse of Mathlib's Iwasawa criterion, and add generating scripts in
   `code/` for simplicity and coset tables. Filter the Schreier generators in
   `code/schreier_sims_to_lean.py` (for M₁₁ it now keeps 70 at level 2).
6. **`OpTable`:** it carries an extra `entryAt` field, so `get` is not computed from the array.
   Return to the fixed design (the array and a bound proof) unless a recorded benchmark shows the
   field is needed; add `DecidableEq (OpTable n)` comparing entries, a kernel test of the canonical
   form, and the benchmarks at orders 8, 16, 32, and 64 that the spec asked for, recorded in a test
   docstring. Replace the 2ⁿ search of `checkDiassociative` by computing the subloop generated by
   two elements.
7. **Loops:** define normal subloops by the inner mapping group (invariance under Inn(L)) with a
   checker, avoid `Classical.choose` in the quotient, make the nucleus and center subloops, state
   isotopy for abstract quasigroups, and state Moufang's theorem as a `Prop` (prove it or report it
   as open).
8. **Names:** rename `Catalogue.Properties.IsSimpleGroup`, `IsPGroup`, `IsArtinianRing`,
   `IsNoetherianRing`, and `IsDedekindDomain`, which clash with Mathlib's root names, or use
   Mathlib's directly; use the module system consistently (either every new file starts with
   `module` or none does).
9. **`definitions/`:** move the theorem added to
   `definitions/Catalogue/Maps/MultivariatePolynomialMultiplication.lean` into
   `GroupTheory/FGAbelianAlgebra.lean` or `tests/`, and remove the import from the catalogue module.
   `Catalogue.Basic`, `Catalogue/Properties/Basic.lean`, `Lemmas.lean`, and `Support/*` must never
   import `Structures` or `GroupTheory`.
10. **Graph generator:** commit a YAML description of the pilot and the test that regenerates its
    manifest byte for byte, and add the `certificate` field.

## Tier 0.5: representation theory (`lean/OpenTanuki/RepresentationTheory/`, `AlgebraicGroups/`, `Combinatorics/`)

This tier builds the representation-theoretic machinery that the catalogue needs for groups (finite,
finitely generated, and algebraic, Lie groups among them), loops, and quasigroups, general enough to
carry the representations of SO(3) and SU(2), their Clebsch-Gordan tensors, and later those of
SU(3) and the other compact Lie groups. Its users are the character tables and Fourier transforms of
Tier 1, the decompositions of the algebras of structures, the Lie group records, and catalogue maps
such as Clebsch-Gordan tensor products, Wigner D-matrices, and spherical harmonics. The principles
of the section "Architecture" apply; in particular, every representation used by a catalogue record
comes with a fixed basis, and the complexity of a map is always stated in that basis.

### Corrections found while formalizing

The following clauses below were found false or imprecise during the work, checked by computation,
and are formalized in their corrected form; read the clauses below with these corrections.

- The Lie algebra of O_n, SO_n, SO(3), SE(3), or the Lorentz group is the catalogue's record only
  when 2 is not a zero divisor (over 𝔽₂ the tangent space of {AᵀA = 1} in degree 2 is the symmetric
  matrices, of dimension 3, while so₂ has dimension 1). The su(2) and su(3) records are stated over a
  field, but the realified groups exist only over ℝ, so those identifications are over ℝ. The
  Lie algebra of trace-zero upper triangular matrices is that of the Borel subgroup of SL_n, not of
  the Borel subgroup of GL_n.
- Compact G₂ needs 2 invertible (over 𝔽₂ the derivations of the integral octonions have dimension 24,
  not 14); split G₂ has dimension 14 over every field.
- exp(X + Y) = exp X exp Y for commuting X, Y with Xᵃ = Yᵇ = 0 needs the truncation degree N ≥ a + b − 1
  and (N − 1)! a unit.
- Pin_n and Spin_n are realized in the 2ᵐ × 2ᵐ regular representation of the whole Clifford algebra,
  and only for diagonal forms Σ εᵢvᵢ² (every form over a field of characteristic not 2, up to
  isometry, but not every form over a ring); with the normalization x x̄ = 1, the vectors in Pin are
  those with Q(v) = −1. The inverse of the differential of the covering is
  M ↦ ¼ Σ_{a,b} M_ab ε_b⁻¹ e_a e_b (not ½ Σ M_ij e_i e_j, which gives 2M).
- The Bose–Mesner algebra is commutative exactly when the scheme is, for coefficients of
  characteristic 0. The scheme of every finite quasigroup is commutative (proved, by the loop-isotope
  route), so the Johnson–Smith table is defined for every finite quasigroup. For the Cayley–Dickson
  loops Q_n, the predicted class structure (2ⁿ + 1 classes, 2ⁿ linear characters, one character of
  multiplicity 2ⁿ) holds for n ≥ 2 and fails for n = 1 (Q₁ ≅ C₄).
- The conciseness lower bound for equivariant bilinear maps needs a group or a Lie algebra; it fails
  for monoids.

### Exact arithmetic (`lean/OpenTanuki/FieldTheory/`)

- `CycModel m` (fixed above) for character values and complex bases; `MultiQuadModel a` for
  ℚ(√a₁, …, √a_k), which holds the orthonormal Clebsch-Gordan coefficients; Gaussian rationals as
  `CycModel 4`. Each is computable, with decidable equality, a `Field` instance from a certificate,
  an isomorphism with the corresponding Mathlib field (`CyclotomicField`, `AdjoinRoot`), and the
  embedding into ℂ (or ℝ, for real multiquadratic fields) under which statements about complex or
  real representations are transported.
- A theorem for transporting rank and border rank: a tensor over a subfield K and the same tensor
  viewed over an extension L have rank over L at most the rank over K, and the same border rank (the
  library's `BorderRankLE` asks that every polynomial vanishing on the generic decomposition vanish
  at the tensor, and the ideal of those polynomials over L is spanned by the ones over K); and a
  change of basis by an invertible matrix over L in each factor gives a tensor equivalent over L, so
  with the same rank over L and the same border rank. This is what lets the catalogue state
  complexity in a rational basis and transfer it to other bases, always over the field that contains
  the change of basis: an orthonormal real basis over ℝ (or a real `MultiQuadModel`), a complex
  basis over ℂ. Rank over a smaller field does not transfer this way.

### Representations of monoids and groups (`RepresentationTheory/Matrix.lean`, `Equivariant.lean`, `Constructions.lean`, `Decomposition.lean`)

- **One notion.** Mathlib's `Representation k G V`, for any monoid or group G and commutative ring
  k; `MatrixRep k G d` as the matrix form, with the conversion both ways and the theorem that
  isomorphic representations have conjugate matrices. Infinite groups (finitely generated groups,
  algebraic groups, Lie groups) use the same notion; continuity or algebraicity is a separate
  predicate, below.
- **Intertwiners and equivariant multilinear maps.** Linear maps commuting with the actions are
  Mathlib's `Representation.IntertwiningMap ρ σ` (in `RepresentationTheory/Invariants.lean`); use
  it, and `EquivariantBilin ρ σ τ`, bilinear maps f : V × W → U with
  f(g·v, g·w) = g·f(v, w), with the trilinear analog. Clebsch-Gordan tensors, the products of group
  algebras (equivariant for G × G), and the brackets of Lie algebras (equivariant for the adjoint
  action) are all instances. Prove that the tensor of an equivariant bilinear map between
  irreducible representations of a group (or of a Lie algebra) over a field is concise whenever it
  is nonzero (each flattening is an equivariant map out of an irreducible representation, hence
  injective; the dual flattening needs inverses), so its border rank is at least the largest of the
  three dimensions; this gives easy lower bounds for every such map. It fails for monoids: for
  {(I, I)} ∪ (M₂(K) × {0}) ∪ ({0} × M₂(K)) acting irreducibly on two copies of K² and on a line
  where only the identity acts by 1, the equivariant map (v, w) ↦ v₁w₁ has a rank-one flattening.
- **Constructions,** each with its representation structure and its matrices in the product basis:
  direct sum, tensor product (Mathlib's `Representation.tprod`), dual (contragredient), Hom,
  symmetric and exterior powers, restriction along a homomorphism, inflation from a quotient, and
  induction from a subgroup of finite index (with Frobenius reciprocity for finite groups).
- **Structure theory.** Schur's lemma over an algebraically closed field (Mathlib has it for
  `FDRep`), complete reducibility for finite groups in good characteristic (Maschke, in Mathlib),
  isotypic components and multiplicities, and a `RepDecompositionCert`: an explicit isomorphism
  V ≅ ⊕_i V_i^{m_i} given by a matrix and its inverse, checked against the generators, with its
  soundness theorem. An algebra decomposition (`DecompositionCert`) is a different statement: it
  checks products, not equivariance, and it applies to nonassociative algebras such as loop
  algebras, which have no regular representation of a group. The two certificates share their
  linear-algebra core (a matrix and its inverse, multiplied out), not their soundness theorems.
- **Characters of finite groups,** as in Tier 1 (class functions, orthogonality, the norm-one
  criterion, completeness, Frobenius–Schur indicators), stated here once for finite groups so that
  Tier 1 only adds tables.

### Lie algebra representations (`RepresentationTheory/Lie.lean`, `Weights.lean`, `Sl2.lean`)

- Mathlib's `LieModule R L M` as the notion, `LieMatrixRep R L d` as the matrix form, applied to the
  catalogue's Lie algebras (`StructAlg` with `StructAlg.lieRing`) as well as Mathlib's.
- **Weights and formal characters.** For a Lie algebra with a chosen Cartan subalgebra and basis,
  weight spaces, the formal character as a `FormalCharacter l`, and the theorems that formal
  characters add under direct sums and multiply under tensor products. This is the data from which
  tensor product decompositions are read off.
- **sl₂ in full.** The irreducible representation V(n) of dimension n + 1 in characteristic 0 with
  the basis vⱼ := fʲv₀/j!, in which e, f, h act by integer matrices; the classification of
  finite-dimensional irreducible representations (check Mathlib's `IsSl2Triple` development first);
  complete reducibility of finite-dimensional representations (Weyl's theorem for sl₂); and
  V(m) ⊗ V(n) ≅ ⊕_{k=0}^{min(m,n)} V(m + n − 2k), by formal characters and complete reducibility.
- **so(3) and su(2).** The isomorphisms so(3)_K ≅ sl₂(K) ≅ su(2)_K over a field K of
  characteristic 0 containing a square root of −1 (ℂ, or `CycModel 4`), in the bases of the
  catalogue's records (Lie algebra so(3), su(2), sl₂), under which the integer-spin representations
  of so(3) are the V(2l). Over ℚ itself so(3) is not isomorphic to sl₂ (it corresponds to the
  rational Hamilton quaternions, a division algebra), and its weights are not defined; its
  representations V_l are still defined over ℚ (harmonic polynomials), so weight arguments are made
  over ℚ(i) and the results brought back to ℚ.
- **Toward other compact groups.** State the data structures for an arbitrary split simple Lie
  algebra (weights in ℤ^l from the Cartan matrix of the catalogue's split simple Lie algebras,
  dominant weights, formal characters), and the highest-weight classification and Weyl character
  formula as long-range targets, so that SU(3) (the eightfold way) and SO(n) can follow without a
  new design.

### Algebraic groups and the Lie group families (`lean/OpenTanuki/AlgebraicGroups/`)

Lie groups enter the catalogue as affine algebraic groups over a base ring: a group defined by
polynomial equations in the entries of matrices, whose coordinate ring is finitely generated, so
that they satisfy the catalogue's rule that structures are finitely generated, and whose natural
maps are polynomial or rational in coordinates.

- `MatrixAlgGroup R n`: defining polynomials in the n² entries (and the inverse of the determinant),
  with proofs that the solutions over every commutative R-algebra S form a subgroup of GL_n(S); the
  group law, inverse, and conjugation as coordinate maps (reusing `GroupTheory/Coordinates/`); the
  Lie algebra as the kernel of reduction from the points over S[ε]/(ε²), with its bracket, and the
  adjoint action Ad : G × 𝔤 → 𝔤, (g, X) ↦ gXg⁻¹, a polynomial map when the inverse is polynomial (SL_n,
  O_n, Sp_{2n}, U_n, unipotent groups) and a rational map in general (GL_n).
- **The families,** each as a `MatrixAlgGroup` with a proof that its points are Mathlib's group
  where Mathlib has one (`Matrix.GeneralLinearGroup` and `Matrix.SpecialLinearGroup`, and the
  submonoids `Matrix.orthogonalGroup`, `Matrix.specialOrthogonalGroup`, `Matrix.unitaryGroup`,
  `Matrix.specialUnitaryGroup`, and `Matrix.symplecticGroup`), and a proof that its Lie algebra is
  the catalogue's Lie algebra record of the same name where one exists: GL_n and SL_n; PGL_n as the
  automorphism group of the matrix algebra M_n, a closed subgroup of GL(M_n) (over a field its
  points are GL_n(K)/K^× by Skolem–Noether; over a ring they need not be); O_n, SO_n, and the
  indefinite O(p, q) and SO(p, q), with the Lorentz group O(1, 3) and the Poincaré group ℝ⁴ ⋊ O(1, 3)
  (the proper orthochronous subgroup SO⁺(1, 3) is cut out by the inequality g₀₀ > 0, so it is the
  identity component of the real points, not an algebraic group; record it as a subgroup of
  SO(1, 3)(ℝ)); U_n, SU_n, and U(p, q), realized over ℝ in real matrices of twice the size; Sp_{2n}
  and the compact symplectic group Sp(n); Spin_n from the even Clifford algebra and Pin_n from the
  Clifford group (which contains odd elements, the nonzero vectors among them) of a nondegenerate
  form in characteristic not 2, with the covering map Spin_n → SO_n,
  x ↦ (v ↦ x v x̄), a quadratic polynomial map; the unit quaternions Sp(1) ≅ SU(2) ≅ Spin(3) and the
  circle U(1) ≅ SO(2); the Euclidean groups E(n) and SE(n), the conformal orthogonal group
  CO(n) = {A : AᵀA = λI, λ ≠ 0} with the similarity group CO(n) ⋉ ℝⁿ (similarities with positive
  scale form a semialgebraic, not algebraic, subgroup), and the affine group Aff(n); the Heisenberg
  groups, the unipotent, Borel, and torus subgroups; G₂ as the automorphism group of the octonions
  (the compact form over ℝ) and of the split octonions (the split form); and, as a long-range
  target, the Chevalley groups of every split simple type built from the catalogue's Chevalley
  bases.
- **Maps of a Lie group record:** the group law, inverse, conjugation, adjoint action, the Cayley
  transform X ↦ (1 − X)(1 + X)⁻¹ between the Lie algebra and the group (a rational map, for O_n, SO_n,
  U_n, Sp_{2n}), the exponential on nilpotent elements (a polynomial map in characteristic 0, or in
  characteristic p above the nilpotency index), covering maps
  (SU(2) → SO(3), already in the catalogue as the quaternion rotation matrix; Spin_n → SO_n), and
  the representation maps below.
- **Representations of algebraic groups:** a polynomial representation is a `MatrixAlgGroup`
  homomorphism into GL_d given by polynomials in the coordinates; its differential is a
  `LieMatrixRep` of the Lie algebra. For a connected group in characteristic 0 (SU(2), SO(3)), a
  subspace is invariant under the group exactly when it is invariant under the Lie algebra, and a
  representation is determined by its differential; not every representation of the Lie algebra
  comes from the group (the half-integer spins of so(3)_ℂ ≅ sl₂(ℂ) come from SU(2), not from SO(3)).
  Prove these for SU(2) and SO(3).

### SU(2), SO(3), and Clebsch-Gordan tensors (`RepresentationTheory/SU2.lean`, `SO3.lean`, `ClebschGordan.lean`, `SphericalHarmonics.lean`)

- **Models with rational bases.** `SU2Rep j` for j ∈ ½ℕ: binary forms of degree 2j in two
  variables over ℚ(i), with the action of SU(2) (as unit quaternions, or as 2 × 2 matrices) by
  substitution; on the monomial basis x^a y^{2j−a}, the complexified Lie algebra sl₂ (e = x∂_y,
  f = y∂_x, h = x∂_x − y∂_y) acts by integer matrices, while su(2) itself and the group need i;
  `SO3Rep l` for
  l ∈ ℕ: harmonic homogeneous polynomials of degree l in x, y, z, of dimension 2l + 1, with the action
  (g·p)(x) := p(g⁻¹x) and a fixed rational basis (the real solid harmonics with rational
  normalization, in the order m = −l, …, l). The rational basis is the catalogue's default; it is
  stated in each record, as an enumeration is.
- **Other bases as explicit changes of basis:** the complex basis |l, m⟩ of the Condon–Shortley
  convention (over a `MultiQuadModel` containing i) and the real orthonormal basis used in
  equivariant neural networks, as in e3nn (over a real `MultiQuadModel`), each by an explicit
  matrix, with the theorem of the exact-arithmetic item transferring rank over the field of the
  change of basis and border rank. Orthonormal means for an invariant inner product normalized
  without factors of π (an invariant inner product on an irreducible representation is unique up to
  a scalar, and the scalar is chosen so that the change of basis has entries in a multiquadratic
  field); the L²(S²) normalization multiplies each degree by a constant involving π, which is a
  common scalar for each (l, m, k) and does not change rank or border rank.
- **Wigner D-matrices.** For SU(2), the entries of D^j(q) are homogeneous polynomials of degree 2j in
  the four coordinates of a unit quaternion; for SO(3), D^l as a polynomial in the entries of the
  rotation matrix (and in the quaternion through the covering map). Each is a catalogue map, with
  the homomorphism property proved as a polynomial identity on the group.
- **The Clebsch-Gordan decomposition** V_l ⊗ V_m ≅ ⊕_{k=|l−m|}^{l+m} V_k for SO(3), and
  V_{j₁} ⊗ V_{j₂} ≅ ⊕ V_{j₃} over j₃ = |j₁ − j₂|, …, j₁ + j₂ for SU(2), from the sl₂ decomposition
  through the isomorphisms of the Lie algebra item (over ℚ(i)), and for SO(3) over ℚ by descent:
  each V_k is absolutely irreducible and occurs once, so its isotypic component is defined over ℚ.
- **The Clebsch-Gordan tensor** `clebschGordan l m k` : V_l × V_m → V_k, the equivariant bilinear map
  in the rational bases, nonzero exactly when |l − m| ≤ k ≤ l + m (for SU(2), also j₁ + j₂ + j₃ ∈ ℤ),
  unique up to a scalar (Schur's lemma over ℚ, since V_k is absolutely irreducible), and normalized by
  a fixed rational rule stated in the rational basis (for example: integer entries with greatest
  common divisor 1 and a positive first nonzero entry in a fixed order; highest weight vectors are
  not available over ℚ in the real basis). Its normalizations (`CGNormalization`): the
  Condon–Shortley coefficients ⟨l m₁; m m₂ | k M⟩ by Racah's formula, as elements of a
  `MultiQuadModel` (each is a sign times the square root of a rational), equivalent to the rational
  tensor over ℂ; and the real-basis tensors of equivariant networks, equivalent to it over ℝ. They
  therefore share border rank, rank over ℂ, and, for the real ones, rank over ℝ. Wigner 3j symbols as
  the symmetric form, and 6j symbols for recoupling as a later target.
- **The Gaunt tensor:** the product of spherical harmonics as functions on the sphere (equivalently,
  of harmonic polynomials modulo x² + y² + z² − 1), followed by the projection onto V_k; it is a
  nonzero multiple of the Clebsch-Gordan tensor when l + m + k is even and the triangle condition
  holds, and zero when l + m + k is odd (the factor is the 3j symbol with m₁ = m₂ = m₃ = 0),
  as a separate catalogue map with the theorem relating the two; the cross product is the
  Clebsch-Gordan tensor for (1, 1, 1), which the Gaunt tensor misses.
- **Spherical harmonic maps:** evaluation x ↦ (Y_{l,m}(x))_m as a polynomial map ℝ³ → V_l, and the
  full tensor product V_l ⊗ V_m → ⊕_k V_k as one bilinear map.

### Representations of finite groups, concretely (`RepresentationTheory/Finite.lean`)

- `RepCert` (fixed above) as a `MatrixRep` over `CycModel m` with its checks; the Fourier transform
  of Tier 0 for a family of `RepCert`s; tensor products of irreducible representations of a finite
  group and their decompositions (the Clebsch-Gordan problem for finite groups; Kronecker
  coefficients for symmetric groups), with explicit intertwiners as `RepDecompositionCert`s; and
  equivariant bilinear maps between irreducible representations of finite groups as catalogue maps
  of the same kind as the Clebsch-Gordan tensors.

### Association schemes and the representation theory of quasigroups and loops (`lean/OpenTanuki/Combinatorics/AssociationScheme.lean`, `RepresentationTheory/Quasigroup.lean`)

- **Association schemes.** `AssocScheme n`: relations R₀ = diagonal, R₁, …, R_d partitioning
  `Fin n × Fin n`, closed under transposition, with intersection numbers p^k_{ij} computable; the
  Bose–Mesner algebra spanned by the adjacency matrices (as a `StructAlg` with the intersection
  numbers as structure constants), commutative exactly when the scheme is; for commutative schemes,
  the eigenmatrices P and Q and the orthogonality relations; and the certificate that a given matrix is the eigenmatrix (the
  Dixon–Schneider checker of Tier 1 is this certificate for the group scheme). Reuse it for the
  catalogue's association-scheme algebras (Hamming schemes).
- **Groups as schemes:** the conjugacy class scheme of a finite group (orbits of G × G on G), whose
  eigenmatrix is the character table up to the standard normalization, with the theorem connecting
  the two.
- **Quasigroups and loops (Johnson–Smith).** For a finite quasigroup Q, the multiplication group
  Mlt(Q) ≤ Sym(Q) (from Tier 0), which is transitive on Q, the association scheme of its orbits on
  Q × Q, and the quasigroup character table as its eigenmatrix with the normalization of Johnson and
  Smith. The eigenmatrix needs the scheme to be commutative: find out whether Smith ("Centraliser
  rings of multiplication groups on quasigroups", Math. Proc. Cambridge Philos. Soc., 1976) proves
  commutativity for every finite quasigroup, prove it if so, and otherwise define the table only for
  quasigroups whose scheme is commutative, with a decidable check. A proof route to try: pass to a
  principal loop isotope x ∘ y := R_b⁻¹(x) · L_a⁻¹(y), whose translations lie in Mlt(Q); an
  endomorphism of the permutation module commuting with all left and right translations of the
  loop is determined by its value at the identity and acts there by multiplication on either side,
  so two such endomorphisms commute (compare their composites at the identity); then identify the
  orbitals with the centralizer and check the Johnson–Smith normalization against the paper; the theorem that for a group
  this is the ordinary character table; row and column orthogonality; and the class data
  (quasigroup conjugacy classes, their sizes, the degrees, which need not be integers).
- **Modules over quasigroups and loops (long-range):** Smith's quasigroup modules as modules over the
  universal multiplication group, specialised to groups (where they are G-modules) and to Moufang
  loops; state the definitions and the comparison with groups, and leave deeper results as open
  targets.
- **Representations of nonassociative algebras,** for loop algebras: the multiplication algebra
  M(A) ⊆ End(A) generated by all L_a and R_a (the two-sided ideals of A are exactly its
  M(A)-submodules), the decomposition of A into simple ideals through `DecompositionCert`, and, as
  long-range targets, bimodules over A in a variety of algebras as modules over its universal
  multiplication envelope (not over M(A), which only acts on A itself), with alternative bimodules
  (Jacobson) for the alternative loop algebras of RA loops.

## Tier 1: group theory (`lean/OpenTanuki/GroupTheory/`)

- **Orders.** |SL_n(q)| = |GL_n(q)|/(q − 1), |PSL_n(q)| = |SL_n(q)|/gcd(n, q − 1), and the orders of
  Sp_{2n}(q), the orthogonal groups, and SU_n(q); |A_n| = n!/2; the orders of the finite Coxeter
  groups of types A_n, B_n, D_n, I₂(m), H₃, H₄, F₄, E₆, E₇, E₈, each as a theorem about Mathlib's
  group or a `CoxeterSystem`.
- **Simplicity of classical groups.** PSL_n(q) is simple for n ≥ 3 and every q, through
  transvections and Mathlib's Iwasawa criterion; then PSp_{2n}(q) and PSU_n(q) in their simple
  ranges if within reach.
- **Small exceptional isomorphisms.** A₅ ≅ PSL₂(4) ≅ PSL₂(5), A₆ ≅ PSL₂(9), A₈ ≅ PSL₄(2), and
  PSL₂(7) ≅ PSL₃(2), each by an explicit homomorphism and the order count.
- **Textbook classifications.** Groups of order p and p² are abelian; groups of order pq; the five
  groups of order 8 and the groups of order p³; there is no simple group of order 30, 56, pq, p²q,
  or any non-prime order below 60, and A₅ is the unique simple group of order 60.
- **Families as Mathlib types.** Dicyclic and generalized quaternion groups, semidihedral and
  modular p-groups, extraspecial groups p^{1+2n}_±, the Heisenberg group over ℤ/n, Frobenius groups
  AGL₁(q), wreath products, hyperoctahedral groups, and the complex reflection groups G(m, p, n),
  each as a generic definition with its order and basic properties (center, abelianization,
  nilpotency class), and a computable model (a permutation group or a product type) with an
  enumeration for the catalogue.
- **Character theory for group algebras.** Over an algebraically closed field of characteristic not
  dividing |G|: the number of irreducible representations equals the number of conjugacy classes,
  Σ d_i² = |G|, and K[G] ≅ ∏ M_{d_i}(K) as algebras (Wedderburn for group algebras), stated so that
  `Algebra/Structure` turns it into rank bounds. Over ℚ, the Perlis–Walker theorem: for an abelian
  group G, ℚ[G] ≅ ∏_{d ∣ exp G} ℚ(ζ_d)^{a_d}, where a_d is the number of cyclic subgroups of order d,
  that is, the number of elements of order d divided by φ(d).
- **Modular group algebras.** For a finite abelian p-group G = ∏ ℤ/p^{e_i} and a field of
  characteristic p, K[G] ≅ K[x₁, …, x_k]/(x_i^{p^{e_i}}), a local algebra; in general, K[G] is not
  semisimple when p divides |G|, witnessed by the nilpotent central element Σ_g g.

## Tier 1: character tables and decompositions (`lean/OpenTanuki/GroupTheory/Characters/`, `Structures/Decomposition.lean`)

Every group page will show the group's character table and irreducible representations wherever
they are known, with a Lean proof that the table is the character table of the group as defined in
Lean. The character table also decides the strongest complexity rows of a group algebra: the number
of classes k(G) gives the Alder–Strassen bound 2|G| − k(G), the degree multiset gives
ℂ[G] ≅ ∏ M_{d_i}(ℂ) and with it Bläser's and Pospelov's bounds and the upper bound Σ R(M_{d_i}), the
Frobenius–Schur indicators give the decomposition over ℝ, and explicit representations define the
Fourier transform as an explicit, proved algebra isomorphism. Today these numbers for large groups
come from GAP; this section is what makes them Lean results.

- **Foundations** come from Tier 0.5: exact arithmetic in `CycModel m`, and character theory over ℂ
  (check what Mathlib's `FDRep` and its character orthogonality already give, and fill the gaps):
  class functions and their inner product ⟨χ, ψ⟩ := (1/|G|) Σ_g χ(g)ψ̄(g); orthogonality of
  irreducible characters; a character of norm 1 is irreducible; the number of irreducible characters
  equals k(G), so that k(G) orthonormal irreducible characters are all of them; Σ_χ χ(1)² = |G|;
  column orthogonality; the Frobenius–Schur indicator ν(χ) := (1/|G|) Σ_g χ(g²) ∈ {1, 0, −1} and its
  meaning (real, complex, quaternionic); and the Wedderburn decompositions of ℂ[G] from the degrees
  and of ℝ[G] from the degrees and indicators (factors M_d(ℝ), M_d(ℂ) for a conjugate pair,
  M_{d/2}(ℍ)). Build these in Tier 0.5; this section adds the tables.
- **Two certificate routes**, each with a checker and a soundness theorem concluding that the given
  table is exactly the character table of G:
  1. *Explicit representations:* a `RepCert` whose matrices are checked to form homomorphisms (on all
     pairs of elements for small groups, or on the relations of a presentation), whose traces give
     the table, and whose characters are checked orthonormal with k(G) of them.
  2. *Dixon–Schneider:* the class multiplication coefficients a_{ijk} (certified by counting for
     small groups, or through a permutation-group certificate), and the check that the central
     characters ω_χ(C_i) := |C_i| χ(g_i)/χ(1) are the simultaneous eigenvectors of the class
     multiplication matrices, which determines the table without any matrix representation.
- **Families proved once for all parameters:** every finite abelian group, through its dual group
  (this covers the finite quotients of finitely generated abelian groups); cyclic, dihedral,
  dicyclic and generalized quaternion, semidihedral, and Frobenius groups AGL₁(q); extraspecial and
  Heisenberg groups; PSL₂(q), SL₂(q), and GL₂(q) from their generic tables; and the symmetric groups
  through the Murnaghan–Nakayama rule as a long-range target (small n by certificate meanwhile).
- **Per-group certificates:** the census of groups of order at most 32, the small simple groups, and
  the small sporadic groups defined as permutation groups (M₁₁, M₁₂, J₁, M₂₂, J₂ first), generated
  by GAP scripts in `code/` (GAP is installed on the server), with data regenerated by these scripts
  rather than copied from licensed libraries.
- **Large groups:** for groups that cannot be tied to a Lean definition (the Monster and the other
  large sporadic groups), the table can be shown with its source, and Lean can check only its
  internal consistency (row and column orthogonality, integrality of the class multiplication
  coefficients computed from the table, and consistency with the power maps). State such a theorem
  as a property of the table, never as a statement about the group.
- **Decompositions of the algebras of other structures.** The analog that matters for complexity is
  the decomposition of R[S] into simple or indecomposable factors, which bounds ranks through
  products of algebras. A `DecompositionCert` gives an explicit isomorphism R[S] ≅ ∏ factors (images
  of the basis and the inverse matrix, checked on products of basis elements), with soundness
  theorems; known decompositions to prove generally: R[Q_n] ≅ A_n × R^{2^n} for the Cayley-Dickson
  loops when 2 is invertible, Solomon's isomorphism for semilattice algebras, Munn's and Steinberg's
  decompositions of inverse semigroup algebras, and the decompositions of the alternative loop
  algebras of RA loops (Goodaire, Jespers, and Polcino Milies). For quasigroups and loops, the
  Johnson–Smith character table is the character table of the association scheme of the
  multiplication group acting on Q (its intersection numbers and eigenmatrices); give it a checker of
  the Dixon–Schneider kind, reusing the catalogue's association-scheme algebras.

## Tier 1: ring theory (`lean/OpenTanuki/RingTheory/`)

- **Polynomial quotients.** For a field K and a monic f ∈ K[x], the algebra K[x]/(f) is a field if
  and only if f is irreducible, reduced (and then semisimple) if and only if f is squarefree, and
  local if and only if f is a power of an irreducible polynomial; it is isomorphic to
  ∏ K[x]/(p_i^{e_i}) for the factorization f = ∏ p_i^{e_i} (Chinese remainder theorem), and every
  such quotient is a Frobenius algebra. State these for `AdjoinRoot f` and for the catalogue's
  `StructAlg` model of K[x]/(f) (`monicQuotientBasis`), with the isomorphism between the two; these
  four theorems decide most property claims of the catalogue's polynomial and cryptographic algebras.
- **Monomial quotients.** K[x₁, …, x_n]/(x₁^{a₁}, …, x_n^{a_n}) is local and Frobenius (the socle is
  spanned by x₁^{a₁−1}⋯x_n^{a_n−1}); a graded algebra with a nilpotent augmentation ideal is local;
  truncations by total degree are local, and Frobenius exactly in the cases to be determined and
  stated.
- **Artinian rings.** Units of a local ring are the complement of the maximal ideal; a finite
  commutative ring is a product of local rings; a nilpotent ideal lies in the Jacobson radical; the
  Wedderburn–Artin theorem for semisimple rings (check what Mathlib has and fill the gaps).
- **Galois rings and finite chain rings.** GR(p^k, r) := (ℤ/p^k)[x]/(f) for a monic f whose
  reduction mod p is irreducible of degree r, modeled as a `StructAlg` over `ZMod (p^k)`: a local
  ring with maximal ideal (p), residue field 𝔽_{p^r}, order p^{kr}, and independent of the choice of
  f up to isomorphism; ℤ/n ≅ ∏ ℤ/p^{e}.
- **Orders and rings of integers.** Each order is modeled as a `StructAlg` over ℤ with its basis
  (ℤ[i] with 1, i; ℤ[ω] with 1, ω; ℤ[√d] with 1, √d; ℤ[(1 + √d)/2]), with an isomorphism to the
  Mathlib type where one exists (`GaussianInt`, `Zsqrtd`). Prove: ℤ[i] and ℤ[ω] are Euclidean;
  ℤ[√−5] is not a UFD (2·3 = (1 + √−5)(1 − √−5) with irreducible factors); for squarefree d the ring
  of integers of ℚ(√d) is ℤ[√d] when d ≡ 2, 3 mod 4 and ℤ[(1 + √d)/2] when d ≡ 1 mod 4; ℤ[ζ_n] is
  the ring of integers of ℚ(ζ_n) (check Mathlib).
- **Matrix rings.** M_n(R) is simple when R is a field, and M_n(D) is simple and Artinian for a
  division ring D; the center of M_n(R).

## Tier 1: field theory (`lean/OpenTanuki/FieldTheory/`)

- **Finite field models with certificates.** `FFModel p n f` as fixed above, with an irreducibility
  certificate checked in the kernel (Rabin's test: x^{p^n} ≡ x mod f and gcd(x^{p^{n/q}} − x, f) = 1
  for each prime q ∣ n, with the gcds certified by Bézout coefficients), its `Field` instance, and
  an isomorphism with `GaloisField p n`; Conway polynomials for the (p, n) the catalogue uses, as
  data with their certificates.
- **Structure of finite fields.** The multiplicative group is cyclic; the Frobenius x ↦ x^p
  generates Gal(𝔽_{p^n}/𝔽_p) ≅ ℤ/n; subfields correspond to divisors of n; trace and norm are
  surjective; normal bases exist (state and prove if within reach).
- **Number fields.** Each number field is modeled as a `StructAlg` over ℚ (or `AdjoinRoot`) with a
  power basis, with an isomorphism to Mathlib's types; quadratic fields ℚ(√d) with their degree,
  integral basis, discriminant, norm, and trace; cyclotomic fields ℚ(ζ_n) of degree φ(n) with Galois
  group (ℤ/n)^× (check what Mathlib has).
- **Field extension maps.** For a finite extension L/K with a basis: multiplication as a bilinear
  map with its structure tensor, inversion as the rational map adj(M_a)e₀/det M_a (the catalogue's
  `inverseRational`), the norm and trace as polynomial maps equal to the determinant and trace of the
  multiplication matrix, the Frobenius or a Galois automorphism as a linear map, and the minimal and
  characteristic polynomials of an element as polynomial maps of its coordinates.

## Tier 2: complexity of these structures

These need the Tier 2 results of `GOAL.md` (in particular Alder–Strassen); coordinate with whoever
proves those, and state the results here in terms of `OpenTanuki.algebraRank`, `tensorRank`, and
`borderRank`.

- **Group algebras.** R(K[G]) ≥ 2|G| − k(G) for a finite group G over an algebraically closed field
  of characteristic not dividing |G| (Alder–Strassen and Wedderburn); over ℚ for abelian G,
  R(ℚ[G]) = 2|G| − (number of cyclic subgroups of G) (Alder–Strassen, Perlis–Walker, and the Chinese
  remainder upper bound), which gives Winograd's 2n − τ(n) for ℤ/n; R(K[G]) = |G| for abelian G over
  an algebraically closed field of good characteristic (diagonalization by the DFT).
- **Pospelov's theorem** (arXiv:1003.4679): over an algebraically closed field of good
  characteristic, R(K[G]) = 2|G| − k(G) exactly when every irreducible degree of G is at most 2;
  with the exact ranks of the dihedral, dicyclic, semidihedral, and generalized quaternion group
  algebras that follow from it.
- **Tensors of structures.** The structure tensor of an abelian group over an algebraically closed
  field of good characteristic is equivalent to the unit tensor of size |G|; over 𝔽_p, the tensor of
  (ℤ/p)ⁿ is the multiplication tensor of 𝔽_p[x₁, …, x_n]/(x_i^p), equivalently the cap-set tensor.
  For quasigroups: every quasigroup tensor of order n has border rank at least n, and rank and
  border rank depend only on the main class (from the isotopy and parastrophy theorems of Tier 0).
- **Laurent and multivariate polynomial multiplication.** For finite supports A and B in ℤ^r, the
  multiplication of Laurent polynomials supported on A and B has border rank |A + B| over every field
  (lower bound: the tensor is concise in the output; upper bound: evaluation and interpolation over
  an infinite extension, and border rank does not change under extension), and rank |A + B| over
  every infinite field. Over a finite field 𝔽_q the size of the field is not enough (x⁰ and x^{q−1}
  agree on 𝔽_q^×), so state rank results there only for box supports, where the tensor is a
  Kronecker product of univariate products and the rank is ∏_i (m_i + n_i − 1) when
  q ≥ max_i (m_i + n_i − 2) (interpolation with the point at infinity). Kronecker substitution
  reduces box supports to univariate products.
- **Fourier transforms.** The DFT of a finite abelian group as a product of one-dimensional DFTs
  through the Chinese remainder theorem (Good–Thomas) and the Cooley–Tukey factorization, as
  straight-line programs with operation counts, so that O(|G| log |G|) upper bounds are proved in
  `Complexity/StraightLine`.
- **Multiplication in field extensions.** R(K[x]/(f)) = 2n − t for a field K with at least 2n − 2
  elements, where n = deg f and t is the number of distinct irreducible factors (Winograd; a special
  case of Alder–Strassen with the CRT upper bound); in particular the rank of multiplication in
  𝔽_{q^n} over 𝔽_q is 2n − 1 exactly when n ≤ q/2 + 1 (de Groote's lower bound and interpolation at
  q + 1 points of the projective line); exact small ranks over 𝔽_q by certificates, against the
  table of Ballet et al. (Russian Math. Surveys 76(1), 2021, arXiv:1906.07456).

## Tier 3: longer-range results

- **Simple groups.** Simplicity of the remaining classical groups (PΩ), of the exceptional groups of
  Lie type, and of the Suzuki and Ree groups; sporadic groups as `PermGroup`s from explicit
  generators (Mathieu groups on 11, 12, 22, 23, 24 points, and others of small degree) with their
  orders and simplicity proved by the certificates of Tier 0. Two 2026 projects define 14 or 15
  sporadic groups with simplicity proofs (Höhn, arXiv:2609.35847, under a custom license; and the
  Apache-2.0 repository KitaKen1/finite-simple-groups-lean); check their licenses before reusing
  anything, and credit them in docstrings. The Monster, the Baby Monster, and the other large
  sporadic groups can at most be defined by presentations (the Bimonster as a quotient of the Coxeter
  group Y₅₅₅); no property beyond the definition is claimed for them without a proof.
- **Clausen's FFT for symmetric groups** and Baum's bound for supersolvable groups, as programs.
- **The Cohn–Umans theorem:** if G realizes ⟨n, m, p⟩ through subsets with the triple product
  property, then (nmp)^{ω/3} ≤ Σ_i d_i^ω.
- **Chudnovsky–Chudnovsky bounds** for multiplication in finite field extensions (needs Riemann–Roch
  over finite fields), as already listed in `GOAL.md`.
- **Moufang loops:** Moufang's theorem on diassociativity, the Paige loops M*(q) as the finite
  simple nonassociative Moufang loops, and the octonion loop of order 16 as a Moufang loop.

## Workstreams and order

The items above split into workstreams that can run in parallel once their interfaces exist:
(1) tables, quasigroups, loops, and the algebra of a structure; (2) group-algebra maps, group laws in
coordinates, and group theory; (3) certificates (Schreier–Sims, coset tables, simplicity, Smith
normal form, irreducibility); (4) finitely generated abelian groups; (5) ring and field theory;
(6) the property vocabulary and the graph generator; (7) Tier 0.5 representation theory, in this
order: exact arithmetic, representations and equivariant maps, Lie algebra representations and sl₂,
algebraic groups and the Lie group families, SU(2), SO(3), and Clebsch-Gordan, finite groups, and
association schemes with quasigroups and loops; (8) character tables and decompositions (Tier 1);
(9) Tier 2 complexity, after the Alder–Strassen work of `GOAL.md`. Workstream 1 lands `Structures/Table.lean`, `Quasigroup.lean`, `Loop.lean`, and
`MagmaAlgebra.lean` first, since most others build on them.

## Report

Each agent reports what it proved (module and theorem names), the interfaces it landed, what it
stated but could not prove, any decision of the section "Architecture" that it could not follow and
why, build times, and peak memory.
