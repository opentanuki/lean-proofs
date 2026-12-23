import Catalogue.Support.Combinatorial
import Mathlib.Combinatorics.Enumerative.Stirling

/-! The Solomon-Tits algebras of type A and their maps: O000298 (Solomon-Tits algebras of type A),
M000548 (Multiplication of the Solomon-Tits algebras), M000895 (Solomon-Tits algebra squaring), and
M000896 (Solomon-Tits algebra commutator).

An ordered set partition `(A_1, …, A_k)` of `{1, …, n}` is written as the word of length `n` whose
entry at position `x` (from `0`) is the index `i` of the block `A_i` containing `x + 1`; these are
the words over `1, …, n` in which every index up to the largest one occurs. As in the record, the
ordered set partitions are ordered lexicographically by these words, so that the partition with a
single block comes first; their number is proved to be the Fubini number `∑_{k=1}^{n} k! S(n,
k)` for `n ≤ 3` (`length_elems`), not in general. In the product the block of `x` is `A_i ∩ B_j` for
the blocks `A_i` and `B_j` containing it, and its index counts the nonempty intersections
`A_{i'} ∩ B_{j'}` with `(i', j')` lexicographically at most `(i, j)`. The algebra is given by the
structure constants `e_A e_B := e_{AB}` through `listMonoidTensor`. The associativity of this
product is not proved here, so no ring or algebra instance is given; the tests check selected
products for `n ≤ 3`. -/

namespace Catalogue

open OpenTanuki Module

namespace SolomonTitsAlgebras

/-- The condition that a word of block indices is an ordered set partition: every index from `1`
to the largest index occurs. -/
def IsPacked (w : List ℕ) : Bool :=
  (List.range' 1 (w.foldr max 0)).all fun v => w.contains v

/-- The ordered set partitions of `{1, …, n}` as words of block indices, in lexicographic
order. -/
def elems (n : ℕ) : List (List ℕ) :=
  (words (pid n) n).filter IsPacked

/-- The product `AB := (A_1 ∩ B_1, …, A_1 ∩ B_l, A_2 ∩ B_1, …, A_k ∩ B_l)` with the empty
intersections deleted: the pair `(a_x, b_x)` of block indices of `x` is encoded as
`(n + 1) a_x + b_x`, which orders the pairs lexicographically, and the new index of `x` is one more
than the number of distinct encoded pairs below that of `x`. -/
def mul (a b : List ℕ) : List ℕ :=
  let keys := List.zipWith (fun x y => (a.length + 1) * x + y) a b
  keys.map fun k => ((keys.filter (· < k)).eraseDups).length + 1

/-- The structure constants `e_A e_B := e_{AB}` in the basis of ordered set partitions. -/
def tensor (n : ℕ) (F : Type*) [Field F] :
    Tensor (elems n).length (elems n).length (elems n).length F :=
  listMonoidTensor (elems n) mul F

/-- For `1 ≤ n ≤ 3` there are `∑_{k=1}^{n} k! S(n, k)` ordered set partitions, the Fubini numbers
`1, 3, 13`, where `S(n, k)` is a Stirling number of the second kind. -/
theorem length_elems : ∀ n < 4, 0 < n →
    (elems n).length = ∑ k ∈ Finset.Icc 1 n, k.factorial * Nat.stirlingSecond n k := by
  decide

end SolomonTitsAlgebras

/-- The Solomon-Tits algebra `Σ_n` over a field `F`: the algebra with basis `e_A` for the ordered
set partitions `A` of `{1, …, n}` and product `e_A e_B := e_{AB}`, where `AB` lists the nonempty
intersections `A_i ∩ B_j` in the lexicographic order of `(i, j)`. The record takes `n ≥ 1`; the
definition also accepts `n = 0`. -/
abbrev SolomonTitsAlgebras (n : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (SolomonTitsAlgebras.tensor n F)

/-- The basis `e_A` of `Σ_n`, in the lexicographic order of the words of block indices. -/
noncomputable def SolomonTitsAlgebras.basis (n : ℕ) (F : Type*) [Field F] :
    Basis (Fin (SolomonTitsAlgebras.elems n).length) F (SolomonTitsAlgebras n F) :=
  StructAlg.basis

/-- Multiplication of the Solomon-Tits algebra, the bilinear map `(x, y) ↦ xy` of `Σ_n`, whose
coordinates are `z_C := ∑_{AB = C} x_A y_B`. The record takes `n ≥ 1`; the definition also accepts
`n = 0`. -/
noncomputable def solomonTitsMultiplication (n : ℕ) (F : Type*) [Field F] :
    SolomonTitsAlgebras n F →ₗ[F] SolomonTitsAlgebras n F →ₗ[F] SolomonTitsAlgebras n F :=
  LinearMap.mul F (SolomonTitsAlgebras n F)

/-- Squaring in `Σ_n`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis `e_A` as polynomials
in the coordinates of `x`. The record takes `n ≥ 1`; the definition also accepts `n = 0`. -/
noncomputable def solomonTitsSquaring (n : ℕ) (F : Type*) [Field F] :
    Fin (SolomonTitsAlgebras.elems n).length →
      MvPolynomial (Fin (SolomonTitsAlgebras.elems n).length) F :=
  diagonalPolynomial (SolomonTitsAlgebras.basis n F) (SolomonTitsAlgebras.basis n F)
    (LinearMap.mul F (SolomonTitsAlgebras n F))

/-- The commutator of `Σ_n`, the bilinear map `(x, y) ↦ xy - yx`. The record takes `n ≥ 1`; the
definition also accepts `n = 0`. -/
noncomputable def solomonTitsCommutator (n : ℕ) (F : Type*) [Field F] :
    SolomonTitsAlgebras n F →ₗ[F] SolomonTitsAlgebras n F →ₗ[F] SolomonTitsAlgebras n F :=
  LinearMap.mul F (SolomonTitsAlgebras n F) - (LinearMap.mul F (SolomonTitsAlgebras n F)).flip

end Catalogue
