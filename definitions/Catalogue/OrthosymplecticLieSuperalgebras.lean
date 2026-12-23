import Catalogue.Support.LeibnizNilpotent

/-! The orthosymplectic Lie superalgebras `𝔬𝔰𝔭(1|2n)` and their bracket: O000219 (Orthosymplectic
Lie superalgebras osp(1|2n)) and M000469 (Supercommutator of the orthosymplectic Lie superalgebras
osp(1|2n)).

The superalgebra `𝔬𝔰𝔭(1|2n)` consists of supermatrices on `F^{1|2n}` with the even basis vector
`v_0` and the odd basis vectors `v_1, …, v_{2n}`, here `(2n + 1) × (2n + 1)` matrices whose rows and
columns are indexed by `0, …, 2n`. It is given by its structure constants in the record's basis: the
even elements `E_{ij} - E_{n+j,n+i}` for `1 ≤ i, j ≤ n`, then `E_{i,n+j} + E_{j,n+i}` and then
`E_{n+i,j} + E_{n+j,i}` for `1 ≤ i ≤ j ≤ n`, each in lexicographic order of `(i, j)`, followed by
the odd elements `x_k` with `x_k v_0 = v_k` for `1 ≤ k ≤ 2n`, which are `x_k = E_{k,0} - E_{0,n+k}`
and `x_{n+k} = E_{n+k,0} + E_{0,k}` for `1 ≤ k ≤ n`. The constants are the coordinates of the
supercommutators of these matrices, and the product is the bracket. For `i = j` the elements
`E_{i,n+j} + E_{j,n+i}` and `E_{n+i,j} + E_{n+j,i}` are `2 E_{i,n+i}` and `2 E_{n+i,i}`, as in the
record, so that coordinates along them are halved entries. Mathlib has no class of Lie
superalgebras, so no instance encodes the super Jacobi identity. The record asks for a
characteristic other than two, kept as the instance argument `Invertible (2 : F)`. For `n = 0` the
type is the zero algebra; the record takes `n ≥ 1`. -/

namespace Catalogue

open OpenTanuki Module

namespace OrthosymplecticLieSuperalgebras

/-- The matrix unit `E_{ij}` of size `2n + 1`, with rows and columns indexed by `0, …, 2n`. -/
def unitMat (n : ℕ) (R : Type*) [CommRing R] (i j : ℕ) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R :=
  fun r s => if (r : ℕ) = i ∧ (s : ℕ) = j then 1 else 0

/-- The pairs `(i, j)` with `1 ≤ i ≤ j ≤ n` in lexicographic order. -/
def upperPairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => ((List.range n).filter fun j => i ≤ j).map fun j => (i + 1, j + 1)

/-- The number `n(n + 1)/2` of pairs `(i, j)` with `1 ≤ i ≤ j ≤ n`. -/
def tri (n : ℕ) : ℕ := n * (n + 1) / 2

/-- The parity of the basis element at the index `a`: `0` for the `n(2n + 1)` even ones and `1` for
the odd ones after them. -/
def parity (n a : ℕ) : ℕ := if n ^ 2 + 2 * tri n ≤ a then 1 else 0

/-- The basis matrix at the index `a`, in the order of the record. -/
def basisMat (n : ℕ) (R : Type*) [CommRing R] (a : ℕ) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R :=
  if a < n ^ 2 then
    let i := a / n + 1
    let j := a % n + 1
    unitMat n R i j - unitMat n R (n + j) (n + i)
  else if a < n ^ 2 + tri n then
    let p := (upperPairs n).getD (a - n ^ 2) (0, 0)
    unitMat n R p.1 (n + p.2) + unitMat n R p.2 (n + p.1)
  else if a < n ^ 2 + 2 * tri n then
    let p := (upperPairs n).getD (a - n ^ 2 - tri n) (0, 0)
    unitMat n R (n + p.1) p.2 + unitMat n R (n + p.2) p.1
  else
    let k := a - n ^ 2 - 2 * tri n + 1
    if k ≤ n then unitMat n R k 0 - unitMat n R 0 (n + k)
    else unitMat n R k 0 + unitMat n R 0 (k - n)

/-- The entry of a matrix at the position `(i, j)`, read as zero outside the matrix. -/
def entry (n : ℕ) {R : Type*} [CommRing R] (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R)
    (i j : ℕ) : R :=
  ∑ r : Fin (2 * n + 1), ∑ s : Fin (2 * n + 1), if (r : ℕ) = i ∧ (s : ℕ) = j then M r s else 0

/-- The coordinate at the index `c` of a matrix of `𝔬𝔰𝔭(1|2n)`: its entry `(i, j)`, `(i, n + j)`,
`(n + i, j)`, or `(k, 0)` at the position of the leading matrix unit of the basis element at `c`,
divided by `2` for the elements `2 E_{i,n+i}` and `2 E_{n+i,i}` that the pairs `i = j` give. -/
def coord (n : ℕ) {R : Type*} [CommRing R] [Invertible (2 : R)] (c : ℕ)
    (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R) : R :=
  if c < n ^ 2 then entry n M (c / n + 1) (c % n + 1)
  else if c < n ^ 2 + tri n then
    let p := (upperPairs n).getD (c - n ^ 2) (0, 0)
    (if p.1 = p.2 then ⅟2 else 1) * entry n M p.1 (n + p.2)
  else if c < n ^ 2 + 2 * tri n then
    let p := (upperPairs n).getD (c - n ^ 2 - tri n) (0, 0)
    (if p.1 = p.2 then ⅟2 else 1) * entry n M (n + p.1) p.2
  else entry n M (c - n ^ 2 - 2 * tri n + 1) 0

/-- The structure constants of `𝔬𝔰𝔭(1|2n)`: the coordinates of the supercommutator
`[X_a, X_b] := X_a X_b - (-1)^{|X_a||X_b|} X_b X_a` of the basis matrices at the indices `a` and
`b`. -/
def tensor (n : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)] :
    Tensor (n * (2 * n + 1) + 2 * n) (n * (2 * n + 1) + 2 * n) (n * (2 * n + 1) + 2 * n) R :=
  fun a b c =>
    coord n c (basisMat n R a * basisMat n R b -
      (-1) ^ (parity n a * parity n b) • (basisMat n R b * basisMat n R a))

end OrthosymplecticLieSuperalgebras

/-- The orthosymplectic Lie superalgebra `𝔬𝔰𝔭(1|2n)` over a field `F` of characteristic other than
two: the supermatrices `X` in `𝔤𝔩(1|2n)` with `β(Xu, w) + (-1)^{|X||u|} β(u, Xw) = 0`, with the
record's basis and the supercommutator `[X, Y] := XY - (-1)^{|X||Y|} YX` of homogeneous elements,
extended bilinearly, as product. For `n = 0` it is the zero algebra; the record takes `n ≥ 1`. -/
abbrev OrthosymplecticLieSuperalgebras (n : ℕ)
    (F : Type*) [Field F] [Invertible (2 : F)] : Type _ :=
  StructAlg F (OrthosymplecticLieSuperalgebras.tensor n F)

/-- The basis of `𝔬𝔰𝔭(1|2n)` in the record's order. -/
noncomputable def OrthosymplecticLieSuperalgebras.basis (n : ℕ) (F : Type*) [Field F]
    [Invertible (2 : F)] :
    Basis (Fin (n * (2 * n + 1) + 2 * n)) F (OrthosymplecticLieSuperalgebras n F) :=
  StructAlg.basis

/-- The supercommutator of `𝔬𝔰𝔭(1|2n)`, the bilinear map `(x, y) ↦ [x, y]`, the product of
`OrthosymplecticLieSuperalgebras n F`. -/
noncomputable def orthosymplecticLieSuperbracket (n : ℕ)
    (F : Type*) [Field F] [Invertible (2 : F)] :
    OrthosymplecticLieSuperalgebras n F →ₗ[F] OrthosymplecticLieSuperalgebras n F →ₗ[F]
      OrthosymplecticLieSuperalgebras n F :=
  LinearMap.mul F (OrthosymplecticLieSuperalgebras n F)

end Catalogue
