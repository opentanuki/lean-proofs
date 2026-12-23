import Catalogue.Support.LeibnizNilpotent

/-! The queer Lie superalgebras and their bracket: O000220 (Queer Lie superalgebras) and M000470
(Supercommutator of the queer Lie superalgebras).

The superalgebra `𝔮(n)` consists of the block matrices `((A, B), (B, A))` in `𝔤𝔩(n|n)`, here indexed
by `Fin n ⊕ Fin n`, with the matrices with `B = 0` even and those with `A = 0` odd. It is given by
its structure constants in the basis of the even elements with `A = E_{ij}` followed by the odd
elements with `B = E_{ij}`, each in lexicographic order of `(i, j)`, computed as the coordinates of
the supercommutators of these matrices, and its product is the bracket. Mathlib has no class of Lie
superalgebras, so no instance encodes the super Jacobi identity. For `n = 0` the type is the zero
algebra; the record takes `n ≥ 1`. -/

namespace Catalogue

open OpenTanuki Module

namespace QueerLieSuperalgebras

/-- The matrix unit `E_{ij}` of size `n`, with `i` and `j` counted from zero. -/
def unitMat (n : ℕ) (R : Type*) [CommRing R] (i j : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun r s => if (r : ℕ) = i ∧ (s : ℕ) = j then 1 else 0

/-- The parity of the basis element at the index `a`: `0` for the first `n^2`, the even ones, and
`1` after. -/
def parity (n a : ℕ) : ℕ := if n ^ 2 ≤ a then 1 else 0

/-- The position `(i, j)`, counted from zero, of the basis element at the index `a` in its list of
even or odd elements. -/
def pos (n a : ℕ) : ℕ × ℕ := ((if n ^ 2 ≤ a then a - n ^ 2 else a) / n, a % n)

/-- The block matrix of the basis element at the index `a`: `((E_{ij}, 0), (0, E_{ij}))` for an even
and `((0, E_{ij}), (E_{ij}, 0))` for an odd element. -/
def basisMat (n : ℕ) (R : Type*) [CommRing R] (a : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  if n ^ 2 ≤ a then
    Matrix.fromBlocks 0 (unitMat n R (pos n a).1 (pos n a).2)
      (unitMat n R (pos n a).1 (pos n a).2) 0
  else
    Matrix.fromBlocks (unitMat n R (pos n a).1 (pos n a).2) 0 0
      (unitMat n R (pos n a).1 (pos n a).2)

/-- The coordinate at the index `c` of a block matrix `((A, B), (B, A))`: the entry of `A` at
`pos n c` when `c` is even and the entry of `B` there when `c` is odd. -/
def coord (n : ℕ) {R : Type*} [CommRing R] (c : ℕ) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    R :=
  ∑ r : Fin n, ∑ s : Fin n, if (r : ℕ) = (pos n c).1 ∧ (s : ℕ) = (pos n c).2 then
    (if n ^ 2 ≤ c then M (Sum.inl r) (Sum.inr s) else M (Sum.inl r) (Sum.inl s)) else 0

/-- The structure constants of `𝔮(n)`: the coordinates of the supercommutator
`[X_a, X_b] := X_a X_b - (-1)^{|X_a||X_b|} X_b X_a` of the basis matrices at the indices `a` and
`b`. -/
def tensor (n : ℕ) (R : Type*) [CommRing R] : Tensor (2 * n ^ 2) (2 * n ^ 2) (2 * n ^ 2) R :=
  fun a b c =>
    coord n c (basisMat n R a * basisMat n R b -
      (-1) ^ (parity n a * parity n b) • (basisMat n R b * basisMat n R a))

end QueerLieSuperalgebras

/-- The queer Lie superalgebra `𝔮(n)` over a field `F`: the block matrices `((A, B), (B, A))` in
`𝔤𝔩(n|n)` with the basis of even elements `A = E_{ij}` followed by odd elements `B = E_{ij}` and the
supercommutator `[X, Y] := XY - (-1)^{|X||Y|} YX` of homogeneous elements, extended bilinearly, as
product. For `n = 0` it is the zero algebra; the record takes `n ≥ 1`. -/
abbrev QueerLieSuperalgebras (n : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (QueerLieSuperalgebras.tensor n F)

/-- The basis of `𝔮(n)`: the even elements with `A = E_{ij}` and then the odd elements with
`B = E_{ij}`, each in lexicographic order of `(i, j)`. -/
noncomputable def QueerLieSuperalgebras.basis (n : ℕ) (F : Type*) [Field F] :
    Basis (Fin (2 * n ^ 2)) F (QueerLieSuperalgebras n F) :=
  StructAlg.basis

/-- The supercommutator of `𝔮(n)`, the bilinear map `(x, y) ↦ [x, y]`, the product of
`QueerLieSuperalgebras n F`. -/
noncomputable def queerLieSuperbracket (n : ℕ) (F : Type*) [Field F] :
    QueerLieSuperalgebras n F →ₗ[F] QueerLieSuperalgebras n F →ₗ[F] QueerLieSuperalgebras n F :=
  LinearMap.mul F (QueerLieSuperalgebras n F)

end Catalogue
