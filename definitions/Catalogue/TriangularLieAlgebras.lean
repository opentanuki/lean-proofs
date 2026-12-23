import Catalogue.Support.LeibnizNilpotent

/-! The Lie algebras of upper triangular matrices and their maps: O000212 (Lie algebras of upper
triangular matrices), M000462 (Bracket of the triangular Lie algebras), and M000952 (Upper
triangular Lie algebra p-map).

For `n ≥ 2`, the Lie algebra `𝔫_n(F)` of strictly upper triangular matrices (`strict` true) has the
basis `E_{ij}` for `i < j`, and the Lie algebra `𝔟_n(F)` of trace-zero upper triangular matrices
(`strict` false) has the same basis followed by `E_{ii} - E_{i+1,i+1}` for `1 ≤ i ≤ n - 1`. As in
the record, the `E_{ij}` are in lexicographic order of `(i, j)`, as listed by
`TriangularLieAlgebras.pairs n` with indices counted from zero, and the `E_{ii} - E_{i+1,i+1}`
follow in increasing order of `i`. The algebra is given by its structure constants, the coordinates
of the commutators `XY - YX` of the basis matrices, and its product is the bracket. The coordinate
of a matrix along `E_{ij}` is its entry `(i, j)`, and along `E_{ii} - E_{i+1,i+1}` it is the sum of
its first `i` diagonal entries. The bracket is proved alternating, but the Jacobi identity is not
proved for all `n`, so no Lie ring instance is given; the tests check it on basis elements for
`n = 3`. The `p`-map is defined over a field of characteristic `p`, with polynomial coordinates in
the coordinates of its input. The definitions make sense for every `n`, and the record takes
`n ≥ 2`. -/

namespace Catalogue

open OpenTanuki Module

namespace TriangularLieAlgebras

/-- The positions `(i, j)` with `i < j < n`, counted from zero, in lexicographic order. -/
def pairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => ((List.range n).filter fun j => i < j).map fun j => (i, j)

/-- The dimension: `n(n - 1)/2` for `𝔫_n` and `n(n + 1)/2 - 1` for `𝔟_n`. -/
def dim (n : ℕ) (strict : Bool) : ℕ := if strict then n * (n - 1) / 2 else n * (n + 1) / 2 - 1

/-- The matrix unit `E_{ij}` of size `n`, with `i` and `j` counted from zero. -/
def unitMat (n : ℕ) (R : Type*) [CommRing R] (i j : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun r s => if (r : ℕ) = i ∧ (s : ℕ) = j then 1 else 0

/-- The basis matrix at the index `a`: `E_{ij}` for the `a`-th position `(i, j)` of `pairs n`, and
`E_{tt} - E_{t+1,t+1}` at the index `n(n - 1)/2 + t` for `𝔟_n`. -/
def basisMat (n : ℕ) (R : Type*) [CommRing R] (a : ℕ) : Matrix (Fin n) (Fin n) R :=
  if a < n * (n - 1) / 2 then
    unitMat n R ((pairs n).getD a (0, 0)).1 ((pairs n).getD a (0, 0)).2
  else
    unitMat n R (a - n * (n - 1) / 2) (a - n * (n - 1) / 2) -
      unitMat n R (a - n * (n - 1) / 2 + 1) (a - n * (n - 1) / 2 + 1)

/-- The entry of a matrix at the position `(i, j)`, read as zero outside the matrix. -/
def entry {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) (i j : ℕ) : R :=
  ∑ r : Fin n, ∑ s : Fin n, if (r : ℕ) = i ∧ (s : ℕ) = j then M r s else 0

/-- The coordinate at the index `c` of a matrix of the algebra: its entry `(i, j)` along `E_{ij}`,
and the sum `M_{00} + ⋯ + M_{tt}` of diagonal entries along `E_{tt} - E_{t+1,t+1}`. -/
def coord {n : ℕ} {R : Type*} [CommRing R] (c : ℕ) (M : Matrix (Fin n) (Fin n) R) : R :=
  if c < n * (n - 1) / 2 then entry M ((pairs n).getD c (0, 0)).1 ((pairs n).getD c (0, 0)).2
  else ∑ l ∈ Finset.range (c - n * (n - 1) / 2 + 1), entry M l l

/-- Entries of a negated matrix. -/
theorem entry_neg {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) (i j : ℕ) :
    entry (-M) i j = -entry M i j := by
  simp only [entry, Matrix.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by split_ifs <;> simp

/-- Coordinates of a negated matrix. -/
theorem coord_neg {n : ℕ} {R : Type*} [CommRing R] (c : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    coord c (-M) = -coord c M := by
  unfold coord
  split_ifs
  · exact entry_neg M _ _
  · simp only [entry_neg, Finset.sum_neg_distrib]

/-- The structure constants of `𝔫_n` and `𝔟_n`: the coordinates of the commutator
`[X_a, X_b] := X_a X_b - X_b X_a` of the basis matrices at the indices `a` and `b`. -/
def tensor (n : ℕ) (strict : Bool) (R : Type*) [CommRing R] :
    Tensor (dim n strict) (dim n strict) (dim n strict) R :=
  fun a b c => coord c (basisMat n R a * basisMat n R b - basisMat n R b * basisMat n R a)

end TriangularLieAlgebras

/-- The Lie algebra `𝔱_n(F)` of upper triangular matrices over a field `F`: the strictly upper
triangular matrices `𝔫_n(F)` when `strict` is true and the trace-zero upper triangular matrices
`𝔟_n(F)` when it is false, with the bracket `[X, Y] := XY - YX`, the product of this type. -/
abbrev TriangularLieAlgebras (n : ℕ) (strict : Bool) (F : Type*) [Field F] : Type _ :=
  StructAlg F (TriangularLieAlgebras.tensor n strict F)

/-- The basis of `𝔫_n(F)` or `𝔟_n(F)`: the `E_{ij}` for `i < j` in lexicographic order, followed for
`𝔟_n` by `E_{ii} - E_{i+1,i+1}` for `1 ≤ i ≤ n - 1`. -/
noncomputable def TriangularLieAlgebras.basis (n : ℕ) (strict : Bool) (F : Type*) [Field F] :
    Basis (Fin (TriangularLieAlgebras.dim n strict)) F (TriangularLieAlgebras n strict F) :=
  StructAlg.basis

/-- The bracket of `𝔱_n(F)` is alternating. -/
theorem TriangularLieAlgebras.mul_self (n : ℕ) (strict : Bool) (F : Type*) [Field F]
    (x : TriangularLieAlgebras n strict F) : x * x = 0 := by
  refine StructAlg.mul_self_of_tensor (fun a b c => ?_) (fun a c => ?_) x
  · simp only [TriangularLieAlgebras.tensor]
    rw [← neg_sub, TriangularLieAlgebras.coord_neg]
  · simp [TriangularLieAlgebras.tensor, TriangularLieAlgebras.coord, TriangularLieAlgebras.entry]

/-- The bracket of `𝔱_n(F)`, the bilinear map `(x, y) ↦ [x, y]`, the product of
`TriangularLieAlgebras n strict F`. -/
noncomputable def triangularLieBracket (n : ℕ) (strict : Bool) (F : Type*) [Field F] :
    TriangularLieAlgebras n strict F →ₗ[F] TriangularLieAlgebras n strict F →ₗ[F]
      TriangularLieAlgebras n strict F :=
  LinearMap.mul F (TriangularLieAlgebras n strict F)

/-- The `p`-map `x ↦ x^{[p]} := x^p` of `𝔱_n(F)` over a field `F` of characteristic `p`: the
coordinates of the `p`-th matrix power of `x = ∑ a, x_a X_a` as polynomials in the coordinates `x_a`
of `x`. -/
noncomputable def triangularLiePMap (n : ℕ) (strict : Bool) (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [CharP F p] :
    Fin (TriangularLieAlgebras.dim n strict) →
      MvPolynomial (Fin (TriangularLieAlgebras.dim n strict)) F :=
  fun c => TriangularLieAlgebras.coord c
    ((∑ a : Fin (TriangularLieAlgebras.dim n strict),
      (MvPolynomial.X a : MvPolynomial (Fin (TriangularLieAlgebras.dim n strict)) F) •
        TriangularLieAlgebras.basisMat n (MvPolynomial (Fin (TriangularLieAlgebras.dim n strict)) F)
          (a : ℕ)) ^ p)

end Catalogue
