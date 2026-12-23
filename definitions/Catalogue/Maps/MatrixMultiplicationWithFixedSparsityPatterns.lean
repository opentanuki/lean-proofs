import Catalogue.Support.Matrices
import OpenTanuki.Catalogue.StructuredProducts

/-! Matrix multiplication with fixed sparsity patterns: M000222 (Matrix multiplication with fixed
sparsity patterns), the bilinear map of the library's `Structured.productTensor` for the positions
of `P`, of `Q`, and of the output support, each in row-major order. The record asks for nonempty
patterns with a nonempty output support; the definition accepts all patterns and agrees with the
record under these conditions. The numbers `s`, `t`, and `r` of the record are the lengths of the
lists of positions. -/

namespace Catalogue

open OpenTanuki

/-- The positions `(i, k)` of the output support of the patterns `P` and `Q`, those for which some
`j` has `(i, j) ∈ P` and `(j, k) ∈ Q`, in row-major order. -/
def sparsityOutputPositions {a b c : ℕ} (P : Finset (Fin a × Fin b))
    (Q : Finset (Fin b × Fin c)) : List (Fin a × Fin c) :=
  rowMajorPositions a c fun x => decide (∃ j, (x.1, j) ∈ P ∧ (j, x.2) ∈ Q)

/-- The product `Z = XY` of an `a × b` matrix `X` that vanishes outside the positions `P` and a
`b × c` matrix `Y` that vanishes outside `Q` over `R`, given by their entries at the positions of
`P` and of `Q` in row-major order: the entries `Z_ik := ∑_{j : (i,j) ∈ P, (j,k) ∈ Q} x_ij y_jk` at
the positions of the output support in row-major order. -/
def matrixMultiplicationWithFixedSparsityPatterns (R : Type*) [CommRing R] (a b c : ℕ)
    (P : Finset (Fin a × Fin b)) (Q : Finset (Fin b × Fin c)) :
    (Fin (rowMajorPositions a b fun x => decide (x ∈ P)).length → R) →ₗ[R]
      (Fin (rowMajorPositions b c fun x => decide (x ∈ Q)).length → R) →ₗ[R]
        (Fin (sparsityOutputPositions P Q).length → R) :=
  tensorBilin (Structured.productTensor R (rowMajorPositions a b fun x => decide (x ∈ P)) 0
    (rowMajorPositions b c fun x => decide (x ∈ Q)) 0 (sparsityOutputPositions P Q))

end Catalogue
