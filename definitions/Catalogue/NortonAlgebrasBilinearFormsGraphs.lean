import Catalogue.Support.JordanNonassociative
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The Norton algebras of the bilinear forms graphs and their maps: O000226 (Norton algebras of
the bilinear forms graphs), M000476 (Norton product of the bilinear forms graphs), M000714
(Bilinear forms graph Norton algebra squaring), and M000715 (Bilinear forms graph Norton algebra
associator).

The eigenspace `V_i` of the bilinear forms graph `H_q(d, e)` has the basis of characters `ψ_B` for
the `d × e` matrices `B` of rank `i` over the field `𝔽_q` with `q` elements, and by Huang's
Theorem 1.4 the Norton product is `ψ_B ⋆ ψ_C = ψ_{B+C}` when `B + C` has rank `i` and `0`
otherwise. Here `𝔽_q` is a field `K` given with a listing `σ : Fin q ≃ K` of its elements. The
record fixes no order of the characters; here they are ordered by the lexicographic order of the
entries of their matrices in row-major order, an entry `σ a` coming before `σ b` when `a < b`: the
list `rankMatrices d e i q σ`, whose length, the dimension, is the number of matrices of rank `i`.
The record takes `1 ≤ i ≤ d ≤ e` and a field `F` of characteristic zero containing a primitive
`p`-th root of unity, `p` the characteristic of `𝔽_q`, over which the characters span `V_i`; the
multiplication table in the basis of characters does not involve the root of unity, and the
definitions, stated for all `d`, `e`, `i` and every field `F`, agree with the record under these
conditions. The squaring map takes as variables the coordinates of its input in this basis. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

namespace NortonAlgebrasBilinearFormsGraphs

/-- The lists of length `k` of elements of `K`, in lexicographic order for the listing `σ`. -/
def entryLists {q : ℕ} {K : Type*} (σ : Fin q ≃ K) : ℕ → List (List K)
  | 0 => [[]]
  | k + 1 => (List.finRange q).flatMap fun a => (entryLists σ k).map (σ a :: ·)

/-- The `d × e` matrix whose entries, in row-major order, are the elements of the list `L`. -/
def ofList {K : Type*} [Zero K] (d e : ℕ) (L : List K) : Matrix (Fin d) (Fin e) K :=
  fun r s => L.getD (e * r + s) 0

/-- The `d × e` matrices of rank `i` over `K`, in the lexicographic order of their entries in
row-major order for the listing `σ` of `K`. -/
noncomputable def rankMatrices (d e i q : ℕ) {K : Type*} [Field K] (σ : Fin q ≃ K) :
    List (Matrix (Fin d) (Fin e) K) :=
  ((entryLists σ (d * e)).map (ofList d e)).filter fun B => B.rank = i

/-- The dimension of `V_i`, the number of `d × e` matrices of rank `i` over `K`. -/
noncomputable def dim (d e i q : ℕ) {K : Type*} [Field K] (σ : Fin q ≃ K) : ℕ :=
  (rankMatrices d e i q σ).length

/-- The matrix `B` of the character `ψ_B` with index `c`, the `c`-th matrix of
`rankMatrices d e i q σ`. -/
noncomputable def matrix (d e i q : ℕ) {K : Type*} [Field K] (σ : Fin q ≃ K) (c : ℕ) :
    Matrix (Fin d) (Fin e) K :=
  (rankMatrices d e i q σ).getD c 0

/-- The structure constants of the Norton algebra in the basis of characters:
`ψ_B ⋆ ψ_C := ψ_{B+C}` if `rank(B + C) = i`, and `0` otherwise. -/
noncomputable def tensor (d e i q : ℕ) (K : Type*) [Field K] [DecidableEq K] (σ : Fin q ≃ K)
    (F : Type*) [Field F] : Tensor (dim d e i q σ) (dim d e i q σ) (dim d e i q σ) F :=
  fun a b c =>
    if (matrix d e i q σ a + matrix d e i q σ b).rank = i ∧
      matrix d e i q σ a + matrix d e i q σ b = matrix d e i q σ c then 1 else 0

end NortonAlgebrasBilinearFormsGraphs

/-- The Norton algebra `N(H_q(d, e), V_i)` of the eigenspace `V_i` of the bilinear forms graph
`H_q(d, e)` over a field `F`, with `𝔽_q` given as the field `K` with the listing `σ`: the algebra
with the basis of characters `ψ_B`, `rank B = i`, and the product `ψ_B ⋆ ψ_C := ψ_{B+C}` if
`rank(B + C) = i` and `0` otherwise. -/
abbrev NortonAlgebrasBilinearFormsGraphs (d e i q : ℕ) (K : Type*) [Field K] [DecidableEq K]
    (σ : Fin q ≃ K) (F : Type*) [Field F] : Type _ :=
  StructAlg F (NortonAlgebrasBilinearFormsGraphs.tensor d e i q K σ F)

/-- The basis of characters `ψ_B` of `N(H_q(d, e), V_i)`, in the order of `rankMatrices`. -/
noncomputable def NortonAlgebrasBilinearFormsGraphs.basis (d e i q : ℕ) (K : Type*) [Field K]
    [DecidableEq K] (σ : Fin q ≃ K) (F : Type*) [Field F] :
    Basis (Fin (NortonAlgebrasBilinearFormsGraphs.dim d e i q σ)) F
      (NortonAlgebrasBilinearFormsGraphs d e i q K σ F) :=
  StructAlg.basis

/-- The Norton product of `N(H_q(d, e), V_i)`, the bilinear map `(x, y) ↦ x ⋆ y`. -/
noncomputable def nortonBilinearFormsProduct (d e i q : ℕ) (K : Type*) [Field K] [DecidableEq K]
    (σ : Fin q ≃ K) (F : Type*) [Field F] :
    NortonAlgebrasBilinearFormsGraphs d e i q K σ F →ₗ[F]
      NortonAlgebrasBilinearFormsGraphs d e i q K σ F →ₗ[F]
        NortonAlgebrasBilinearFormsGraphs d e i q K σ F :=
  LinearMap.mul F (NortonAlgebrasBilinearFormsGraphs d e i q K σ F)

/-- Squaring in `N(H_q(d, e), V_i)`, `x ↦ x^2 := x ⋆ x = π(x ∘ x)`: the coordinates of `x^2` as
polynomials in the coordinates of `x`. -/
noncomputable def nortonBilinearFormsSquaring (d e i q : ℕ) (K : Type*) [Field K] [DecidableEq K]
    (σ : Fin q ≃ K) (F : Type*) [Field F] :
    Fin (NortonAlgebrasBilinearFormsGraphs.dim d e i q σ) →
      MvPolynomial (Fin (NortonAlgebrasBilinearFormsGraphs.dim d e i q σ)) F :=
  diagonalPolynomial (NortonAlgebrasBilinearFormsGraphs.basis d e i q K σ F)
    (NortonAlgebrasBilinearFormsGraphs.basis d e i q K σ F)
    (LinearMap.mul F (NortonAlgebrasBilinearFormsGraphs d e i q K σ F))

/-- The associator `(x, y, z) := (x ⋆ y) ⋆ z - x ⋆ (y ⋆ z)` of `N(H_q(d, e), V_i)`, a trilinear
map. -/
noncomputable def nortonBilinearFormsAssociator (d e i q : ℕ) (K : Type*) [Field K]
    [DecidableEq K] (σ : Fin q ≃ K) (F : Type*) [Field F] :
    NortonAlgebrasBilinearFormsGraphs d e i q K σ F →ₗ[F]
      NortonAlgebrasBilinearFormsGraphs d e i q K σ F →ₗ[F]
        NortonAlgebrasBilinearFormsGraphs d e i q K σ F →ₗ[F]
          NortonAlgebrasBilinearFormsGraphs d e i q K σ F :=
  associatorMap F (NortonAlgebrasBilinearFormsGraphs d e i q K σ F)

end Catalogue
