import OpenTanuki.AlgebraicGroups.Unitary

/-! The unitary groups and their maps: O000859 (Unitary groups), M002821 (Unitary group
multiplication), M002822 (Unitary group inverse), and M002823 (Unitary group conjugation).

The unitary group `U(n)` is the real algebraic group of the orthogonal `2n × 2n` matrices that
commute with the complex structure, the real forms `[[A, -B], [B, A]]` of the complex unitary
matrices `A + iB` (the framework's `MatrixAlgGroup.unitary n`). A point is stored by the entries
of `A` followed by those of `B`, each in row-major order. The maps are written over a commutative
ring `R`; the record's base ring is `ℝ`, and the formulas, with integer coefficients, are the same
over every commutative ring. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial Matrix GroupTheory.Coordinates

universe v

/-- The unitary group `U(n)`, the real algebraic group whose points over a commutative `ℝ`-algebra
`S` are the `2n × 2n` matrices `g` over `S` with `gᵀ g = 1` that commute with the complex
structure `[[0, -1], [1, 0]]`. -/
noncomputable abbrev UnitaryGroups (n : ℕ) : MatrixAlgGroup.{0, v} ℝ (n + n) :=
  MatrixAlgGroup.unitary.{v} n

/-- The product `(A + iB)(C + iD) := (AC - BD) + i(AD + BC)` of points of `U(n)` stored by their
real and imaginary parts, on the entries of `A`, `B`, `C`, and `D` in this order, each in
row-major order. -/
noncomputable def unitaryGroupMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n + n * n) → MvPolynomial (Fin ((n * n + n * n) + (n * n + n * n))) R :=
  let A := matrixVariables R (n := n) (Fin.castAdd (n * n + n * n) ∘ Fin.castAdd (n * n))
  let B := matrixVariables R (n := n) (Fin.castAdd (n * n + n * n) ∘ Fin.natAdd (n * n))
  let C := matrixVariables R (n := n) (Fin.natAdd (n * n + n * n) ∘ Fin.castAdd (n * n))
  let D := matrixVariables R (n := n) (Fin.natAdd (n * n + n * n) ∘ Fin.natAdd (n * n))
  Fin.append (vecOfMatrix (A * C - B * D)) (vecOfMatrix (A * D + B * C))

/-- The real form `[[A, -B], [B, A]]` of the complex matrix `A + iB` with the coordinates `v`, the
entries of `A` followed by those of `B` in row-major order: the point of `UnitaryGroups n` (the
framework's `MatrixAlgGroup.realForm` of `A + iB`) that the maps of this module store by `v`. -/
def UnitaryGroups.point {S : Type*} [CommRing S] {n : ℕ} (v : Fin (n * n + n * n) → S) :
    Matrix (Fin (n + n)) (Fin (n + n)) S :=
  let A := Matrix.of fun i j => v (Fin.castAdd (n * n) (finProdFinEquiv (i, j)))
  let B := Matrix.of fun i j => v (Fin.natAdd (n * n) (finProdFinEquiv (i, j)))
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A (-B) B A)

/-- The index of the transposed entry: `(i, j) ↦ (j, i)` in the row-major flattening. -/
def LieGroups.transposeIndex (n : ℕ) (k : Fin (n * n)) : Fin (n * n) :=
  finProdFinEquiv ((finProdFinEquiv.symm k).2, (finProdFinEquiv.symm k).1)

/-- The inverse in `U(n)`, the conjugate transpose `A + iB ↦ Aᵀ - iBᵀ`, as a linear map on the
entries of `A` followed by those of `B`. -/
def unitaryGroupInverse (n : ℕ) (R : Type*) [CommRing R] :
    (Fin (n * n + n * n) → R) →ₗ[R] (Fin (n * n + n * n) → R) where
  toFun v k := Fin.addCases (fun i => v (Fin.castAdd (n * n) (LieGroups.transposeIndex n i)))
    (fun i => -v (Fin.natAdd (n * n) (LieGroups.transposeIndex n i))) k
  map_add' v w := by
    funext k
    induction k using Fin.addCases with
    | left i => simp only [Fin.addCases_left, Pi.add_apply]
    | right i => simp only [Fin.addCases_right, Pi.add_apply, neg_add]
  map_smul' c v := by
    funext k
    induction k using Fin.addCases with
    | left i => simp only [Fin.addCases_left, Pi.smul_apply, RingHom.id_apply]
    | right i => simp only [Fin.addCases_right, Pi.smul_apply, smul_neg, RingHom.id_apply]

/-- Conjugation in `U(n)`, `(A + iB)(C + iD)(Aᵀ - iBᵀ)`, on the entries of `A`, `B`, `C`, and `D`
in this order, with the result stored by its real and imaginary parts. -/
noncomputable def unitaryGroupConjugation (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n + n * n) → MvPolynomial (Fin ((n * n + n * n) + (n * n + n * n))) R :=
  let A := matrixVariables R (n := n) (Fin.castAdd (n * n + n * n) ∘ Fin.castAdd (n * n))
  let B := matrixVariables R (n := n) (Fin.castAdd (n * n + n * n) ∘ Fin.natAdd (n * n))
  let C := matrixVariables R (n := n) (Fin.natAdd (n * n + n * n) ∘ Fin.castAdd (n * n))
  let D := matrixVariables R (n := n) (Fin.natAdd (n * n + n * n) ∘ Fin.natAdd (n * n))
  let P := A * C - B * D
  let Q := A * D + B * C
  Fin.append (vecOfMatrix (P * Aᵀ + Q * Bᵀ)) (vecOfMatrix (Q * Aᵀ - P * Bᵀ))

end Catalogue
