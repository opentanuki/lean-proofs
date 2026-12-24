import Catalogue.AffineGroups

/-! The similarity groups and their maps: O000871 (Similarity groups), M002847 (Similarity group
multiplication), and M002848 (Similarity group inverse).

The similarity group `Sim(n)` over a commutative ring `R` is the affine extension of the conformal
orthogonal group (the framework's `MatrixAlgGroup.similarity n`). A point is stored by the entries of
its linear part `A` in row-major order followed by its translation `b`, and its inverse
`(λ⁻¹ Aᵀ, -λ⁻¹ Aᵀ b)` has the multiplier `λ = ∑_k A_k1²` as denominator. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial Matrix GroupTheory.Coordinates

universe u v

/-- The similarity group `Sim(n)` over a commutative ring `R`, whose points over a commutative
`R`-algebra `S` are the matrices `[[A, b], [0, 1]]` with `A` invertible, `Aᵀ A` scalar, and
`b ∈ Sⁿ`. -/
noncomputable abbrev SimilarityGroups (n : ℕ) (R : Type u) [CommRing R] :
    MatrixAlgGroup.{u, v} R (n + 1) :=
  MatrixAlgGroup.similarity.{u, v} n (R := R)

/-- The group law of `Sim(n)`, `(A, b)(A', b') := (AA', Ab' + b)`, on the coordinates of the first
transformation followed by those of the second. -/
noncomputable def similarityGroupMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n + n) → MvPolynomial (Fin ((n * n + n) + (n * n + n))) R :=
  affineGroupMultiplication n R

/-- The numerator `(Aᵀ, -Aᵀ b)` of the inverse of a similarity, over the multiplier
`λ = ∑_k A_k1²`. -/
noncomputable def similarityGroupInverse.numerator (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n + n) → MvPolynomial (Fin (n * n + n)) R :=
  let A := LieGroups.affineLinear R id
  let b := LieGroups.affineTranslation R id
  Fin.append (vecOfMatrix Aᵀ) (-(Aᵀ *ᵥ b))

/-- The inverse in `Sim(n)` over a field `F`, `(A, b)⁻¹ := (λ⁻¹ Aᵀ, -λ⁻¹ Aᵀ b)` with the multiplier
`λ = ∑_k A_k1²`, as rational functions of the coordinates. -/
noncomputable def similarityGroupInverse (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    Fin (n * n + n) → StraightLine.Division.RatFun (n * n + n) F :=
  fun i => algebraMap _ _ (similarityGroupInverse.numerator n F i) /
    algebraMap _ _ (∑ k, LieGroups.affineLinear F (n := n) id k 0 ^ 2)

end Catalogue
