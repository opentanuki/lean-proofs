import OpenTanuki.AlgebraicGroups.Affine

/-! The affine groups and their maps: O000868 (Affine groups), M002839 (Affine group
multiplication), M002840 (Affine group inverse), and M002841 (Affine group conjugation).

The affine group `AGL_n` over a commutative ring `R` is the affine extension of `GL_n`, the
matrices `[[A, b], [0, 1]]` of degree `n + 1` with `A` invertible (the framework's
`(MatrixAlgGroup.generalLinear R n).affine`). A point is stored by its `n² + n` coordinates, the
entries of `A` in row-major order followed by those of `b`, the coordinates `affineCoords` of the
framework, in which the group law is `(A, b)(A', b') = (AA', Ab' + b)`. The rational maps are
written as a numerator divided by the common denominator `det A`. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial Matrix GroupTheory.Coordinates

universe u v

/-- The affine group `AGL_n` over a commutative ring `R`, whose points over a commutative
`R`-algebra `S` are the matrices `[[A, b], [0, 1]]` with `A` invertible over `S` and `b ∈ Sⁿ`. -/
noncomputable abbrev AffineGroups (n : ℕ) (R : Type u) [CommRing R] : MatrixAlgGroup.{u, v} R (n + 1) :=
  (MatrixAlgGroup.generalLinear.{u, v} R n).affine

/-- The linear part `A` of the affine coordinates selected by `label`, a matrix of variables. -/
noncomputable def LieGroups.affineLinear (R : Type*) [CommRing R] {n N : ℕ}
    (label : Fin (n * n + n) → Fin N) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin N) R) :=
  matrixVariables R (label ∘ Fin.castAdd n)

/-- The translation `b` of the affine coordinates selected by `label`, a vector of variables. -/
noncomputable def LieGroups.affineTranslation (R : Type*) [CommRing R] {n N : ℕ}
    (label : Fin (n * n + n) → Fin N) : Fin n → MvPolynomial (Fin N) R :=
  fun i => X (label (Fin.natAdd (n * n) i))

/-- The group law of `AGL_n`, `(A, b)(A', b') := (AA', Ab' + b)`, on the coordinates of the first
point followed by those of the second. -/
noncomputable def affineGroupMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n + n) → MvPolynomial (Fin ((n * n + n) + (n * n + n))) R :=
  let A := LieGroups.affineLinear R (Fin.castAdd (n * n + n))
  let b := LieGroups.affineTranslation R (Fin.castAdd (n * n + n))
  let A' := LieGroups.affineLinear R (Fin.natAdd (n * n + n))
  let b' := LieGroups.affineTranslation R (Fin.natAdd (n * n + n))
  Fin.append (vecOfMatrix (A * A')) (A *ᵥ b' + b)

/-- The numerator `(adj(A), -adj(A) b)` of the inverse `(A⁻¹, -A⁻¹ b)` of an affine transformation,
over the common denominator `det A`. -/
noncomputable def affineGroupInverse.numerator (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n + n) → MvPolynomial (Fin (n * n + n)) R :=
  let A := LieGroups.affineLinear R id
  let b := LieGroups.affineTranslation R id
  Fin.append (vecOfMatrix A.adjugate) (-(A.adjugate *ᵥ b))

/-- The inverse in `AGL_n` over a field `F`, `(A, b)⁻¹ := (A⁻¹, -A⁻¹ b)`, as rational functions with
denominator `det A`. -/
noncomputable def affineGroupInverse (n : ℕ) (F : Type*) [Field F] :
    Fin (n * n + n) → StraightLine.Division.RatFun (n * n + n) F :=
  fun i => algebraMap _ _ (affineGroupInverse.numerator n F i) /
    algebraMap _ _ (LieGroups.affineLinear F (n := n) id).det

/-- The numerator `(A A' adj(A), det(A)(Ab' + b) - A A' adj(A) b)` of the conjugate
`(AA'A⁻¹, Ab' + b - AA'A⁻¹ b)`, over the common denominator `det A`. -/
noncomputable def affineGroupConjugation.numerator (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n + n) → MvPolynomial (Fin ((n * n + n) + (n * n + n))) R :=
  let A := LieGroups.affineLinear R (Fin.castAdd (n * n + n))
  let b := LieGroups.affineTranslation R (Fin.castAdd (n * n + n))
  let A' := LieGroups.affineLinear R (Fin.natAdd (n * n + n))
  let b' := LieGroups.affineTranslation R (Fin.natAdd (n * n + n))
  let M := A * A' * A.adjugate
  Fin.append (vecOfMatrix M) (A.det • (A *ᵥ b' + b) - M *ᵥ b)

/-- Conjugation in `AGL_n` over a field `F`, `(A, b)(A', b')(A, b)⁻¹ := (AA'A⁻¹, Ab' + b - AA'A⁻¹ b)`,
as rational functions with denominator `det A`, on the coordinates of the conjugating point followed
by those of the conjugated point. -/
noncomputable def affineGroupConjugation (n : ℕ) (F : Type*) [Field F] :
    Fin (n * n + n) → StraightLine.Division.RatFun ((n * n + n) + (n * n + n)) F :=
  fun i => algebraMap _ _ (affineGroupConjugation.numerator n F i) /
    algebraMap _ _ (LieGroups.affineLinear F (n := n) (Fin.castAdd (n * n + n))).det

end Catalogue
