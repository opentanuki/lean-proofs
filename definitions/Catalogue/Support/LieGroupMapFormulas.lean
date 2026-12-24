import Catalogue.AffineGroups
import Catalogue.SpecialEuclideanGroups
import Catalogue.RigidMotionGroup
import Catalogue.SimilarityGroups
import Catalogue.HeisenbergGroups
import OpenTanuki.GroupTheory.Coordinates.Heisenberg

/-! The explicit coordinate formulas of the maps of the affine, Euclidean, similarity, and
Heisenberg groups (records M002839-M002848 and M002856-M002859) are the framework's coordinate
polynomials and rational functions, so that the framework's evaluation theorems
(`eval_aglMulPoly`, `eval_seInvPoly`, `eval_seConjPoly`, `aglInvRat_spec`, `aglConjRat_spec`,
`eval_heisenbergMulPoly`, `eval_heisenbergInvPoly`, `eval_heisenbergConjPoly`) apply to them. -/

namespace Catalogue.LieGroupMapFormulas

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial Matrix GroupTheory.Coordinates

/-- The group law `(A, b)(A', b') = (AA', Ab' + b)` of the affine group `AGL_n` (M002839) is the
framework's composition polynomial `aglMulPoly`. -/
theorem affineGroupMultiplication_eq (n : ℕ) (R : Type*) [CommRing R] :
    affineGroupMultiplication n R = aglMulPoly n R := rfl

/-- The group law of the special Euclidean group `SE(n)` (M002842) is the framework's composition
polynomial `aglMulPoly`. -/
theorem specialEuclideanGroupMultiplication_eq (n : ℕ) (R : Type*) [CommRing R] :
    specialEuclideanGroupMultiplication n R = aglMulPoly n R := rfl

/-- The composition of rigid motions of `SE(3)` (M002845) is the framework's composition
polynomial `aglMulPoly 3`. -/
theorem rigidMotionComposition_eq (R : Type*) [CommRing R] :
    rigidMotionComposition R = aglMulPoly 3 R := rfl

/-- The group law of the similarity group `Sim(n)` (M002847) is the framework's composition
polynomial `aglMulPoly`. -/
theorem similarityGroupMultiplication_eq (n : ℕ) (R : Type*) [CommRing R] :
    similarityGroupMultiplication n R = aglMulPoly n R := rfl

/-- The inverse `(A, b)⁻¹ = (Aᵀ, -Aᵀ b)` of `SE(n)` (M002843) is the framework's inverse
polynomial `seInvPoly`. -/
theorem specialEuclideanGroupInverse_eq (n : ℕ) (R : Type*) [CommRing R] :
    specialEuclideanGroupInverse n R = seInvPoly n R := rfl

/-- The numerator `(Aᵀ, -Aᵀ b)` of the inverse of `Sim(n)` (M002848) is the framework's inverse
polynomial `seInvPoly`. -/
theorem similarityGroupInverse_numerator_eq (n : ℕ) (R : Type*) [CommRing R] :
    similarityGroupInverse.numerator n R = seInvPoly n R := rfl

/-- The inverse of `AGL_n` over a field (M002840), `(A, b)⁻¹ = (A⁻¹, -A⁻¹ b)` with denominator
`det A`, is the framework's rational inverse `aglInvRat`. -/
theorem affineGroupInverse_eq (n : ℕ) (F : Type*) [Field F] :
    affineGroupInverse n F = aglInvRat n F := rfl

/-- Conjugation in `SE(n)` (M002844), `(A, b)(A', b')(A, b)⁻¹ = (AA'Aᵀ, Ab' + b - AA'Aᵀ b)`, is the
framework's conjugation polynomial `seConjPoly`. -/
theorem specialEuclideanGroupConjugation_eq (n : ℕ) (R : Type*) [CommRing R] :
    specialEuclideanGroupConjugation n R = seConjPoly n R := by
  let A := LieGroups.affineLinear R (n := n) (Fin.castAdd (n * n + n))
  let b := LieGroups.affineTranslation R (n := n) (Fin.castAdd (n * n + n))
  let A' := LieGroups.affineLinear R (n := n) (Fin.natAdd (n * n + n))
  let b' := LieGroups.affineTranslation R (n := n) (Fin.natAdd (n * n + n))
  change Fin.append (vecOfMatrix (A * A' * Aᵀ)) (A *ᵥ b' + b - (A * A' * Aᵀ) *ᵥ b) =
    Fin.append (vecOfMatrix (A * A' * Aᵀ)) ((A * A') *ᵥ (-(Aᵀ *ᵥ b)) + (A *ᵥ b' + b))
  congr 1
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, sub_eq_add_neg]
  exact add_comm _ _

/-- Conjugation in `AGL_n` over a field (M002841), with numerator
`(AA' adj(A), det(A)(Ab' + b) - AA' adj(A) b)` over `det A`, is the framework's rational
conjugation map `aglConjRat`. -/
theorem affineGroupConjugation_eq (n : ℕ) (F : Type*) [Field F] :
    affineGroupConjugation n F = aglConjRat n F := by
  let A := LieGroups.affineLinear F (n := n) (Fin.castAdd (n * n + n))
  let b := LieGroups.affineTranslation F (n := n) (Fin.castAdd (n * n + n))
  let A' := LieGroups.affineLinear F (n := n) (Fin.natAdd (n * n + n))
  let b' := LieGroups.affineTranslation F (n := n) (Fin.natAdd (n * n + n))
  have hnum : affineGroupConjugation.numerator n F =
      Fin.append (vecOfMatrix (A * A' * A.adjugate))
        ((A * A') *ᵥ (-(A.adjugate *ᵥ b)) + A.det • (A *ᵥ b' + b)) := by
    change Fin.append (vecOfMatrix (A * A' * A.adjugate))
        (A.det • (A *ᵥ b' + b) - (A * A' * A.adjugate) *ᵥ b) = _
    congr 1
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, sub_eq_add_neg]
    exact add_comm _ _
  funext i
  change algebraMap _ _ (affineGroupConjugation.numerator n F i) / algebraMap _ _ A.det =
    algebraMap _ _ (Fin.append (vecOfMatrix (A * A' * A.adjugate))
      ((A * A') *ᵥ (-(A.adjugate *ᵥ b)) + A.det • (A *ᵥ b' + b)) i) / algebraMap _ _ A.det
  rw [hnum]

/-- The group law `(x, y, z)(x', y', z') = (x + x', y + y', z + z' + x ⬝ y')` of the Heisenberg
group `H_{2m+1}` (M002856) is the framework's product polynomial `heisenbergMulPoly`. -/
theorem heisenbergGroupMultiplication_eq (m : ℕ) (R : Type*) [CommRing R] :
    heisenbergGroupMultiplication m R = heisenbergMulPoly m R := by
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.addCases (fun k => ?_) (fun k => ?_) j) i
  · rw [heisenbergMulPoly, heisenbergCoords, Fin.snoc_last, heisenbergGroup_mul_central]
    simp only [heisenbergGroupMultiplication, LieGroups.heisenbergVector, Fin.lastCases_last]
    rfl
  · rw [heisenbergMulPoly, heisenbergCoords, Fin.snoc_castSucc, Fin.append_left]
    simp only [heisenbergGroupMultiplication, LieGroups.heisenbergVector, Fin.lastCases_castSucc,
      Fin.append_left]
    rfl
  · rw [heisenbergMulPoly, heisenbergCoords, Fin.snoc_castSucc, Fin.append_right]
    simp only [heisenbergGroupMultiplication, LieGroups.heisenbergVector, Fin.lastCases_castSucc,
      Fin.append_right]
    rfl

/-- The inverse `(x, y, z)⁻¹ = (-x, -y, -z + x ⬝ y)` of the Heisenberg group `H_{2m+1}` (M002857)
is the framework's inverse polynomial `heisenbergInvPoly`. -/
theorem heisenbergGroupInverse_eq (m : ℕ) (R : Type*) [CommRing R] :
    heisenbergGroupInverse m R = heisenbergInvPoly m R := by
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.addCases (fun k => ?_) (fun k => ?_) j) i
  · rw [heisenbergInvPoly, heisenbergCoords, Fin.snoc_last]
    simp only [heisenbergGroupInverse, LieGroups.heisenbergVector, Fin.lastCases_last]
    change _ = -X (Fin.last (m + m)) +
      (-(fun k => X (Fin.castSucc (Fin.castAdd m k)))) ⬝ᵥ (-(fun k => X (Fin.castSucc (Fin.natAdd m k))))
    rw [neg_dotProduct, dotProduct_neg, neg_neg]
    rfl
  · rw [heisenbergInvPoly, heisenbergCoords, Fin.snoc_castSucc, Fin.append_left]
    simp only [heisenbergGroupInverse, LieGroups.heisenbergVector, Fin.lastCases_castSucc,
      Fin.append_left]
    rfl
  · rw [heisenbergInvPoly, heisenbergCoords, Fin.snoc_castSucc, Fin.append_right]
    simp only [heisenbergGroupInverse, LieGroups.heisenbergVector, Fin.lastCases_castSucc,
      Fin.append_right]
    rfl

/-- Conjugation `(x, y, z)(x', y', z')(x, y, z)⁻¹ = (x', y', z' + x ⬝ y' - x' ⬝ y)` in the Heisenberg
group `H_{2m+1}` (M002858) is the framework's conjugation polynomial `heisenbergConjPoly`. -/
theorem heisenbergGroupConjugation_eq (m : ℕ) (R : Type*) [CommRing R] :
    heisenbergGroupConjugation m R = heisenbergConjPoly m R := by
  let N := m + m + 1
  let x : Fin m → MvPolynomial (Fin (N + N)) R := fun k => X (Fin.castAdd N (Fin.castSucc (Fin.castAdd m k)))
  let y : Fin m → MvPolynomial (Fin (N + N)) R := fun k => X (Fin.castAdd N (Fin.castSucc (Fin.natAdd m k)))
  let z : MvPolynomial (Fin (N + N)) R := X (Fin.castAdd N (Fin.last (m + m)))
  let x' : Fin m → MvPolynomial (Fin (N + N)) R := fun k => X (Fin.natAdd N (Fin.castSucc (Fin.castAdd m k)))
  let y' : Fin m → MvPolynomial (Fin (N + N)) R := fun k => X (Fin.natAdd N (Fin.castSucc (Fin.natAdd m k)))
  let z' : MvPolynomial (Fin (N + N)) R := X (Fin.natAdd N (Fin.last (m + m)))
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.addCases (fun k => ?_) (fun k => ?_) j) i
  · rw [heisenbergConjPoly, heisenbergCoords, Fin.snoc_last]
    simp only [heisenbergGroupConjugation, LieGroups.heisenbergVector, Fin.lastCases_last]
    change z' + x ⬝ᵥ y' - x' ⬝ᵥ y =
      (z + (z' + x ⬝ᵥ y')) + ((-z + (-x) ⬝ᵥ (-y)) + (x + x') ⬝ᵥ (-y))
    rw [neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_neg, add_dotProduct]
    ring
  · rw [heisenbergConjPoly, heisenbergCoords, Fin.snoc_castSucc, Fin.append_left]
    simp only [heisenbergGroupConjugation, LieGroups.heisenbergVector, Fin.lastCases_castSucc,
      Fin.append_left]
    change x' k = x k + x' k + -x k
    ring
  · rw [heisenbergConjPoly, heisenbergCoords, Fin.snoc_castSucc, Fin.append_right]
    simp only [heisenbergGroupConjugation, LieGroups.heisenbergVector, Fin.lastCases_castSucc,
      Fin.append_right]
    change y' k = y k + y' k + -y k
    ring

/-- The adjoint action of the Heisenberg group `H_{2m+1}` on `𝔥_{2m+1}` (M002859), which in the
basis `x_1, …, x_m, y_1, …, y_m, z` has the formula of conjugation, is the framework's
conjugation polynomial `heisenbergConjPoly`. -/
theorem heisenbergGroupAdjointAction_eq (m : ℕ) (R : Type*) [CommRing R] :
    heisenbergGroupAdjointAction m R = heisenbergConjPoly m R :=
  heisenbergGroupConjugation_eq m R

end Catalogue.LieGroupMapFormulas
