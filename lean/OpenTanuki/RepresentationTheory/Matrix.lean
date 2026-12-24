import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Representations in finite ordered bases as matrix-valued monoid homomorphisms.
Equivalences of representations give conjugacies of the corresponding matrices. -/

namespace OpenTanuki.RepresentationTheory

open scoped Matrix

/-- A representation in the standard column coordinates of the indicated dimension. -/
abbrev MatrixRep (R : Type*) (G : Type*) (d : ℕ) [CommSemiring R] [Monoid G] :=
  G →* Matrix (Fin d) (Fin d) R

namespace MatrixRep

variable {R G : Type*} [CommSemiring R] [Monoid G]
variable {d e : ℕ} {V W : Type*} [AddCommMonoid V] [AddCommMonoid W]
  [Module R V] [Module R W]

/-- A matrix representation acts on column vectors by matrix-vector multiplication. -/
noncomputable def toRepresentation (ρ : MatrixRep R G d) : Representation R G (Fin d → R) :=
  Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom.comp ρ

@[simp] theorem toRepresentation_apply (ρ : MatrixRep R G d) (g : G) (x : Fin d → R) :
    ρ.toRepresentation g x = ρ g *ᵥ x := rfl

/-- Take the matrices of the representation in a given basis. -/
noncomputable def ofRepresentation (b : Module.Basis (Fin d) R V) (ρ : Representation R G V) :
    MatrixRep R G d :=
  (LinearMap.toMatrixAlgEquiv b).toAlgHom.toMonoidHom.comp ρ

/-- A matrix column is the image of the corresponding basis vector. -/
theorem ofRepresentation_apply (b : Module.Basis (Fin d) R V) (ρ : Representation R G V)
    (g : G) (i j : Fin d) : ofRepresentation b ρ g i j = b.repr (ρ g (b j)) i :=
  LinearMap.toMatrixAlgEquiv_apply b (ρ g) i j

@[simp] theorem ofRepresentation_toRepresentation (ρ : MatrixRep R G d) :
    ofRepresentation (Pi.basisFun R (Fin d)) ρ.toRepresentation = ρ := by
  ext g : 1
  change LinearMap.toMatrix (Pi.basisFun R (Fin d)) (Pi.basisFun R (Fin d)) (Matrix.toLin' (ρ g)) = _
  rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

/-- The basis coordinates intertwine a representation with its matrix representation. -/
noncomputable def basisEquiv (b : Module.Basis (Fin d) R V) (ρ : Representation R G V) :
    ρ.Equiv (ofRepresentation b ρ).toRepresentation :=
  Representation.Equiv.mk b.equivFun fun g => LinearMap.ext fun x => by
    change b.equivFun (ρ g x) = (ofRepresentation b ρ).toRepresentation g (b.equivFun x)
    rw [toRepresentation_apply]
    exact (LinearMap.toMatrix_mulVec_repr b b (ρ g) x).symm

/-- In chosen bases an intertwining equivalence gives inverse matrices and conjugates
the representation matrices. -/
theorem ofRepresentation_conjugate (b : Module.Basis (Fin d) R V)
    (c : Module.Basis (Fin e) R W) {ρ : Representation R G V} {σ : Representation R G W}
    (φ : ρ.Equiv σ) (g : G) :
    let P := LinearMap.toMatrix b c φ.toLinearEquiv.toLinearMap
    let Q := LinearMap.toMatrix c b φ.toLinearEquiv.symm.toLinearMap
    P * Q = 1 ∧ Q * P = 1 ∧ ofRepresentation c σ g = P * ofRepresentation b ρ g * Q := by
  let P := LinearMap.toMatrix b c φ.toLinearEquiv.toLinearMap
  let Q := LinearMap.toMatrix c b φ.toLinearEquiv.symm.toLinearMap
  have hPQ : P * Q = 1 := by
    dsimp only [P, Q]
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id c]
    exact congrArg (LinearMap.toMatrix c c) (LinearMap.ext φ.toLinearEquiv.apply_symm_apply)
  have hQP : Q * P = 1 := by
    dsimp only [P, Q]
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b]
    exact congrArg (LinearMap.toMatrix b b) (LinearMap.ext φ.toLinearEquiv.symm_apply_apply)
  have he : P * ofRepresentation b ρ g = ofRepresentation c σ g * P := by
    change P * LinearMap.toMatrix b b (ρ g) = LinearMap.toMatrix c c (σ g) * P
    dsimp only [P]
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    exact congrArg (LinearMap.toMatrix b c) (φ.isIntertwining' g)
  refine ⟨hPQ, hQP, ?_⟩
  change ofRepresentation c σ g = P * ofRepresentation b ρ g * Q
  rw [he, Matrix.mul_assoc, hPQ, Matrix.mul_one]

end MatrixRep

end OpenTanuki.RepresentationTheory
