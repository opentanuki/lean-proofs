import Mathlib.Algebra.Lie.Matrix
import Mathlib.LinearAlgebra.BilinearMap

/-! Matrix coordinates for Lie modules. -/

namespace OpenTanuki.RepresentationTheory

open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section BasisChecks

variable {R L L' M N ι κ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L'] [AddCommGroup M] [Module R M] [LieRingModule L M]
  [LieModule R L M] [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- A linear map preserves Lie brackets if it preserves brackets of basis vectors. -/
theorem map_lie_of_basis (b : Module.Basis ι R L) (φ : L →ₗ[R] L')
    (h : ∀ i j, φ ⁅b i, b j⁆ = ⁅φ (b i), φ (b j)⁆) (x y : L) :
    φ ⁅x, y⁆ = ⁅φ x, φ y⁆ := by
  let lhs := (LieAlgebra.ad R L).toLinearMap.compr₂ₛₗ φ
  let rhs := ((LieAlgebra.ad R L').toLinearMap.compl₂ φ).comp φ
  have e : lhs = rhs := b.ext fun i => b.ext fun j => h i j
  exact DFunLike.congr_fun (DFunLike.congr_fun e x) y

/-- A linear map intertwines two Lie actions if it intertwines them on pairs of basis vectors. -/
theorem map_lie_of_bases (b : Module.Basis ι R L) (c : Module.Basis κ R M) (φ : M →ₗ[R] N)
    (h : ∀ i j, φ ⁅b i, c j⁆ = ⁅b i, φ (c j)⁆) (x : L) (v : M) :
    φ ⁅x, v⁆ = ⁅x, φ v⁆ := by
  let lhs := (LieModule.toEnd R L M).toLinearMap.compr₂ₛₗ φ
  let rhs := (LieModule.toEnd R L N).toLinearMap.compl₂ φ
  have e : lhs = rhs := b.ext fun i => c.ext fun j => h i j
  exact DFunLike.congr_fun (DFunLike.congr_fun e x) v

end BasisChecks

/-- A Lie algebra homomorphism into square matrices with the commutator bracket. -/
abbrev LieMatrixRep (R L : Type*) (d : ℕ) [CommRing R] [LieRing L] [LieAlgebra R L] :=
  L →ₗ⁅R⁆ Matrix (Fin d) (Fin d) R

namespace LieMatrixRep

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {d : ℕ}
  [AddCommGroup M] [Module R M]

/-- The action on column vectors by matrix-vector multiplication. -/
@[instance_reducible]
def toLieRingModule (ρ : LieMatrixRep R L d) : LieRingModule L (Fin d → R) :=
  LieRingModule.compLieHom (Fin d → R) ρ

/-- The matrix action on column vectors is a Lie module over the coefficient ring. -/
theorem toLieModule (ρ : LieMatrixRep R L d) :
    let _ := ρ.toLieRingModule
    LieModule R L (Fin d → R) :=
  LieModule.compLieHom (Fin d → R) ρ

theorem lie_apply (ρ : LieMatrixRep R L d) (x : L) (v : Fin d → R) :
    let _ := ρ.toLieRingModule
    ⁅x, v⁆ = ρ x *ᵥ v := rfl

/-- Take the matrices of the action in the specified basis. -/
noncomputable def ofLieModule [LieRingModule L M] [LieModule R L M]
    (b : Module.Basis (Fin d) R M) : LieMatrixRep R L d :=
  (LinearMap.toMatrixAlgEquiv b).toLieEquiv.toLieHom.comp (LieModule.toEnd R L M)

/-- A matrix column consists of the coordinates of the action on that basis vector. -/
theorem ofLieModule_apply [LieRingModule L M] [LieModule R L M]
    (b : Module.Basis (Fin d) R M) (x : L) (i j : Fin d) :
    ofLieModule (L := L) b x i j = b.repr ⁅x, b j⁆ i :=
  LinearMap.toMatrixAlgEquiv_apply b (LieModule.toEnd R L M x) i j

/-- Basis coordinates are an equivalence of Lie modules with the matrix action. -/
noncomputable def basisEquiv [LieRingModule L M] [LieModule R L M]
    (b : Module.Basis (Fin d) R M) :
    let _ := (ofLieModule (L := L) b).toLieRingModule
    let _ := (ofLieModule (L := L) b).toLieModule
    M ≃ₗ⁅R,L⁆ (Fin d → R) := by
  let _ := (ofLieModule (L := L) b).toLieRingModule
  let _ := (ofLieModule (L := L) b).toLieModule
  exact { b.equivFun with
    map_lie' := fun {x v} => (LinearMap.toMatrix_mulVec_repr b b (LieModule.toEnd R L M x) v).symm }

@[simp] theorem ofLieModule_toLieModule (ρ : LieMatrixRep R L d) :
    let _ := ρ.toLieRingModule
    let _ := ρ.toLieModule
    ofLieModule (L := L) (Pi.basisFun R (Fin d)) = ρ := by
  let _ := ρ.toLieRingModule
  let _ := ρ.toLieModule
  ext x : 1
  change LinearMap.toMatrix (Pi.basisFun R _) (Pi.basisFun R _) (Matrix.toLin' (ρ x)) = ρ x
  rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

end LieMatrixRep

end OpenTanuki.RepresentationTheory
