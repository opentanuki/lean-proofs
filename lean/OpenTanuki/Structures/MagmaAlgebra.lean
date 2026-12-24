import Catalogue.Properties.Lemmas
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.RingTheory.Finiteness.Finsupp

/-! The algebra of a magma is the monoid algebra on its multiplication. Its multiplication
tensor records the magma operation in the chosen enumeration. -/

namespace OpenTanuki.Structures

open Catalogue Module

/-- The free `R`-module on a magma, with its product extended bilinearly. -/
abbrev MagmaAlgebra (R M : Type*) [CommRing R] [Mul M] := MonoidAlgebra R M

variable (R : Type*) [CommRing R] {M P : Type*} [Mul M] [Mul P] {n : ℕ}

/-- The magma basis, ordered by an enumeration of its elements. -/
noncomputable def MagmaAlgebra.basis (M : Type*) [Mul M] (e : M ≃ Fin n) :
    Basis (Fin n) R (MagmaAlgebra R M) :=
  (MonoidAlgebra.basis M R).reindex e

/-- The basis element at an index is the singleton supported at the corresponding element. -/
theorem MagmaAlgebra.basis_apply (e : M ≃ Fin n) (i : Fin n) :
    basis R M e i = MonoidAlgebra.single (e.symm i) 1 := by
  simp only [basis, Basis.reindex_apply, MonoidAlgebra.basis_apply]

/-- The product of two basis elements is the basis element indexed by their product. -/
theorem MagmaAlgebra.basis_mul_basis (e : M ≃ Fin n) (i j : Fin n) :
    basis R M e i * basis R M e j = basis R M e (e (e.symm i * e.symm j)) := by
  simp only [basis_apply, MonoidAlgebra.single_mul_single, one_mul, Equiv.symm_apply_apply]

/-- The `0/1` tensor of a magma operation in its chosen enumeration. -/
def tableTensor (e : M ≃ Fin n) : Tensor n n n R :=
  fun i j k => if e (e.symm i * e.symm j) = k then 1 else 0

/-- The structure tensor in the enumerated magma basis is its `0/1` operation tensor. -/
theorem structureTensor_magmaAlgebra_basis (e : M ≃ Fin n) :
    structureTensor (MagmaAlgebra.basis R M e) = tableTensor R e := by
  funext i j k
  rw [structureTensor_apply, MagmaAlgebra.basis_mul_basis, Basis.repr_self]
  classical
  simp [tableTensor, Finsupp.single_apply]

/-- A magma isomorphism induces a linear equivalence of the magma algebras. -/
noncomputable def MagmaAlgebra.equiv (e : M ≃* P) : MagmaAlgebra R M ≃ₗ[R] MagmaAlgebra R P :=
  MonoidAlgebra.mapDomainLinearEquiv R R e.toEquiv

/-- Relabeling the basis along a magma isomorphism preserves products. -/
theorem MagmaAlgebra.equiv_mul (e : M ≃* P) (x y : MagmaAlgebra R M) :
    equiv R e (x * y) = equiv R e x * equiv R e y := by
  have h (z : MagmaAlgebra R M) : equiv R e z = MonoidAlgebra.mapDomain e z := by
    ext a
    simp only [equiv, MonoidAlgebra.coeff_mapDomainLinearEquiv, MonoidAlgebra.coeff_mapDomain]
    exact DFunLike.congr_fun (Finsupp.equivMapDomain_eq_mapDomain e.toEquiv z.coeff) a
  simpa only [h] using MonoidAlgebra.mapDomain_mul e x y

/-- The polynomial coordinates of squaring in the enumerated magma basis. -/
noncomputable def MagmaAlgebra.squaring (e : M ≃ Fin n) : Fin n → MvPolynomial (Fin n) R :=
  diagonalPolynomial (basis R M e) (basis R M e) (LinearMap.mul R (MagmaAlgebra R M))

/-- The bilinear commutator of a magma algebra. -/
noncomputable def MagmaAlgebra.commutatorMap :
    MagmaAlgebra R M →ₗ[R] MagmaAlgebra R M →ₗ[R] MagmaAlgebra R M :=
  LinearMap.mul R (MagmaAlgebra R M) - (LinearMap.mul R (MagmaAlgebra R M)).flip

/-- The commutator is the difference of the two ordered products. -/
theorem MagmaAlgebra.commutatorMap_apply (x y : MagmaAlgebra R M) :
    commutatorMap R x y = x * y - y * x := rfl

/-- The trilinear associator is the difference between the two bracketings of the product. -/
noncomputable def MagmaAlgebra.associatorMap :
    MagmaAlgebra R M →ₗ[R] MagmaAlgebra R M →ₗ[R] MagmaAlgebra R M →ₗ[R] MagmaAlgebra R M :=
  Hypercomplex.associatorMap R (MagmaAlgebra R M)

/-- A magma identity gives the singleton basis vector that is the algebra identity. -/
theorem MagmaAlgebra.isUnital (h : Properties.IsUnital M) : Properties.IsUnital (MagmaAlgebra R M) := by
  obtain ⟨e, he⟩ := h.isUnital
  let _ : MulOneClass M := { ‹Mul M› with
    one := e
    one_mul a := (he a).1
    mul_one a := (he a).2 }
  exact ⟨⟨1, fun a => ⟨one_mul a, mul_one a⟩⟩⟩

/-- Associativity of a magma extends to its magma algebra. -/
theorem MagmaAlgebra.isAssociative (h : Properties.IsAssociative M) :
    Properties.IsAssociative (MagmaAlgebra R M) := by
  apply Properties.isAssociative_of_basis (MonoidAlgebra.basis M R)
  intro i j k
  simp only [MonoidAlgebra.basis_apply, MonoidAlgebra.single_mul_single, one_mul, h.assoc]

/-- Over a nontrivial coefficient ring, the magma algebra is associative exactly when the
magma is associative. -/
theorem MagmaAlgebra.isAssociative_iff [Nontrivial R] :
    Properties.IsAssociative (MagmaAlgebra R M) ↔ Properties.IsAssociative M := by
  refine ⟨fun h => ⟨fun a b c => ?_⟩, isAssociative R⟩
  apply MonoidAlgebra.single_left_injective (one_ne_zero (α := R))
  simpa only [MonoidAlgebra.single_mul_single, one_mul] using
    h.assoc (MonoidAlgebra.single a 1) (MonoidAlgebra.single b 1) (MonoidAlgebra.single c 1)

/-- Commutativity of a magma extends to its magma algebra. -/
theorem MagmaAlgebra.isCommutative (h : Properties.IsCommutative M) :
    Properties.IsCommutative (MagmaAlgebra R M) := by
  apply Properties.isCommutative_of_basis (MonoidAlgebra.basis M R)
  intro i j
  simp only [MonoidAlgebra.basis_apply, MonoidAlgebra.single_mul_single, one_mul, h.is_comm.comm]

/-- Over a nontrivial coefficient ring, the magma algebra is commutative exactly when the
magma is commutative. -/
theorem MagmaAlgebra.isCommutative_iff [Nontrivial R] :
    Properties.IsCommutative (MagmaAlgebra R M) ↔ Properties.IsCommutative M := by
  refine ⟨fun h => IsMulCommutative.of_comm fun a b => ?_, isCommutative R⟩
  apply MonoidAlgebra.single_left_injective (one_ne_zero (α := R))
  simpa only [MonoidAlgebra.single_mul_single, one_mul] using
    h.is_comm.comm (MonoidAlgebra.single a 1) (MonoidAlgebra.single b 1)

end OpenTanuki.Structures
