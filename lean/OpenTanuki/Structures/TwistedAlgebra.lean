import Catalogue.Basic
import OpenTanuki.Structures.MagmaAlgebra
import OpenTanuki.Standard.CayleyDickson
import OpenTanuki.Standard.Convolution

/-! The structure tensor of a magma with a scalar twist on each product. Its coordinate algebra
uses the existing structure-constant construction and includes twisted group and Cayley-Dickson
multiplication. -/

namespace OpenTanuki.Structures

open Catalogue

variable (R : Type*) [CommRing R] {M : Type*} [Mul M] {n : ℕ}

/-- The tensor of the product `e_x e_y = σ(x, y) e_(xy)` in the chosen enumeration. -/
def twistTensor (e : M ≃ Fin n) (σ : M → M → R) : Tensor n n n R :=
  fun i j k =>
    if e (e.symm i * e.symm j) = k then σ (e.symm i) (e.symm j) else 0

/-- The structure-constant algebra of a magma with a scalar twist. -/
abbrev TwistedMagmaAlgebra (M : Type*) [Mul M] (e : M ≃ Fin n) (σ : M → M → R) :=
  StructAlg R (twistTensor R e σ)

/-- In the standard basis the product has a single possibly nonzero coefficient. -/
theorem twistedMagmaAlgebra_basis_mul_apply (e : M ≃ Fin n) (σ : M → M → R) (i j k : Fin n) :
    (StructAlg.basis i * StructAlg.basis j : TwistedMagmaAlgebra R M e σ) k =
    if e (e.symm i * e.symm j) = k then σ (e.symm i) (e.symm j) else 0 :=
  StructAlg.basis_mul_basis_apply i j k

/-- The twist in a multiplication basis is the library's twisted group tensor. -/
theorem twistTensor_eq_twistedGroup [DecidableEq M] (e : M ≃ Fin n) (σ : M → M → R) :
    twistTensor R e σ = Tensor.twistedGroup e σ := by
  funext i j k
  have h : e (e.symm i * e.symm j) = k ↔ e.symm i * e.symm j = e.symm k := by
    rw [← e.apply_eq_iff_eq, e.apply_symm_apply]
  simp only [twistTensor, Tensor.twistedGroup, h]

/-- A trivial twist gives the ordinary operation tensor. -/
theorem twistTensor_one (e : M ≃ Fin n) : twistTensor R e (fun _ _ => 1) = tableTensor R e := rfl

/-- The operation tensor is the library's group-algebra tensor in the same enumeration. -/
theorem tableTensor_eq_groupAlgebra [DecidableEq M] (e : M ≃ Fin n) :
    tableTensor R e = Tensor.groupAlgebra e :=
  (twistTensor_eq_twistedGroup R e (fun _ _ => 1))

/-- A magma labeled by XOR, twisted by the Cayley-Dickson sign, gives its multiplication tensor. -/
theorem twistTensor_eq_cayleyDickson (d : ℕ) (e : M ≃ Fin (2 ^ d))
    (h : ∀ x y : M, (e (x * y)).val = (e x).val ^^^ (e y).val) :
    twistTensor R e (fun x y => (cdSign d (e x).val (e y).val : R)) =
      Tensor.cayleyDickson R d := by
  funext i j k
  have he : e (e.symm i * e.symm j) = k ↔ i.val ^^^ j.val = k.val := by
    rw [← Fin.val_inj, h, e.apply_symm_apply, e.apply_symm_apply]
  simp only [twistTensor, Tensor.cayleyDickson, he, e.apply_symm_apply]

end OpenTanuki.Structures
