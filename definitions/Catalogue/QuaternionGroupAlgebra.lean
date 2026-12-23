import Catalogue.Support.GroupsTransforms
import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-! The group algebra of the quaternion group and its maps: O000359 (Group algebra of the
quaternion group), M001281 (Quaternion group algebra multiplication), and M001282 (Quaternion
group Fourier transform).

The quaternion group `Q_8` is Mathlib's `QuaternionGroup 2`, whose elements `a i` and `xa i` for
`i ∈ ZMod 4` are identified with the quaternions by `a 1 = i`, `xa 0 = j`, and `a 2 = -1`, so
that `1, i, j, k, -1, -i, -j, -k` are `a 0, a 1, xa 0, xa 3, a 2, a 3, xa 2, xa 1`, and `R[Q_8]` is
Mathlib's `MonoidAlgebra` with the basis in the record's order. The element of index `t` is
`±i^α j^β` with the sign `+` for `t < 4`, `α := (t mod 4) mod 2`, and `β := (t mod 4) div 2`. The
Fourier transform takes values in `R^4 × M_2(R)`, written as the family of matrices
`(l : Fin 5) → M_{n_l}(R)` with the sizes `(1, 1, 1, 1, 2)`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[Q_8]` of the quaternion group over a commutative ring `R`: the free
`R`-module with basis `e_g` for `g ∈ Q_8` and product `e_g e_h := e_{gh}`. -/
abbrev QuaternionGroupAlgebra (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (QuaternionGroup 2)

/-- The elements `1, i, j, k, -1, -i, -j, -k` of `Q_8` in the record's order. -/
def QuaternionGroupAlgebra.element : Fin 8 → QuaternionGroup 2 :=
  ![QuaternionGroup.a 0, QuaternionGroup.a 1, QuaternionGroup.xa 0, QuaternionGroup.xa 3,
    QuaternionGroup.a 2, QuaternionGroup.a 3, QuaternionGroup.xa 2, QuaternionGroup.xa 1]

/-- The list `1, i, j, k, -1, -i, -j, -k` contains every element of `Q_8` once. -/
theorem QuaternionGroupAlgebra.element_bijective :
    Function.Bijective QuaternionGroupAlgebra.element := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by decide, by simp [QuaternionGroup.card]⟩

/-- The numbering of the elements of `Q_8` in the order `1, i, j, k, -1, -i, -j, -k`. -/
noncomputable def QuaternionGroupAlgebra.order : QuaternionGroup 2 ≃ Fin 8 :=
  (Equiv.ofBijective _ QuaternionGroupAlgebra.element_bijective).symm

/-- The element of index `t` is the `t`-th element of the list. -/
theorem QuaternionGroupAlgebra.order_symm_apply (t : Fin 8) :
    QuaternionGroupAlgebra.order.symm t = QuaternionGroupAlgebra.element t := rfl

/-- The basis `e_1, e_i, e_j, e_k, e_{-1}, e_{-i}, e_{-j}, e_{-k}` of `R[Q_8]`. -/
noncomputable def QuaternionGroupAlgebra.basis (R : Type*) [CommRing R] :
    Basis (Fin 8) R (QuaternionGroupAlgebra R) :=
  (MonoidAlgebra.basis _ R).reindex QuaternionGroupAlgebra.order

/-- The basis element of index `t` is `e_g` for the `t`-th element `g` of the list. -/
theorem QuaternionGroupAlgebra.basis_apply (R : Type*) [CommRing R] (t : Fin 8) :
    QuaternionGroupAlgebra.basis R t = MonoidAlgebra.single (QuaternionGroupAlgebra.element t) 1 :=
  reindexBasis_apply _ t

/-- Quaternion group algebra multiplication `(x, y) ↦ xy`, whose coordinates are
`z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def quaternionGroupAlgebraMultiplication (R : Type*) [CommRing R] :
    QuaternionGroupAlgebra R →ₗ[R] QuaternionGroupAlgebra R →ₗ[R] QuaternionGroupAlgebra R :=
  LinearMap.mul R (QuaternionGroupAlgebra R)

/-! ### The Fourier transform -/

/-- The degrees `(1, 1, 1, 1, 2)` of the four characters and the two-dimensional representation. -/
def QuaternionGroupAlgebra.factorSize : Fin 5 → ℕ := ![1, 1, 1, 1, 2]

/-- The factor `l = 4` has size `2`. -/
theorem QuaternionGroupAlgebra.factorSize_of_not_lt :
    ∀ l : Fin 5, ¬ (l : ℕ) < 4 → QuaternionGroupAlgebra.factorSize l = 2 := by
  decide

/-- The matrix `I := (a b; b -a)`. -/
def QuaternionGroupAlgebra.matrixI {R : Type*} [CommRing R] (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  !![a, b; b, -a]

/-- The matrix `J := (0 1; -1 0)`. -/
def QuaternionGroupAlgebra.matrixJ (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; -1, 0]

/-- The value at the element `±i^α j^β` of index `t` of the factor `l`: for `l < 4` the character
`χ_{s,t'}(±i^α j^β) := s^α t'^β` with `(s, t')` equal to `(1, 1), (1, -1), (-1, 1), (-1, -1)` for
`l = 0, 1, 2, 3`, as a `1 × 1` matrix, and for `l = 4` the representation
`ρ(±i^α j^β) := ±I^α J^β`. -/
def QuaternionGroupAlgebra.factorValue {R : Type*} [CommRing R] (a b : R) (l : Fin 5) (t : Fin 8) :
    Matrix (Fin (QuaternionGroupAlgebra.factorSize l)) (Fin (QuaternionGroupAlgebra.factorSize l)) R :=
  if hl : (l : ℕ) < 4 then
    Matrix.of fun _ _ => (if (l : ℕ) < 2 then 1 else -1) ^ ((t : ℕ) % 4 % 2) *
      (if (l : ℕ) % 2 = 0 then 1 else -1) ^ ((t : ℕ) % 4 / 2)
  else
    ((if (t : ℕ) < 4 then (1 : R) else -1) •
      (QuaternionGroupAlgebra.matrixI a b ^ ((t : ℕ) % 4 % 2) *
        QuaternionGroupAlgebra.matrixJ R ^ ((t : ℕ) % 4 / 2))).submatrix
      (Fin.cast (QuaternionGroupAlgebra.factorSize_of_not_lt l hl))
      (Fin.cast (QuaternionGroupAlgebra.factorSize_of_not_lt l hl))

/-- The factor `l = 4` is the representation `ρ(±i^α j^β) = ±I^α J^β`. -/
theorem QuaternionGroupAlgebra.factorValue_four {R : Type*} [CommRing R] (a b : R) (t : Fin 8) :
    @Eq (Matrix (Fin 2) (Fin 2) R) (QuaternionGroupAlgebra.factorValue a b 4 t)
      ((if (t : ℕ) < 4 then (1 : R) else -1) •
        (QuaternionGroupAlgebra.matrixI a b ^ ((t : ℕ) % 4 % 2) *
          QuaternionGroupAlgebra.matrixJ R ^ ((t : ℕ) % 4 / 2))) := rfl

/-- The Fourier transform of `R[Q_8]` over a field `R` of characteristic other than `2`, for
`a, b ∈ R` with `a^2 + b^2 = -1`: `x ↦ (χ_{1,1}(x), χ_{1,-1}(x), χ_{-1,1}(x), χ_{-1,-1}(x), ρ(x))`,
the four characters and the representation `ρ` extended linearly to `x = ∑ g, x_g e_g`. -/
noncomputable def quaternionGroupFourierTransform (R : Type*) [Field R] (a b : R)
    (_hab : a ^ 2 + b ^ 2 = -1) (_h2 : (2 : R) ≠ 0) :
    QuaternionGroupAlgebra R →ₗ[R] ((l : Fin 5) →
      Matrix (Fin (QuaternionGroupAlgebra.factorSize l)) (Fin (QuaternionGroupAlgebra.factorSize l)) R) :=
  matrixValuesExtension QuaternionGroupAlgebra.factorSize fun l g =>
    QuaternionGroupAlgebra.factorValue a b l (QuaternionGroupAlgebra.order g)

/-- The transform of the basis element of index `t` has the factors `factorValue a b l t`. -/
theorem quaternionGroupFourierTransform_basis (R : Type*) [Field R] (a b : R)
    (hab : a ^ 2 + b ^ 2 = -1) (h2 : (2 : R) ≠ 0) (t : Fin 8) (l : Fin 5) :
    quaternionGroupFourierTransform R a b hab h2 (QuaternionGroupAlgebra.basis R t) l =
      QuaternionGroupAlgebra.factorValue a b l t := by
  rw [QuaternionGroupAlgebra.basis_apply, quaternionGroupFourierTransform,
    matrixValuesExtension_single, one_smul, ← QuaternionGroupAlgebra.order_symm_apply,
    Equiv.apply_symm_apply]

end Catalogue
