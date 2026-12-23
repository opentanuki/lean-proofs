import Catalogue.Support.LeibnizNilpotent

/-! The Alexander quandle algebras and their maps: O000281 (Alexander quandle algebras), M000531
(Multiplication of the Alexander quandle algebras), M000860 (Alexander quandle algebra squaring),
M000861 (Alexander quandle algebra commutator), and M000862 (Alexander quandle algebra associator).

For a finite abelian group `A`, written additively, and an automorphism `φ` of `A`, the Alexander
quandle `Alex(A, φ)` is the type `AlexanderQuandle A φ`, a copy of `A` with the operation
`x * y := φ(x) + (id - φ)(y)`. Its algebra `F[Alex(A, φ)]` is Mathlib's `MonoidAlgebra` of this
magma, whose product is `e_x e_y := e_{x * y}` on the basis elements `e_x`. The record makes the
enumeration of the elements of `A` part of the data, so the basis, and the squaring map in its
coordinates, take a listing `e : A ≃ Fin N` of the elements, with `e_x` at the index `e x`. -/

namespace Catalogue

open OpenTanuki Module

/-- The Alexander quandle `Alex(A, φ)` of an abelian group `A` and an automorphism `φ` of `A`: a
copy of `A` with the operation `x * y := φ(x) + (id - φ)(y)`. -/
def AlexanderQuandle (A : Type*) [AddCommGroup A] (_φ : A ≃+ A) : Type _ := A

namespace AlexanderQuandle

variable {A : Type*} [AddCommGroup A] (φ : A ≃+ A)

/-- The element of `Alex(A, φ)` given by `x ∈ A`. -/
def mk (x : A) : AlexanderQuandle A φ := x

/-- The element of `A` underlying an element of `Alex(A, φ)`. -/
def val (x : AlexanderQuandle A φ) : A := x

/-- The quandle operation `x * y := φ(x) + (id - φ)(y)`. -/
instance : Mul (AlexanderQuandle A φ) := ⟨fun x y => mk φ (φ (val φ x) + (val φ y - φ (val φ y)))⟩

/-- The quandle has the elements of `A`. -/
instance [Fintype A] : Fintype (AlexanderQuandle A φ) := inferInstanceAs (Fintype A)

/-- Equality in the quandle is equality in `A`. -/
instance [DecidableEq A] : DecidableEq (AlexanderQuandle A φ) := inferInstanceAs (DecidableEq A)

/-- The quandle operation on elements of `A`. -/
theorem mk_mul_mk (x y : A) : mk φ x * mk φ y = mk φ (φ x + (y - φ y)) := rfl

/-- Listing the quandle by a listing of `A`. -/
def equiv {N : ℕ} (e : A ≃ Fin N) : AlexanderQuandle A φ ≃ Fin N := e

end AlexanderQuandle

/-- The algebra `F[Alex(A, φ)]` of the Alexander quandle of a finite abelian group `A` and an
automorphism `φ`, over a field `F`: the vector space with basis `e_x` for `x ∈ A` and product
`e_x e_y := e_{x * y}` with `x * y := φ(x) + (id - φ)(y)`. -/
abbrev AlexanderQuandleAlgebras (A : Type*) [AddCommGroup A] [Fintype A] (φ : A ≃+ A) (F : Type*)
    [Field F] : Type _ :=
  MonoidAlgebra F (AlexanderQuandle A φ)

/-- The basis `e_x`, `x ∈ A`, of `F[Alex(A, φ)]` in the order of a listing `e : A ≃ Fin N`, with
`e_x` at the index `e x`. -/
noncomputable def AlexanderQuandleAlgebras.basis (A : Type*) [AddCommGroup A] [Fintype A]
    (φ : A ≃+ A) (F : Type*) [Field F] {N : ℕ} (e : A ≃ Fin N) :
    Basis (Fin N) F (AlexanderQuandleAlgebras A φ F) :=
  (MonoidAlgebra.basis (AlexanderQuandle A φ) F).reindex (AlexanderQuandle.equiv φ e)

namespace AlexanderQuandleAlgebras

variable (A : Type*) [AddCommGroup A] [Fintype A] (φ : A ≃+ A) (F : Type*) [Field F] {N : ℕ}
  (e : A ≃ Fin N)

/-- The basis element at the index `i` is `e_x` for `x = e⁻¹ i`. -/
theorem basis_apply (i : Fin N) :
    basis A φ F e i = MonoidAlgebra.single (AlexanderQuandle.mk φ (e.symm i)) 1 := by
  rw [basis, Basis.reindex_apply, MonoidAlgebra.basis_apply]
  rfl

/-- The product of basis elements: `e_x e_y = e_{φ(x) + y - φ(y)}`. -/
theorem basis_mul_basis (i j : Fin N) :
    basis A φ F e i * basis A φ F e j =
      basis A φ F e (e (φ (e.symm i) + (e.symm j - φ (e.symm j)))) := by
  rw [basis_apply, basis_apply, basis_apply, MonoidAlgebra.single_mul_single, mul_one,
    AlexanderQuandle.mk_mul_mk, Equiv.symm_apply_apply]

/-- The structure tensor in the basis listed by `e`: the entry at `(i, j, k)` is `1` when
`e⁻¹ k = φ(e⁻¹ i) + e⁻¹ j - φ(e⁻¹ j)` and `0` otherwise. -/
theorem structureTensor_basis [DecidableEq A] (i j k : Fin N) :
    structureTensor (basis A φ F e) i j k =
      if e (φ (e.symm i) + (e.symm j - φ (e.symm j))) = k then 1 else 0 := by
  rw [structureTensor_apply, basis_mul_basis, Basis.repr_self, Finsupp.single_apply]

end AlexanderQuandleAlgebras

/-- The multiplication of `F[Alex(A, φ)]`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def alexanderQuandleMultiplication (A : Type*) [AddCommGroup A] [Fintype A]
    (φ : A ≃+ A) (F : Type*) [Field F] :
    AlexanderQuandleAlgebras A φ F →ₗ[F] AlexanderQuandleAlgebras A φ F →ₗ[F]
      AlexanderQuandleAlgebras A φ F :=
  LinearMap.mul F (AlexanderQuandleAlgebras A φ F)

/-- Squaring in `F[Alex(A, φ)]`, `u ↦ w := uu`: the coordinates of `uu` in the basis listed by `e`
as polynomials in the coordinates of `u`. -/
noncomputable def alexanderQuandleSquaring (A : Type*) [AddCommGroup A] [Fintype A] (φ : A ≃+ A)
    (F : Type*) [Field F] {N : ℕ} (e : A ≃ Fin N) : Fin N → MvPolynomial (Fin N) F :=
  diagonalPolynomial (AlexanderQuandleAlgebras.basis A φ F e)
    (AlexanderQuandleAlgebras.basis A φ F e) (LinearMap.mul F (AlexanderQuandleAlgebras A φ F))

/-- The commutator of `F[Alex(A, φ)]`, the bilinear map `(u, v) ↦ w := uv - vu`. -/
noncomputable def alexanderQuandleCommutator (A : Type*) [AddCommGroup A] [Fintype A]
    (φ : A ≃+ A) (F : Type*) [Field F] :
    AlexanderQuandleAlgebras A φ F →ₗ[F] AlexanderQuandleAlgebras A φ F →ₗ[F]
      AlexanderQuandleAlgebras A φ F :=
  commutatorMap F (AlexanderQuandleAlgebras A φ F)

/-- The associator of `F[Alex(A, φ)]`, the trilinear map `(u, v, w) ↦ z := (uv)w - u(vw)`. -/
noncomputable def alexanderQuandleAssociator (A : Type*) [AddCommGroup A] [Fintype A]
    (φ : A ≃+ A) (F : Type*) [Field F] :
    AlexanderQuandleAlgebras A φ F →ₗ[F] AlexanderQuandleAlgebras A φ F →ₗ[F]
      AlexanderQuandleAlgebras A φ F →ₗ[F] AlexanderQuandleAlgebras A φ F :=
  associatorMap F (AlexanderQuandleAlgebras A φ F)

end Catalogue
