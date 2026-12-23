import Catalogue.Support.LeibnizNilpotent

/-! The conjugation quandle algebras of finite groups and their maps: O000282 (Conjugation quandle
algebras of finite groups), M000532 (Multiplication of the conjugation quandle algebras), M000863
(Conjugation quandle algebra squaring), M000864 (Conjugation quandle algebra commutator), and
M000865 (Conjugation quandle algebra associator).

For a finite group `G`, the conjugation quandle `Conj(G)` is the type `ConjugationQuandle G`, a copy
of `G` with the operation `a ◁ b := b⁻¹ a b`. Its algebra `F[Conj(G)]` is Mathlib's `MonoidAlgebra`
of this magma, whose product is `e_a e_b := e_{b⁻¹ a b}` on the basis elements `e_a`. The record
makes the enumeration of the elements of `G` part of the data, so the basis, and the squaring map in
its coordinates, take a listing `e : G ≃ Fin N` of the elements, with `e_a` at the index `e a`. -/

namespace Catalogue

open OpenTanuki Module

/-- The conjugation quandle `Conj(G)` of a group `G`: a copy of `G` with the operation
`a ◁ b := b⁻¹ a b`. -/
def ConjugationQuandle (G : Type*) [Group G] : Type _ := G

namespace ConjugationQuandle

variable {G : Type*} [Group G]

/-- The element of `Conj(G)` given by `a ∈ G`. -/
def mk (a : G) : ConjugationQuandle G := a

/-- The element of `G` underlying an element of `Conj(G)`. -/
def val (a : ConjugationQuandle G) : G := a

/-- The quandle operation `a ◁ b := b⁻¹ a b`, written as the product of `Conj(G)`. -/
instance : Mul (ConjugationQuandle G) := ⟨fun a b => mk ((val b)⁻¹ * val a * val b)⟩

/-- The quandle has the elements of `G`. -/
instance [Fintype G] : Fintype (ConjugationQuandle G) := inferInstanceAs (Fintype G)

/-- Equality in the quandle is equality in `G`. -/
instance [DecidableEq G] : DecidableEq (ConjugationQuandle G) := inferInstanceAs (DecidableEq G)

/-- The quandle operation on elements of `G`. -/
theorem mk_mul_mk (a b : G) : mk a * mk b = mk (b⁻¹ * a * b) := rfl

/-- Listing the quandle by a listing of `G`. -/
def equiv {N : ℕ} (e : G ≃ Fin N) : ConjugationQuandle G ≃ Fin N := e

end ConjugationQuandle

/-- The algebra `F[Conj(G)]` of the conjugation quandle of a finite group `G` over a field `F`: the
vector space with basis `e_a` for `a ∈ G` and product `e_a e_b := e_{b⁻¹ a b}`. -/
abbrev ConjugationQuandleAlgebras (G : Type*) [Group G] [Fintype G] (F : Type*) [Field F] :
    Type _ :=
  MonoidAlgebra F (ConjugationQuandle G)

/-- The basis `e_a`, `a ∈ G`, of `F[Conj(G)]` in the order of a listing `e : G ≃ Fin N`, with `e_a`
at the index `e a`. -/
noncomputable def ConjugationQuandleAlgebras.basis (G : Type*) [Group G] [Fintype G] (F : Type*)
    [Field F] {N : ℕ} (e : G ≃ Fin N) : Basis (Fin N) F (ConjugationQuandleAlgebras G F) :=
  (MonoidAlgebra.basis (ConjugationQuandle G) F).reindex (ConjugationQuandle.equiv e)

namespace ConjugationQuandleAlgebras

variable (G : Type*) [Group G] [Fintype G] (F : Type*) [Field F] {N : ℕ} (e : G ≃ Fin N)

/-- The basis element at the index `i` is `e_a` for `a = e⁻¹ i`. -/
theorem basis_apply (i : Fin N) :
    basis G F e i = MonoidAlgebra.single (ConjugationQuandle.mk (e.symm i)) 1 := by
  rw [basis, Basis.reindex_apply, MonoidAlgebra.basis_apply]
  rfl

/-- The product of basis elements: `e_a e_b = e_{b⁻¹ a b}`. -/
theorem basis_mul_basis (i j : Fin N) :
    basis G F e i * basis G F e j = basis G F e (e ((e.symm j)⁻¹ * e.symm i * e.symm j)) := by
  rw [basis_apply, basis_apply, basis_apply, MonoidAlgebra.single_mul_single, mul_one,
    ConjugationQuandle.mk_mul_mk, Equiv.symm_apply_apply]

/-- The structure tensor in the basis listed by `e`: the entry at `(i, j, k)` is `1` when
`e⁻¹ k = b⁻¹ a b` for `a = e⁻¹ i` and `b = e⁻¹ j`, and `0` otherwise. -/
theorem structureTensor_basis [DecidableEq G] (i j k : Fin N) :
    structureTensor (basis G F e) i j k =
      if e ((e.symm j)⁻¹ * e.symm i * e.symm j) = k then 1 else 0 := by
  rw [structureTensor_apply, basis_mul_basis, Basis.repr_self, Finsupp.single_apply]

end ConjugationQuandleAlgebras

/-- The multiplication of `F[Conj(G)]`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def conjugationQuandleMultiplication (G : Type*) [Group G] [Fintype G] (F : Type*)
    [Field F] :
    ConjugationQuandleAlgebras G F →ₗ[F] ConjugationQuandleAlgebras G F →ₗ[F]
      ConjugationQuandleAlgebras G F :=
  LinearMap.mul F (ConjugationQuandleAlgebras G F)

/-- Squaring in `F[Conj(G)]`, `x ↦ z := xx`: the coordinates of `xx` in the basis listed by `e` as
polynomials in the coordinates of `x`. -/
noncomputable def conjugationQuandleSquaring (G : Type*) [Group G] [Fintype G] (F : Type*)
    [Field F] {N : ℕ} (e : G ≃ Fin N) : Fin N → MvPolynomial (Fin N) F :=
  diagonalPolynomial (ConjugationQuandleAlgebras.basis G F e)
    (ConjugationQuandleAlgebras.basis G F e) (LinearMap.mul F (ConjugationQuandleAlgebras G F))

/-- The commutator of `F[Conj(G)]`, the bilinear map `(x, y) ↦ z := xy - yx`. -/
noncomputable def conjugationQuandleCommutator (G : Type*) [Group G] [Fintype G] (F : Type*)
    [Field F] :
    ConjugationQuandleAlgebras G F →ₗ[F] ConjugationQuandleAlgebras G F →ₗ[F]
      ConjugationQuandleAlgebras G F :=
  commutatorMap F (ConjugationQuandleAlgebras G F)

/-- The associator of `F[Conj(G)]`, the trilinear map `(x, y, z) ↦ w := (xy)z - x(yz)`. -/
noncomputable def conjugationQuandleAssociator (G : Type*) [Group G] [Fintype G] (F : Type*)
    [Field F] :
    ConjugationQuandleAlgebras G F →ₗ[F] ConjugationQuandleAlgebras G F →ₗ[F]
      ConjugationQuandleAlgebras G F →ₗ[F] ConjugationQuandleAlgebras G F :=
  associatorMap F (ConjugationQuandleAlgebras G F)

end Catalogue
