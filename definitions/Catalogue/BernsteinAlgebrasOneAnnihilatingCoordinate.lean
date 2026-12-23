import Catalogue.Support.JordanNonassociative

/-! The Bernstein algebras with one annihilating Peirce coordinate and their maps: O000255
(Bernstein
algebras with one annihilating Peirce coordinate), M000505 (Multiplication of the Bernstein algebras
with one annihilating coordinate), M000779 (Bernstein algebra B(m, β) squaring), M000780 (Bernstein
algebra B(m, β) associator), and M000956 (Bernstein algebra B(m, β) weight).

The algebra `B(m, β) = F e ⊕ U ⊕ F z` with `U := F^m` is given by its structure constants in the
basis `e, u_1, …, u_m, z`, with the indices `0`, `1, …, m`, and `m + 1`. The form `β` on `U` is
given by its matrix `β_ij := β(u_i, u_j)`, with rows and columns numbered from `0`. The object
record O000255 requires `β` symmetric and a field `F` of characteristic other than `2`, which the
multiplication record M000505 does not repeat. The definitions take an invertible `2` (`[Invertible
(2 : F)]`), with `1/2` its inverse `⅟2`, and accept every matrix `β`, used as given: the product
`u_i u_j` is `β_ij z`, so for a nonsymmetric `β` the algebra is not commutative. The squaring map
takes as variables the coordinates of its input in this basis. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

namespace BernsteinAlgebrasOneAnnihilatingCoordinate

/-- The index `a` is that of a basis element `u_a` of `U`, that is, `1 ≤ a ≤ m`. -/
def IsPeirce (m : ℕ) (a : Fin (m + 2)) : Prop :=
  1 ≤ (a : ℕ) ∧ (a : ℕ) ≤ m

instance (m : ℕ) (a : Fin (m + 2)) : Decidable (IsPeirce m a) :=
  inferInstanceAs (Decidable (1 ≤ (a : ℕ) ∧ (a : ℕ) ≤ m))

/-- The value `β(u_a, u_b)` for the indices `a` and `b` of two basis elements of `U`, and `0`
for other indices. -/
def form (m : ℕ) (F : Type*) [Field F]
    [Invertible (2 : F)] (β : Matrix (Fin m) (Fin m) F) (a b : Fin (m + 2)) : F :=
  if h : IsPeirce m a ∧ IsPeirce m b then
    β ⟨a - 1, by have := h.1.2; have := h.1.1; omega⟩
      ⟨b - 1, by have := h.2.2; have := h.2.1; omega⟩
  else 0

/-- The structure constants of `B(m, β)` in the basis `e, u_1, …, u_m, z`: `e e := e`,
`e u_i = u_i e := u_i / 2`, `u_i u_j := β(u_i, u_j) z`, and all other products of basis elements,
those with `z` among them, are `0`. -/
def tensor (m : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] (β : Matrix (Fin m) (Fin m) F) :
    Tensor (m + 2) (m + 2) (m + 2) F :=
  fun a b c =>
    if (a : ℕ) = 0 ∧ (b : ℕ) = 0 then (if (c : ℕ) = 0 then 1 else 0)
    else if (a : ℕ) = 0 ∧ IsPeirce m b then (if c = b then ⅟2 else 0)
    else if IsPeirce m a ∧ (b : ℕ) = 0 then (if c = a then ⅟2 else 0)
    else if IsPeirce m a ∧ IsPeirce m b ∧ (c : ℕ) = m + 1 then form m F β a b
    else 0

end BernsteinAlgebrasOneAnnihilatingCoordinate

/-- The Bernstein algebra `B(m, β) := F e ⊕ U ⊕ F z` over a field `F`, with `U := F^m` and a
bilinear form `β` on `U`: the algebra with the products `e e := e`, `e u = u e := u / 2`,
`u v := β(u, v) z` for `u, v ∈ U`, and `z a = a z := 0`. -/
abbrev BernsteinAlgebrasOneAnnihilatingCoordinate (m : ℕ) (F : Type*) [Field F] [Invertible (2 : F)]
    (β : Matrix (Fin m) (Fin m) F) : Type _ :=
  StructAlg F (BernsteinAlgebrasOneAnnihilatingCoordinate.tensor m F β)

/-- The basis `e, u_1, …, u_m, z` of `B(m, β)`. -/
noncomputable def BernsteinAlgebrasOneAnnihilatingCoordinate.basis (m : ℕ) (F : Type*) [Field F]
    [Invertible (2 : F)]
    (β : Matrix (Fin m) (Fin m) F) :
    Basis (Fin (m + 2)) F (BernsteinAlgebrasOneAnnihilatingCoordinate m F β) :=
  StructAlg.basis

/-- The multiplication of `B(m, β)`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def bernsteinAlgebraMultiplication (m : ℕ) (F : Type*) [Field F] [Invertible (2 : F)]
    (β : Matrix (Fin m) (Fin m) F) :
    BernsteinAlgebrasOneAnnihilatingCoordinate m F β →ₗ[F]
      BernsteinAlgebrasOneAnnihilatingCoordinate m F β →ₗ[F]
        BernsteinAlgebrasOneAnnihilatingCoordinate m F β :=
  LinearMap.mul F (BernsteinAlgebrasOneAnnihilatingCoordinate m F β)

/-- Squaring in `B(m, β)`, `x ↦ x^2 := xx = a^2 e + a u + β(u, u) z` for `x = a e + u + c z`: the
coordinates of `x^2` as polynomials in the coordinates of `x`. -/
noncomputable def bernsteinAlgebraSquaring (m : ℕ) (F : Type*) [Field F] [Invertible (2 : F)]
    (β : Matrix (Fin m) (Fin m) F) : Fin (m + 2) → MvPolynomial (Fin (m + 2)) F :=
  diagonalPolynomial (BernsteinAlgebrasOneAnnihilatingCoordinate.basis m F β)
    (BernsteinAlgebrasOneAnnihilatingCoordinate.basis m F β)
    (LinearMap.mul F (BernsteinAlgebrasOneAnnihilatingCoordinate m F β))

/-- The associator `(x, y, w) := (xy)w - x(yw)` of `B(m, β)`, a trilinear map. -/
noncomputable def bernsteinAlgebraAssociator (m : ℕ) (F : Type*) [Field F] [Invertible (2 : F)]
    (β : Matrix (Fin m) (Fin m) F) :
    BernsteinAlgebrasOneAnnihilatingCoordinate m F β →ₗ[F]
      BernsteinAlgebrasOneAnnihilatingCoordinate m F β →ₗ[F]
        BernsteinAlgebrasOneAnnihilatingCoordinate m F β →ₗ[F]
          BernsteinAlgebrasOneAnnihilatingCoordinate m F β :=
  associatorMap F (BernsteinAlgebrasOneAnnihilatingCoordinate m F β)

/-- The weight `ω(x) := a` of `x = a e + u + c z` in `B(m, β)`, the coefficient of `e`, as a
vector with one coordinate. -/
noncomputable def bernsteinAlgebraWeight (m : ℕ) (F : Type*) [Field F] [Invertible (2 : F)]
    (β : Matrix (Fin m) (Fin m) F) :
    BernsteinAlgebrasOneAnnihilatingCoordinate m F β →ₗ[F] (Fin 1 → F) where
  toFun x := fun _ => x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Catalogue
