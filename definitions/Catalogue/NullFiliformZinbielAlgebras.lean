import Catalogue.Support.LeibnizNilpotent
import OpenTanuki.Catalogue.SmallDegenerations

/-! The null-filiform Zinbiel algebras `Z^d_1` and their maps: O000246 (Null-filiform Zinbiel
algebras), M000496 (Multiplication of the null-filiform Zinbiel algebras), M000757 (Null-filiform
Zinbiel algebra squaring), M000758 (Null-filiform Zinbiel algebra commutator), and M000759
(Null-filiform Zinbiel algebra associator).

The algebra `Z^d_1` is given by its structure constants in the basis `e_1, …, e_d`, where `e_i` has
index `i - 1`, and these agree with the library's tensor `Tensor.nullFiliformZinbiel`. The squaring
map takes as variables the coordinates of its input in this basis. The definitions make sense for
every `d`, and the record takes `d ≥ 1`. -/

namespace Catalogue

open OpenTanuki Module

/-- The structure constants of `Z^d_1`: with `e_i` at index `i - 1`, the product of basis
elements is `e_i e_j := binom(i + j - 1, j) e_{i+j}` when `i + j ≤ d`, and zero otherwise. -/
def NullFiliformZinbielAlgebras.tensor (d : ℕ) (R : Type*) [CommRing R] : Tensor d d d R :=
  fun a b c =>
    let i := (a : ℕ) + 1
    let j := (b : ℕ) + 1
    if (c : ℕ) + 1 = i + j then ((i + j - 1).choose j : R) else 0

/-- The null-filiform Zinbiel algebra `Z^d_1` over a field `F`: the algebra with basis
`e_1, …, e_d` in which `e_i e_j := binom(i + j - 1, j) e_{i+j}` when `i + j ≤ d`, and
`e_i e_j := 0` otherwise. -/
abbrev NullFiliformZinbielAlgebras (d : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (NullFiliformZinbielAlgebras.tensor d F)

/-- The basis `e_1, …, e_d` of `Z^d_1`. -/
noncomputable def NullFiliformZinbielAlgebras.basis (d : ℕ) (F : Type*) [Field F] :
    Basis (Fin (d)) F (NullFiliformZinbielAlgebras d F) :=
  StructAlg.basis

/-- The structure constants are the library's tensor `Tensor.nullFiliformZinbiel`. -/
theorem NullFiliformZinbielAlgebras.tensor_eq (d : ℕ) (R : Type*) [CommRing R] :
    NullFiliformZinbielAlgebras.tensor d R = Tensor.nullFiliformZinbiel d := by
  funext a b c
  simp only [NullFiliformZinbielAlgebras.tensor, Tensor.nullFiliformZinbiel]
  split_ifs with h1 h2 h2
  · congr 2
    omega
  · omega
  · omega
  · rfl

/-- The multiplication of `Z^d_1`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def nullFiliformZinbielMultiplication (d : ℕ) (F : Type*) [Field F] :
    NullFiliformZinbielAlgebras d F →ₗ[F] NullFiliformZinbielAlgebras d F →ₗ[F]
      NullFiliformZinbielAlgebras d F :=
  LinearMap.mul F (NullFiliformZinbielAlgebras d F)

/-- Squaring in `Z^d_1`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis
`e_1, …, e_d` as polynomials in the coordinates of `x`. -/
noncomputable def nullFiliformZinbielSquaring (d : ℕ) (F : Type*) [Field F] :
    Fin (d) → MvPolynomial (Fin (d)) F :=
  diagonalPolynomial (NullFiliformZinbielAlgebras.basis d F) (NullFiliformZinbielAlgebras.basis d F)
    (LinearMap.mul F (NullFiliformZinbielAlgebras d F))

/-- The commutator of `Z^d_1`, the bilinear map `(x, y) ↦ [x, y] := xy - yx`. -/
noncomputable def nullFiliformZinbielCommutator (d : ℕ) (F : Type*) [Field F] :
    NullFiliformZinbielAlgebras d F →ₗ[F] NullFiliformZinbielAlgebras d F →ₗ[F]
      NullFiliformZinbielAlgebras d F :=
  commutatorMap F (NullFiliformZinbielAlgebras d F)

/-- The associator of `Z^d_1`, the trilinear map
`(x, y, z) ↦ (x, y, z) := (xy)z - x(yz)`. -/
noncomputable def nullFiliformZinbielAssociator (d : ℕ) (F : Type*) [Field F] :
    NullFiliformZinbielAlgebras d F →ₗ[F] NullFiliformZinbielAlgebras d F →ₗ[F]
      NullFiliformZinbielAlgebras d F →ₗ[F] NullFiliformZinbielAlgebras d F :=
  associatorMap F (NullFiliformZinbielAlgebras d F)

end Catalogue
