import Catalogue.Support.LeibnizNilpotent
import OpenTanuki.Catalogue.IntTables
import OpenTanuki.Catalogue.DiagonalMinor

/-! The null-filiform Leibniz algebras `NF_n` and their maps: O000245 (Null-filiform Leibniz
algebras), M000495 (Multiplication of the null-filiform Leibniz algebras), M000754 (Null-filiform
Leibniz algebra squaring), M000755 (Null-filiform Leibniz algebra commutator), and M000756
(Null-filiform Leibniz algebra associator).

The algebra `NF_n` is given by its structure constants in the basis `e_1, …, e_n`, where `e_i` has
index `i - 1`, and these agree with the library's tensors `Tensor.nullFiliform` and
`Tensor.nullFiliformLeibniz`. The squaring map takes as variables the coordinates of its input in
this basis. The definitions make sense for every `n`, and the record takes `n ≥ 1`. -/

namespace Catalogue

open OpenTanuki Module

/-- The structure constants of `NF_n`: with `e_i` at index `i - 1`, the only nonzero products of
basis elements are `e_i e_1 := e_{i+1}` for `1 ≤ i ≤ n - 1`. -/
def NullFiliformLeibnizAlgebras.tensor (n : ℕ) (R : Type*) [CommRing R] : Tensor n n n R :=
  fun a b c =>
    if (b : ℕ) = 0 ∧ 1 ≤ (a : ℕ) + 1 ∧ (a : ℕ) + 1 ≤ n - 1 ∧ (c : ℕ) = a + 1 then 1 else 0

/-- The null-filiform Leibniz algebra `NF_n` over a field `F`: the algebra with basis
`e_1, …, e_n` whose only nonzero products of basis elements are `e_i e_1 := e_{i+1}` for
`1 ≤ i ≤ n - 1`. -/
abbrev NullFiliformLeibnizAlgebras (n : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (NullFiliformLeibnizAlgebras.tensor n F)

/-- The basis `e_1, …, e_n` of `NF_n`. -/
noncomputable def NullFiliformLeibnizAlgebras.basis (n : ℕ) (F : Type*) [Field F] :
    Basis (Fin (n)) F (NullFiliformLeibnizAlgebras n F) :=
  StructAlg.basis

/-- The structure constants are the library's tensor `Tensor.nullFiliform`. -/
theorem NullFiliformLeibnizAlgebras.tensor_eq_nullFiliform (n : ℕ) (R : Type*) [CommRing R] :
    NullFiliformLeibnizAlgebras.tensor n R = Tensor.nullFiliform R n := by
  funext a b c
  simp only [NullFiliformLeibnizAlgebras.tensor, Tensor.nullFiliform]
  have := c.2
  split_ifs <;> first | rfl | omega

/-- The structure constants are the library's tensor `Tensor.nullFiliformLeibniz`. -/
theorem NullFiliformLeibnizAlgebras.tensor_eq_nullFiliformLeibniz (n : ℕ) (R : Type*)
    [CommRing R] : NullFiliformLeibnizAlgebras.tensor n R = Tensor.nullFiliformLeibniz n := by
  funext a b c
  simp only [NullFiliformLeibnizAlgebras.tensor, Tensor.nullFiliformLeibniz]
  have := c.2
  split_ifs <;> first | rfl | omega

/-- The multiplication of `NF_n`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def nullFiliformLeibnizMultiplication (n : ℕ) (F : Type*) [Field F] :
    NullFiliformLeibnizAlgebras n F →ₗ[F] NullFiliformLeibnizAlgebras n F →ₗ[F]
      NullFiliformLeibnizAlgebras n F :=
  LinearMap.mul F (NullFiliformLeibnizAlgebras n F)

/-- Squaring in `NF_n`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis
`e_1, …, e_n` as polynomials in the coordinates of `x`. -/
noncomputable def nullFiliformLeibnizSquaring (n : ℕ) (F : Type*) [Field F] :
    Fin (n) → MvPolynomial (Fin (n)) F :=
  diagonalPolynomial (NullFiliformLeibnizAlgebras.basis n F) (NullFiliformLeibnizAlgebras.basis n F)
    (LinearMap.mul F (NullFiliformLeibnizAlgebras n F))

/-- The commutator of `NF_n`, the bilinear map `(x, y) ↦ [x, y] := xy - yx`. -/
noncomputable def nullFiliformLeibnizCommutator (n : ℕ) (F : Type*) [Field F] :
    NullFiliformLeibnizAlgebras n F →ₗ[F] NullFiliformLeibnizAlgebras n F →ₗ[F]
      NullFiliformLeibnizAlgebras n F :=
  commutatorMap F (NullFiliformLeibnizAlgebras n F)

/-- The associator of `NF_n`, the trilinear map
`(x, y, z) ↦ (x, y, z) := (xy)z - x(yz)`. -/
noncomputable def nullFiliformLeibnizAssociator (n : ℕ) (F : Type*) [Field F] :
    NullFiliformLeibnizAlgebras n F →ₗ[F] NullFiliformLeibnizAlgebras n F →ₗ[F]
      NullFiliformLeibnizAlgebras n F →ₗ[F] NullFiliformLeibnizAlgebras n F :=
  associatorMap F (NullFiliformLeibnizAlgebras n F)

end Catalogue
