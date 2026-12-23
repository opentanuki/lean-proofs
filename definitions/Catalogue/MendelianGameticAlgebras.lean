import Catalogue.Support.JordanNonassociative
import OpenTanuki.Catalogue.Gametic

/-! The Mendelian gametic algebras and their maps: O000253 (Mendelian gametic algebras of one
locus),
M000503 (Multiplication of the Mendelian gametic algebras), M000775 (Mendelian gametic algebra
squaring), M000776 (Mendelian gametic algebra associator), and M000954 (Mendelian gametic algebra
weight).

The gametic algebra `G(n)` with `n` alleles is given by its structure constants in the basis of
alleles `e_1, …, e_n`, where `e_i` has the index `i - 1`: the library's tensor `Tensor.gametic`,
with `e_i e_j = (e_i + e_j) / 2`, where `1/2` is `2⁻¹`. The object record O000253 requires a field
`F` of characteristic other than `2`, which the multiplication record M000503 does not repeat; all
the definitions here take it as an invertible `2` (`[Invertible (2 : F)]`). The squaring map takes
as variables the coordinates of its input. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The Mendelian gametic algebra `G(n)` of one locus with `n` alleles over a field `F`: the
algebra with basis `e_1, …, e_n` and the products `e_i e_j := (e_i + e_j) / 2`. -/
abbrev MendelianGameticAlgebras (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] : Type _ :=
  StructAlg F (Tensor.gametic (R := F) n)

/-- The basis of alleles `e_1, …, e_n` of `G(n)`. -/
noncomputable def MendelianGameticAlgebras.basis (n : ℕ) (F : Type*) [Field F]
    [Invertible (2 : F)] :
    Basis (Fin n) F (MendelianGameticAlgebras n F) :=
  StructAlg.basis

/-- The multiplication of `G(n)`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def mendelianGameticMultiplication (n : ℕ) (F : Type*) [Field F]
    [Invertible (2 : F)] :
    MendelianGameticAlgebras n F →ₗ[F] MendelianGameticAlgebras n F →ₗ[F]
      MendelianGameticAlgebras n F :=
  LinearMap.mul F (MendelianGameticAlgebras n F)

/-- Squaring in `G(n)`, `x ↦ x^2 := xx`, which is `ω(x) x` for the weight `ω(x) = ∑ i, x_i`: the
coordinates of `x^2` as polynomials in the coordinates of `x`. -/
noncomputable def mendelianGameticSquaring (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    Fin n → MvPolynomial (Fin n) F :=
  diagonalPolynomial (MendelianGameticAlgebras.basis n F) (MendelianGameticAlgebras.basis n F)
    (LinearMap.mul F (MendelianGameticAlgebras n F))

/-- The associator `(x, y, z) := (xy)z - x(yz)` of `G(n)`, a trilinear map. -/
noncomputable def mendelianGameticAssociator (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    MendelianGameticAlgebras n F →ₗ[F] MendelianGameticAlgebras n F →ₗ[F]
      MendelianGameticAlgebras n F →ₗ[F] MendelianGameticAlgebras n F :=
  associatorMap F (MendelianGameticAlgebras n F)

/-- The weight `ω(x) := ∑ i, x_i` of `x = ∑ i, x_i e_i` in `G(n)`, the linear form that takes the
value `1` on every allele, as a vector with one coordinate. -/
noncomputable def mendelianGameticWeight (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    MendelianGameticAlgebras n F →ₗ[F] (Fin 1 → F) where
  toFun x := fun _ => ∑ i, x i
  map_add' x y := funext fun _ => by
    simp only [StructAlg.add_apply, Pi.add_apply]
    exact Finset.sum_add_distrib
  map_smul' c x := funext fun _ => by
    simp only [StructAlg.smul_apply, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    exact (Finset.mul_sum _ _ _).symm

end Catalogue
