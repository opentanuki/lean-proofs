import Catalogue.Support.PolynomialCrypto
import Catalogue.Support.Hypercomplex
import Catalogue.CayleyDicksonLoopAlgebras
import Catalogue.QuaternionGroupAlgebra
import Catalogue.HyperDualNumbers
import Catalogue.EvenExteriorAlgebras
import Catalogue.DiracAlgebra
import Catalogue.Maps.CliffordConjugation
import Catalogue.Maps.CliffordSquaredNorm
import Catalogue.ComplexNumbers
import OpenTanuki.GroupTheory.GroupAlgebra

/-! Lean definitions of the conjugations and norms of the involutive algebras M003690-M003701 and of
the trace of the complex numbers M003702:

* the Cayley-Dickson loop algebras `R[Q_n]` (O000008): the loop inversion `[q] ↦ [q⁻¹]` extended
  linearly, which the quotient onto the Cayley-Dickson algebra `A_n` sends to its conjugation, and
  the norm `N(x) := ⟨x x*⟩_{[e_0]} = ∑_q x_q²`, the coefficient of the identity in `x x*`;
* the group algebra `R[Q_8]` (O000359): the inversion `e_g ↦ e_{g⁻¹}` extended linearly, which the
  quotient onto the quaternions sends to quaternion conjugation, and the norm
  `N(x) := ⟨x x*⟩_{e_1} = ∑_g x_g²`;
* the hyper-dual numbers (O000309): the conjugation negating `ε_1` and `ε_2`, the tensor product of
  the conjugations of the two dual number factors, and the norm `x x* = a_0² + 2(a_0a_3 - a_1a_2) ε_1ε_2`;
* the exterior algebras `Λ(R^n)` (O000126) and even exterior algebras (O000129): the Clifford
  conjugation `e_S ↦ (-1)^{k(k+1)/2} e_S` for `|S| = k`, and the squared norm `⟨x x̃⟩_0 = x_∅²`;
* the Dirac algebra `Cl_{1,3}(R)` (O000344): the Clifford conjugation and the squared norm of the
  Clifford algebras for `(p, q) = (1, 3)`;
* the complex numbers (O000304): the trace `Tr(a + bi) = 2a` of multiplication. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Finset

/-- The number of the inverse of the element with number `a` of the Cayley-Dickson loop `Q_n`:
`(±e_0)⁻¹ = ±e_0` and `(±e_i)⁻¹ = ∓e_i` for `i ≥ 1`. -/
def cayleyDicksonLoopInverseIndex (n : ℕ) (a : Fin (2 ^ (n + 1))) : Fin (2 ^ (n + 1)) :=
  let q := CayleyDicksonLoops.ofIndex a
  CayleyDicksonLoops.toIndex ⟨if (q.index : ℕ) = 0 then q.sign else -q.sign, q.index⟩

/-- Cayley-Dickson loop algebra conjugation (M003690): the linear map `[q] ↦ [q⁻¹]` of `R[Q_n]`
(O000008), the inversion of the loop extended linearly. -/
noncomputable def cayleyDicksonLoopAlgebraConjugation (n : ℕ) (R : Type*) [CommRing R] :
    CayleyDicksonLoopAlgebras n R →ₗ[R] CayleyDicksonLoopAlgebras n R :=
  (CayleyDicksonLoopAlgebras.basis n R).constr R fun a =>
    CayleyDicksonLoopAlgebras.basis n R (cayleyDicksonLoopInverseIndex n a)

/-- Cayley-Dickson loop algebra norm (M003691): `N(x) := ∑_q x_q²`, the coefficient of `[e_0]` in
`x x*` for `x ∈ R[Q_n]` (O000008), as a polynomial in the coordinates of `x`. -/
noncomputable def cayleyDicksonLoopAlgebraNorm (n : ℕ) (R : Type*) [CommRing R] :
    Fin 1 → MvPolynomial (Fin (2 ^ (n + 1))) R :=
  fun _ => ∑ a, X a ^ 2

/-- Group algebra conjugation for the quaternion group (M003692): the linear map
`e_g ↦ e_{g⁻¹}` of `R[Q_8]` (O000359). -/
noncomputable def groupAlgebraConjugationForTheQuaternionGroup (R : Type*) [CommRing R] :
    QuaternionGroupAlgebra R →ₗ[R] QuaternionGroupAlgebra R :=
  GroupTheory.invol (G := QuaternionGroup 2) (R := R)

/-- Group algebra norm for the quaternion group (M003693): `N(x) := ∑_g x_g²`, the coefficient of
`e_1` in `x x*` for `x ∈ R[Q_8]` (O000359), as a polynomial in the coordinates of `x` in the basis
`e_1, e_i, e_j, e_k, e_{-1}, e_{-i}, e_{-j}, e_{-k}`. -/
noncomputable def groupAlgebraNormForTheQuaternionGroup (R : Type*) [CommRing R] :
    Fin 1 → MvPolynomial (Fin 8) R :=
  fun _ => ∑ a, X a ^ 2

/-- Hyper-dual conjugation (M003694): the linear map
`a_0 + a_1ε_1 + a_2ε_2 + a_3ε_1ε_2 ↦ a_0 - a_1ε_1 - a_2ε_2 + a_3ε_1ε_2` of the hyper-dual numbers
(O000309). -/
noncomputable def hyperDualConjugation (R : Type*) [CommRing R] :
    HyperDualNumbers R →ₗ[R] HyperDualNumbers R :=
  Hypercomplex.diagonalMap (HyperDualNumbers.basis R) ![1, -1, -1, 1]

/-- Hyper-dual norm (M003695): `N(x) := x x* = a_0² + 2(a_0a_3 - a_1a_2) ε_1ε_2` for
`x = a_0 + a_1ε_1 + a_2ε_2 + a_3ε_1ε_2` (O000309), as polynomials in the coordinates of `x` giving
the coordinates of `x x*` in the basis `1, ε_1, ε_2, ε_1ε_2`. -/
noncomputable def hyperDualNorm (R : Type*) [CommRing R] : Fin 4 → MvPolynomial (Fin 4) R :=
  ![X 0 ^ 2, 0, 0, 2 * (X 0 * X 3 - X 1 * X 2)]

/-- Exterior algebra conjugation (M003696): the linear map `e_S ↦ (-1)^{k(k+1)/2} e_S` for
`|S| = k` of `Λ(R^n)` (O000126), the composite of the reversion and the grade involution. -/
noncomputable def exteriorAlgebraConjugation (n : ℕ) (R : Type*) [CommRing R] :
    ExteriorAlgebras n R →ₗ[R] ExteriorAlgebras n R :=
  (ExteriorAlgebras.basis n R).constr R fun a =>
    let k := (univ.filter fun s : Fin n => (a : ℕ).testBit s).card
    (-1 : R) ^ (k * (k + 1) / 2) • ExteriorAlgebras.basis n R a

/-- Exterior algebra squared norm (M003697): `N(x) := ⟨x x̃⟩_0 = x_∅²` for `x ∈ Λ(R^n)` (O000126),
the scalar part of the product of `x` with its reversion, since `e_S ẽ_S = 0` for `S ≠ ∅`. -/
noncomputable def exteriorAlgebraSquaredNorm (n : ℕ) (R : Type*) [CommRing R] :
    Fin 1 → MvPolynomial (Fin (2 ^ n)) R :=
  fun _ => X ⟨0, Nat.two_pow_pos n⟩ ^ 2

/-- Even exterior algebra conjugation (M003698): the linear map `e_S ↦ (-1)^{k(k+1)/2} e_S` for
`|S| = k` of `Λ^even(R^n)` (O000129), where the basis element of index `a` is `e_S` for the
blade `S` with index `Blade.even n a` in `Λ(R^n)`. -/
noncomputable def evenExteriorAlgebraConjugation (n : ℕ) (R : Type*) [CommRing R] :
    EvenExteriorAlgebras n R →ₗ[R] EvenExteriorAlgebras n R :=
  (EvenExteriorAlgebras.basis n R).constr R fun a =>
    let k := (univ.filter fun s : Fin n => (Blade.even n a).testBit s).card
    (-1 : R) ^ (k * (k + 1) / 2) • EvenExteriorAlgebras.basis n R a

/-- Even exterior algebra squared norm (M003699): `N(x) := ⟨x x̃⟩_0 = x_∅²` for
`x ∈ Λ^even(R^n)` (O000129), where the basis element of index `0` is `e_∅ = 1`. -/
noncomputable def evenExteriorAlgebraSquaredNorm (n : ℕ) (R : Type*) [CommRing R] :
    Fin 1 → MvPolynomial (Fin (2 ^ (n - 1))) R :=
  fun _ => X ⟨0, Nat.two_pow_pos _⟩ ^ 2

/-- Dirac algebra conjugation (M003700): the Clifford conjugation `e_S ↦ (-1)^{k(k+1)/2} e_S`
for `|S| = k` of the Dirac algebra `Cl_{1,3}(R)` (O000344). -/
noncomputable def diracAlgebraConjugation (R : Type*) [CommRing R] :
    DiracAlgebra R →ₗ[R] DiracAlgebra R :=
  cliffordConjugation 1 3 R

/-- Dirac algebra squared norm (M003701): `N(x) := ⟨x x̃⟩_0 = ∑_S η(S) x_S²` for `x ∈ Cl_{1,3}(R)`
(O000344), with the basis `γ^S` for `S ⊆ {0, 1, 2, 3}`, where `η(S)` is `-1` raised to the number
of elements of `S` among `1, 2, 3`. -/
noncomputable def diracAlgebraSquaredNorm (R : Type*) [CommRing R] :
    Fin 1 → MvPolynomial (Fin (2 ^ (1 + 3))) R :=
  cliffordSquaredNorm 1 3 R

/-- Complex trace (M003702): the trace `Tr(z)` of multiplication by `z = a + bi` on the complex
numbers over `R` (O000304), the linear map `a + bi ↦ 2a` with one output coordinate. -/
noncomputable def complexTrace (R : Type*) [CommRing R] :
    ComplexNumbers R →ₗ[R] (Fin 1 → R) :=
  traceForm (ComplexNumbers.basis R)

end Catalogue
