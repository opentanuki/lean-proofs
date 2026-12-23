import Catalogue.Quaternions
import Catalogue.DualNumbers

/-! The dual quaternions and their maps: O000312 (Dual quaternions), M001057 (Dual quaternion
multiplication), M001058 (Dual quaternion squaring), M001059 (Dual quaternion conjugation), M001060
(Dual quaternion dual conjugation), M001061 (Dual quaternion combined conjugation), M001062 (Dual
quaternion norm), M001063 (Dual quaternion inverse), and M001064 (Dual quaternion transformation of
points).

The dual quaternions over a commutative ring `R` are the quaternions
`Catalogue.Quaternions (DualNumbers R)` over the dual numbers `R[ε]/(ε^2)` of
`Catalogue.DualNumbers`, the tensor product of the quaternions and the dual numbers, an
`R`-algebra in which `ε` is central. Their basis over `R` is `1, i, j, k, ε, εi, εj, εk`, the
products `b_s • c_t` of the basis `1, ε` of the dual numbers and the basis `1, i, j, k` of the
quaternions over the dual numbers, numbered `t + 4s` (`basis_apply`). Writing `σ = p + εq` with
quaternions `p, q` holding the coordinates on `1, i, j, k` and on `ε, εi, εj, εk`, the quaternion
conjugation is `σ̄ = p̄ + εq̄`, the dual-number conjugation `σ° = p - εq` applies the conjugation of
the dual numbers to the four coordinates, and the norm `σσ̄` is a dual number, given by its
coordinates in the basis `1, ε`. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Quaternion

/-- The dual quaternions over a commutative ring `R`: the quaternions over the dual numbers
`R[ε]/(ε^2)`, the tensor product of the quaternions and the dual numbers, in which `ε` commutes
with `i`, `j`, and `k`. -/
abbrev DualQuaternions (R : Type*) [CommRing R] : Type _ :=
  Quaternions (DualNumbers R)

/-- The basis `1, i, j, k, ε, εi, εj, εk` of the dual quaternions over `R`: the element with index
`t + 4s` is `b_s • c_t`, where `b_0, b_1` is the basis `1, ε` of the dual numbers and
`c_0, …, c_3` the basis `1, i, j, k` of the quaternions over the dual numbers. -/
noncomputable def DualQuaternions.basis (R : Type*) [CommRing R] :
    Basis (Fin 8) R (DualQuaternions R) :=
  ((DualNumbers.basis R).smulTower (Quaternions.basis (DualNumbers R))).reindex finProdFinEquiv

/-- The basis element with index `t + 4s` is `b_s • c_t`. -/
theorem DualQuaternions.basis_apply (R : Type*) [CommRing R] (s : Fin 2) (t : Fin 4) :
    DualQuaternions.basis R (finProdFinEquiv (s, t)) =
      DualNumbers.basis R s • Quaternions.basis (DualNumbers R) t := by
  rw [DualQuaternions.basis, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.smulTower_apply]

/-- Dual quaternion multiplication, the bilinear map `(σ, τ) ↦ στ`, which is
`(p + εq)(p' + εq') = pp' + ε(pq' + qp')`. -/
noncomputable def dualQuaternionMultiplication (R : Type*) [CommRing R] :
    DualQuaternions R →ₗ[R] DualQuaternions R →ₗ[R] DualQuaternions R :=
  LinearMap.mul R (DualQuaternions R)

/-- Dual quaternion squaring `σ ↦ σ^2 := σσ = p^2 + ε(pq + qp)`: the coordinates of `σ^2` in the
basis `1, i, j, k, ε, εi, εj, εk` as polynomials in the coordinates of `σ`. -/
noncomputable def dualQuaternionSquaring (R : Type*) [CommRing R] :
    Fin 8 → MvPolynomial (Fin 8) R :=
  diagonalPolynomial (DualQuaternions.basis R) (DualQuaternions.basis R)
    (LinearMap.mul R (DualQuaternions R))

/-- The quaternion conjugation of the dual quaternions, `σ̄ := p̄ + εq̄`, which negates the
coordinates on `i, j, k, εi, εj, εk`: the quaternion conjugation over the dual numbers. -/
noncomputable def dualQuaternionConjugation (R : Type*) [CommRing R] :
    DualQuaternions R →ₗ[R] DualQuaternions R :=
  (quaternionConjugation (DualNumbers R)).restrictScalars R

/-- The dual-number conjugation of the dual quaternions, `σ° := p - εq`, which negates the
coordinates on `ε, εi, εj, εk`: the conjugation of the dual numbers applied to the four
coordinates. -/
noncomputable def dualQuaternionDualConjugation (R : Type*) [CommRing R] :
    DualQuaternions R →ₗ[R] DualQuaternions R :=
  Hypercomplex.quaternionMap (dualNumberConjugation R)

/-- The combined conjugation of the dual quaternions, `σ^♯ := p̄ - εq̄`, the composite of the
quaternion and the dual-number conjugations, which negates the coordinates on `i, j, k, ε`. -/
noncomputable def dualQuaternionCombinedConjugation (R : Type*) [CommRing R] :
    DualQuaternions R →ₗ[R] DualQuaternions R :=
  Hypercomplex.quaternionMap (dualNumberConjugation R) ∘ₗ
    (quaternionConjugation (DualNumbers R)).restrictScalars R

/-- The dual quaternion norm `N(σ) := σσ̄ = pp̄ + ε(pq̄ + qp̄) = ∑ t, p_t^2 + 2ε ∑ t, p_t q_t`, a dual
number: its coordinates in the basis `1, ε` as polynomials in the coordinates
`p₀, p₁, p₂, p₃, q₀, q₁, q₂, q₃` of `σ`. -/
noncomputable def dualQuaternionNorm (R : Type*) [CommRing R] : Fin 2 → MvPolynomial (Fin 8) R :=
  ![X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2, 2 * (X 0 * X 4 + X 1 * X 5 + X 2 * X 6 + X 3 * X 7)]

/-- The dual quaternion inverse `σ⁻¹ := p⁻¹ - ε p⁻¹ q p⁻¹` with `p⁻¹ := (pp̄)⁻¹ p̄`, as rational
functions of the coordinates `p₀, …, p₃, q₀, …, q₃` of `σ = p + εq` over a field `F`: the
coordinates of `p⁻¹` on `1, i, j, k`, then those of `-p⁻¹ q p⁻¹` on `ε, εi, εj, εk`. -/
noncomputable def dualQuaternionInverse (F : Type*) [Field F] :
    Fin 8 → StraightLine.Division.RatFun 8 F :=
  let x := StraightLine.Division.vars 8 F
  let p : Quaternions (StraightLine.Division.RatFun 8 F) := ⟨x 0, x 1, x 2, x 3⟩
  let q : Quaternions (StraightLine.Division.RatFun 8 F) := ⟨x 4, x 5, x 6, x 7⟩
  let pinv := (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)⁻¹ • quaternionConjugation _ p
  let d := -(pinv * q * pinv)
  ![pinv.re, pinv.imI, pinv.imJ, pinv.imK, d.re, d.imI, d.imJ, d.imK]

/-- The transformation of points by a dual quaternion, `(σ, x) ↦ w := p x p̄ + q p̄ - p q̄` for
`σ = p + εq` and a pure quaternion `x = x₁i + x₂j + x₃k`, so that `σ(1 + εx)σ^♯ = pp̄ + εw`: the
coordinates of `w` in `i, j, k` as polynomials in the coordinates `X 0, …, X 7` of `σ` and
`X 8, X 9, X 10` of `x`. -/
noncomputable def dualQuaternionPointTransformation (R : Type*) [CommRing R] :
    Fin 3 → MvPolynomial (Fin (8 + 3)) R :=
  let p : Quaternions (MvPolynomial (Fin (8 + 3)) R) := ⟨X 0, X 1, X 2, X 3⟩
  let q : Quaternions (MvPolynomial (Fin (8 + 3)) R) := ⟨X 4, X 5, X 6, X 7⟩
  let x : Quaternions (MvPolynomial (Fin (8 + 3)) R) := ⟨0, X 8, X 9, X 10⟩
  Quaternions.imPart _ (p * x * quaternionConjugation _ p + q * quaternionConjugation _ p -
    p * quaternionConjugation _ q)

end Catalogue
