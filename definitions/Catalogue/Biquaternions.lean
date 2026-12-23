import Catalogue.Quaternions
import Catalogue.ComplexNumbers
import Catalogue.Support.Hypercomplex

/-! The biquaternions and their maps: O000311 (Biquaternions), M001050 (Biquaternion
multiplication), M001051 (Biquaternion squaring), M001052 (Biquaternion conjugation), M001053
(Biquaternion complex conjugation), M001054 (Biquaternion total conjugation), M001055 (Biquaternion
norm), and M001056 (Biquaternion inverse).

The biquaternions `ℍ_R ⊗_R ℂ_R` over a commutative ring `R` are the quaternions
`Catalogue.Quaternions (ComplexNumbers R)` over the complex numbers `ℂ_R = R[h]/(h^2 + 1)` of
`Catalogue.ComplexNumbers`, an `R`-algebra in which `h` is central. Their basis over `R` is
`1, i, j, k, h, hi, hj, hk`, the products `b_s • c_t` of the basis `1, h` of `ℂ_R` and the basis
`1, i, j, k` of the quaternions over `ℂ_R`, numbered `t + 4s` (`basis_apply`). Writing
`q = q_r + h q_i` with quaternions `q_r, q_i` holding the coordinates on `1, i, j, k` and on
`h, hi, hj, hk`, the quaternion conjugation of `ℍ[ℂ_R]` is `q̄ = q̄_r + h q̄_i`, the complex
conjugation `q_r - h q_i` conjugates the four complex coordinates, and the norm `q q̄` is a complex
number, given by its coordinates in the basis `1, h`. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Quaternion

/-- The biquaternions over a commutative ring `R`: the quaternions over the complex numbers
`ℂ_R = R[h]/(h^2 + 1)`, the tensor product `ℍ_R ⊗_R ℂ_R` in which `h` commutes with `i`, `j`,
and `k`. -/
abbrev Biquaternions (R : Type*) [CommRing R] : Type _ :=
  Quaternions (ComplexNumbers R)

/-- The basis `1, i, j, k, h, hi, hj, hk` of the biquaternions over `R`: the element with index
`t + 4s` is `b_s • c_t`, where `b_0, b_1` is the basis `1, h` of `ℂ_R` and `c_0, …, c_3` the basis
`1, i, j, k` of the quaternions over `ℂ_R`. -/
noncomputable def Biquaternions.basis (R : Type*) [CommRing R] :
    Basis (Fin 8) R (Biquaternions R) :=
  ((ComplexNumbers.basis R).smulTower (Quaternions.basis (ComplexNumbers R))).reindex
    finProdFinEquiv

/-- The basis element with index `t + 4s` is `b_s • c_t`. -/
theorem Biquaternions.basis_apply (R : Type*) [CommRing R] (s : Fin 2) (t : Fin 4) :
    Biquaternions.basis R (finProdFinEquiv (s, t)) =
      ComplexNumbers.basis R s • Quaternions.basis (ComplexNumbers R) t := by
  rw [Biquaternions.basis, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.smulTower_apply]

/-- Biquaternion multiplication, the bilinear map `(p, q) ↦ pq`, which is
`(p_r + h p_i)(q_r + h q_i) = (p_r q_r - p_i q_i) + h (p_r q_i + p_i q_r)`. -/
noncomputable def biquaternionMultiplication (R : Type*) [CommRing R] :
    Biquaternions R →ₗ[R] Biquaternions R →ₗ[R] Biquaternions R :=
  LinearMap.mul R (Biquaternions R)

/-- Biquaternion squaring `q ↦ q^2 := qq = (q_r^2 - q_i^2) + h (q_r q_i + q_i q_r)`: the
coordinates of `q^2` in the basis `1, i, j, k, h, hi, hj, hk` as polynomials in the coordinates of
`q`. -/
noncomputable def biquaternionSquaring (R : Type*) [CommRing R] :
    Fin 8 → MvPolynomial (Fin 8) R :=
  diagonalPolynomial (Biquaternions.basis R) (Biquaternions.basis R)
    (LinearMap.mul R (Biquaternions R))

/-- The quaternion conjugation of the biquaternions, `q̄ := q̄_r + h q̄_i`, which negates the
coordinates on `i, j, k, hi, hj, hk`: the quaternion conjugation over `ℂ_R`. -/
noncomputable def biquaternionConjugation (R : Type*) [CommRing R] :
    Biquaternions R →ₗ[R] Biquaternions R :=
  (quaternionConjugation (ComplexNumbers R)).restrictScalars R

/-- The complex conjugation of the biquaternions, `q^⋆ := q_r - h q_i`, which negates the
coordinates on `h, hi, hj, hk`: complex conjugation applied to the four complex coordinates. -/
noncomputable def biquaternionComplexConjugation (R : Type*) [CommRing R] :
    Biquaternions R →ₗ[R] Biquaternions R :=
  Hypercomplex.quaternionMap (complexConjugation R)

/-- The total conjugation of the biquaternions, `q̄^⋆ := q̄_r - h q̄_i`, the composite of the
quaternion and the complex conjugations, which negates the coordinates on `i, j, k, h`. -/
noncomputable def biquaternionTotalConjugation (R : Type*) [CommRing R] :
    Biquaternions R →ₗ[R] Biquaternions R :=
  Hypercomplex.quaternionMap (complexConjugation R) ∘ₗ
    (quaternionConjugation (ComplexNumbers R)).restrictScalars R

/-- The biquaternion norm `N(q) := q q̄ = W^2 + X^2 + Y^2 + Z^2` for `q = W + Xi + Yj + Zk` with
complex coefficients `W = a₀ + b₀h, …, Z = a₃ + b₃h`, a complex number: its coordinates
`∑ t, (a_t^2 - b_t^2)` and `2 ∑ t, a_t b_t` in the basis `1, h` as polynomials in the coordinates
`a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃` of `q`. -/
noncomputable def biquaternionNorm (R : Type*) [CommRing R] : Fin 2 → MvPolynomial (Fin 8) R :=
  ![X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 - (X 4 ^ 2 + X 5 ^ 2 + X 6 ^ 2 + X 7 ^ 2),
    2 * (X 0 * X 4 + X 1 * X 5 + X 2 * X 6 + X 3 * X 7)]

/-- The biquaternion inverse `q⁻¹ := N(q)⁻¹ q̄ = (u - vh) q̄ / (u^2 + v^2)`, where `u + vh := N(q)`
is the complex norm, as rational functions of the coordinates `a₀, …, a₃, b₀, …, b₃` of `q` over a
field `F`: with `q̄` of coordinates `s_t a_t` and `s_t b_t` for the signs `s = (1, -1, -1, -1)`,
the coordinates of `q⁻¹` are `s_t (u a_t + v b_t) / (u^2 + v^2)` on `1, i, j, k` and
`s_t (u b_t - v a_t) / (u^2 + v^2)` on `h, hi, hj, hk`, where
`u = ∑ t, (a_t^2 - b_t^2)` and `v = 2 ∑ t, a_t b_t`. -/
noncomputable def biquaternionInverse (F : Type*) [Field F] :
    Fin 8 → StraightLine.Division.RatFun 8 F :=
  let x := StraightLine.Division.vars 8 F
  let u := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - (x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2)
  let v := 2 * (x 0 * x 4 + x 1 * x 5 + x 2 * x 6 + x 3 * x 7)
  let D := u ^ 2 + v ^ 2
  ![(u * x 0 + v * x 4) / D, -(u * x 1 + v * x 5) / D, -(u * x 2 + v * x 6) / D,
    -(u * x 3 + v * x 7) / D, (u * x 4 - v * x 0) / D, -(u * x 5 - v * x 1) / D,
    -(u * x 6 - v * x 2) / D, -(u * x 7 - v * x 3) / D]

end Catalogue
