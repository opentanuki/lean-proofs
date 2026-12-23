import Catalogue.Quaternions

/-! The quaternionic inner product: M000037 (Quaternionic inner product).

An `n`-tuple `(p_1, …, p_n)` of quaternions over a commutative ring `R` is given by its `4n`
coordinates, those of `p_1` in the basis `1, i, j, k` first, so that the coordinate with index
`4m + t` is coordinate `t` of `p_{m+1}`. The inner product `z := ∑_m p̄_m q_m` is a quaternion. The
record asks for `n ≥ 1`; for `n = 0` the definition is the zero map. -/

namespace Catalogue

open OpenTanuki Module

/-- The quaternion `p_{m+1}` of an `n`-tuple of quaternions given by its coordinates
`p : Fin (4n) → R`, the one with the coordinates `p (4m), …, p (4m + 3)` in `1, i, j, k`. -/
def QuaternionicInnerProduct.component (n : ℕ) (R : Type*) [CommRing R] (m : Fin n) :
    (Fin (4 * n) → R) →ₗ[R] Quaternions R :=
  (QuaternionAlgebra.linearEquivTuple (-1 : R) 0 (-1)).symm.toLinearMap ∘ₗ
    LinearMap.funLeft R R fun t : Fin 4 => finCongr (Nat.mul_comm n 4) (finProdFinEquiv (m, t))

/-- The quaternionic inner product `z := ∑_{m=1}^{n} p̄_m q_m` of two `n`-tuples of quaternions,
each given by its `4n` coordinates in the basis `1, i, j, k`, the quaternions in order. The record
asks for `n ≥ 1`, where the two agree; the definition also accepts `n = 0`, where it is the zero
map. -/
noncomputable def quaternionicInnerProduct (n : ℕ) (R : Type*) [CommRing R] :
    (Fin (4 * n) → R) →ₗ[R] (Fin (4 * n) → R) →ₗ[R] Quaternions R :=
  ∑ m : Fin n, (LinearMap.mul R (Quaternions R)).compl₁₂
    (quaternionConjugation R ∘ₗ QuaternionicInnerProduct.component n R m)
    (QuaternionicInnerProduct.component n R m)

end Catalogue
