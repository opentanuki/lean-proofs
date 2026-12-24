import OpenTanuki.RepresentationTheory.Wigner

/-! Lean definition of the record M003409 (Wigner D-matrix of SO(3) in quaternion coordinates). -/

namespace Catalogue

open OpenTanuki OpenTanuki.RepresentationTheory MvPolynomial

/-- The Wigner D-matrix of SO(3) for degree `l` in quaternion coordinates over a field `K` of
characteristic zero, with its entries in row-major order: the matrix in the basis of real solid
harmonics of `p(v) ↦ p(R(q)ᵀ v)`, where `R(q)` is the quaternion rotation matrix of
`q = a + bi + cj + dk`, as rational polynomials in `a, b, c, d`. -/
noncomputable def so3WignerDMatrix (K : Type*) [Field K] [CharZero K] (l : ℕ) :
    Fin ((2 * l + 1) * (2 * l + 1)) → MvPolynomial (Fin 4) K :=
  fun t => MvPolynomial.map (algebraMap ℚ K) (vecOfMatrix (wignerSO3Quat l) t)

end Catalogue
