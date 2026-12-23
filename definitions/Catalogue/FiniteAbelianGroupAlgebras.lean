import Catalogue.Support.GroupsTransforms

/-! The group algebras of the finite abelian groups and their maps: O000356 (Group algebras of
finite abelian groups), M001261 (Multidimensional cyclic convolution), and M001262
(Multidimensional discrete Fourier transform).

The group `A = ℤ_{n_1} × ⋯ × ℤ_{n_d}` is the group of index vectors
`(i : Fin d) → Fin (n i)` under coordinatewise addition modulo `n_i`, written multiplicatively,
for sizes `n_i ≥ 1` (the instances `NeZero (n i)`), and `R[A]` is Mathlib's `MonoidAlgebra`. Its
basis `e_a` is ordered lexicographically in the index vectors `a`, and the values `x̂_b` of the
Fourier transform are listed in the same order of `b`. The number of entries `N = n_1 ⋯ n_d` of the
record is `∏ i, n i`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[ℤ_{n_1} × ⋯ × ℤ_{n_d}]` over a commutative ring `R`: the free `R`-module
with basis `e_a` for the index vectors `a` with `0 ≤ a_i < n_i` and product `e_a e_b := e_{a+b}`. -/
abbrev FiniteAbelianGroupAlgebras (d : ℕ) (n : Fin d → ℕ) [∀ i, NeZero (n i)] (R : Type*)
    [CommRing R] : Type _ :=
  MonoidAlgebra R (Multiplicative ((i : Fin d) → Fin (n i)))

/-- The numbering of the index vectors `a` in lexicographic order. -/
def FiniteAbelianGroupAlgebras.index (d : ℕ) (n : Fin d → ℕ) :
    ((i : Fin d) → Fin (n i)) ≃ Fin (∏ i, n i) :=
  lexPiEquiv d n

/-- The basis `e_a` of `R[A]`, with the index vectors `a` in lexicographic order. -/
noncomputable def FiniteAbelianGroupAlgebras.basis (d : ℕ) (n : Fin d → ℕ) [∀ i, NeZero (n i)]
    (R : Type*) [CommRing R] : Basis (Fin (∏ i, n i)) R (FiniteAbelianGroupAlgebras d n R) :=
  (MonoidAlgebra.basis _ R).reindex
    (Multiplicative.toAdd.trans (FiniteAbelianGroupAlgebras.index d n))

/-- The basis element of index `t` is `e_a` for the index vector `a` with number `t`. -/
theorem FiniteAbelianGroupAlgebras.basis_apply (d : ℕ) (n : Fin d → ℕ) [∀ i, NeZero (n i)]
    (R : Type*) [CommRing R] (t : Fin (∏ i, n i)) :
    FiniteAbelianGroupAlgebras.basis d n R t =
      MonoidAlgebra.single (Multiplicative.ofAdd ((FiniteAbelianGroupAlgebras.index d n).symm t)) 1 := by
  simp [FiniteAbelianGroupAlgebras.basis]

/-- Multidimensional cyclic convolution, the multiplication `(x, y) ↦ xy` of `R[A]`, whose
coordinates are `z_c := ∑ a, x_a y_{c - a}` with differences taken modulo `n_1, …, n_d`. -/
noncomputable def multidimensionalCyclicConvolution (d : ℕ) (n : Fin d → ℕ) [∀ i, NeZero (n i)]
    (R : Type*) [CommRing R] :
    FiniteAbelianGroupAlgebras d n R →ₗ[R] FiniteAbelianGroupAlgebras d n R →ₗ[R]
      FiniteAbelianGroupAlgebras d n R :=
  LinearMap.mul R (FiniteAbelianGroupAlgebras d n R)

/-- The multidimensional discrete Fourier transform for principal `n_i`-th roots of unity `ω_i`:
`x ↦ x̂` with `x̂_b := ∑ a, ω_1^{a_1 b_1} ⋯ ω_d^{a_d b_d} x_a`, the values listed in the
lexicographic order of `b`. -/
noncomputable def multidimensionalDiscreteFourierTransform (d : ℕ) (n : Fin d → ℕ)
    [∀ i, NeZero (n i)] (R : Type*) [CommRing R] (ω : Fin d → R)
    (_hω : ∀ i, IsPrincipalRoot (ω i) (n i)) :
    FiniteAbelianGroupAlgebras d n R →ₗ[R] (Fin (∏ i, n i) → R) :=
  (Matrix.of fun o t : Fin (∏ i, n i) => ∏ i, ω i ^
      (((FiniteAbelianGroupAlgebras.index d n).symm t i : ℕ) *
        ((FiniteAbelianGroupAlgebras.index d n).symm o i : ℕ))).mulVecLin ∘ₗ
    (FiniteAbelianGroupAlgebras.basis d n R).equivFun.toLinearMap

end Catalogue
