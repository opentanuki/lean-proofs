import Catalogue.Basic

/-! The centralizer algebras of primary matrices and their maps: O000107 (Centralizer algebras of
primary matrices), M000306 (Multiplication in centralizer algebras of primary matrices), M000657
(Squaring), and M000658 (Commutator).

The algebra is given by its structure constants in the basis `y^a φ^k_ij` of the record, through the
list `PrimaryMatrixCentralizerAlgebras.indices` of the quadruples `(a, i, j, k)` with `a < d`,
`i, j < r` and `max(0, λ_i - λ_j) ≤ k < λ_i`, ordered by `a`, then by `i`, then by `j`, and then
by `k` (counting `i`, `j`, and `k` from `0`); `length_indices` counts them,
`d ∑_{i,j} min(λ_i, λ_j)`. The product is
`(y^a φ^k_ij)(y^b φ^l_st) := δ_js y^{a+b} φ^{k+l}_it`, with `y^{a+b}` reduced modulo `g` and
`φ^m_it := 0` for `m ≥ λ_i`, which needs no extra condition since no basis element has such an
index. The record asks `g` to be monic, irreducible, and separable of degree `d`, and the
exponents `λ_1 ≥ ⋯ ≥ λ_r ≥ 1` to decrease; the definitions take `g`, `d`, and the exponents as
parameters without these conditions and agree with the record under them. The record says that the
algebra is associative and unital; the ring structure is missing here, since the associativity of
these structure constants, which combines the reduction modulo `g` with the composition of the maps
`φ`, is not proved. -/

namespace Catalogue

open OpenTanuki Finset Module Polynomial

/-- The indices `(a, i, j, k)` of the basis elements `y^a φ^k_ij` in their order: first by `a`, then
by `i`, then by `j`, and then by `k`, with `max(0, λ_i - λ_j) ≤ k < λ_i`. -/
def PrimaryMatrixCentralizerAlgebras.indices (d r : ℕ) (parts : Fin r → ℕ) :
    List (Fin d × Fin r × Fin r × ℕ) :=
  (List.finRange d).flatMap fun a => (List.finRange r).flatMap fun i =>
    (List.finRange r).flatMap fun j =>
      (List.range' (parts i - parts j) (min (parts i) (parts j))).map fun k => (a, i, j, k)

/-- The algebra has dimension `d ∑_{i,j} min(λ_i, λ_j)`. -/
theorem PrimaryMatrixCentralizerAlgebras.length_indices (d r : ℕ) (parts : Fin r → ℕ) :
    (indices d r parts).length = d * ∑ i, ∑ j, min (parts i) (parts j) := by
  simp only [indices, List.length_flatMap, List.length_map, List.length_range']
  simp only [← List.ofFn_id, List.map_ofFn, List.sum_ofFn, Function.comp_def, id]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The structure constants `(y^a φ^k_ij)(y^b φ^l_st) := δ_js y^{a+b} φ^{k+l}_it`, with `y^{a+b}`
reduced modulo `g`: the coefficient of `y^c φ^m_ut` is that of `y^c` in `y^{a+b} mod g` when
`j = s`, `u = i`, and `m = k + l`, and zero otherwise. -/
noncomputable def PrimaryMatrixCentralizerAlgebras.tensor (K : Type*) [Field K] (g : K[X])
    (d r : ℕ) (parts : Fin r → ℕ) :
    Tensor (indices d r parts).length (indices d r parts).length (indices d r parts).length K :=
  fun x y z =>
    let p := (indices d r parts).get x
    let q := (indices d r parts).get y
    let o := (indices d r parts).get z
    if p.2.2.1 = q.2.1 ∧ o.2.1 = p.2.1 ∧ o.2.2.1 = q.2.2.1 ∧ o.2.2.2 = p.2.2.2 + q.2.2.2 then
      ((X ^ ((p.1 : ℕ) + q.1)) %ₘ g).coeff o.1
    else 0

/-- The centralizer algebra `C(X) ≅ End_{L[t]}(⊕_i L[t]/(t^{λ_i}))` over the field `K`, with
`L := K[y]/(g)`, given by its structure constants in the basis `y^a φ^k_ij`. -/
abbrev PrimaryMatrixCentralizerAlgebras (K : Type*) [Field K] (g : K[X]) (d r : ℕ)
    (parts : Fin r → ℕ) : Type _ :=
  StructAlg K (PrimaryMatrixCentralizerAlgebras.tensor K g d r parts)

/-- The basis `y^a φ^k_ij` of the centralizer algebra, in the order of
`PrimaryMatrixCentralizerAlgebras.indices`, indexed by its dimension `d ∑_{i,j} min(λ_i, λ_j)`. -/
noncomputable def PrimaryMatrixCentralizerAlgebras.basis (K : Type*) [Field K] (g : K[X])
    (d r : ℕ) (parts : Fin r → ℕ) :
    Basis (Fin (d * ∑ i, ∑ j, min (parts i) (parts j))) K
      (PrimaryMatrixCentralizerAlgebras K g d r parts) :=
  StructAlg.basis.reindex (finCongr (length_indices d r parts))

/-- Multiplication in the centralizer algebra, the composition `(x, y) ↦ x ∘ y`. -/
noncomputable def primaryMatrixCentralizerMultiplication (K : Type*) [Field K] (g : K[X])
    (d r : ℕ) (parts : Fin r → ℕ) :
    PrimaryMatrixCentralizerAlgebras K g d r parts →ₗ[K]
      PrimaryMatrixCentralizerAlgebras K g d r parts →ₗ[K]
        PrimaryMatrixCentralizerAlgebras K g d r parts :=
  LinearMap.mul K (PrimaryMatrixCentralizerAlgebras K g d r parts)

/-- Squaring `x ↦ x ∘ x` in the centralizer algebra: the coordinates of the square in the basis
`y^a φ^k_ij` as polynomials in the coordinates of `x`. -/
noncomputable def primaryMatrixCentralizerSquaring (K : Type*) [Field K] (g : K[X]) (d r : ℕ)
    (parts : Fin r → ℕ) :
    Fin (d * ∑ i, ∑ j, min (parts i) (parts j)) →
      MvPolynomial (Fin (d * ∑ i, ∑ j, min (parts i) (parts j))) K :=
  diagonalPolynomial (PrimaryMatrixCentralizerAlgebras.basis K g d r parts)
    (PrimaryMatrixCentralizerAlgebras.basis K g d r parts)
    (LinearMap.mul K (PrimaryMatrixCentralizerAlgebras K g d r parts))

/-- The commutator `x ∘ y - y ∘ x` in the centralizer algebra. -/
noncomputable def primaryMatrixCentralizerCommutator (K : Type*) [Field K] (g : K[X])
    (d r : ℕ) (parts : Fin r → ℕ) :
    PrimaryMatrixCentralizerAlgebras K g d r parts →ₗ[K]
      PrimaryMatrixCentralizerAlgebras K g d r parts →ₗ[K]
        PrimaryMatrixCentralizerAlgebras K g d r parts :=
  LinearMap.mk₂ K (fun x y => x * y - y * x)
    (fun x x' y => by simp only [add_mul, mul_add]; abel)
    (fun c x y => by simp only [smul_mul_assoc, mul_smul_comm, smul_sub])
    (fun x y y' => by simp only [add_mul, mul_add]; abel)
    (fun c x y => by simp only [smul_mul_assoc, mul_smul_comm, smul_sub])

end Catalogue
