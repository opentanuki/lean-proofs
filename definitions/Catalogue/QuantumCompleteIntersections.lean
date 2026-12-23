import Catalogue.Support.HopfQuiverLocal

/-! The quantum complete intersections and their maps: O000122 (Quantum complete intersections),
M000322 (Quantum complete intersection multiplication), M000681 (Quantum complete intersection
squaring), and M000682 (Quantum complete intersection commutator).

The algebra `K⟨x, y⟩/(x^n, y^n, yx - qxy)` has the basis `x^i y^j` with `0 ≤ i, j < n`, ordered
lexicographically by `(i, j)`, so that `x^i y^j` has the index `n i + j` (through
`finProdFinEquiv`), and the product `(x^i y^j)(x^k y^l) := q^(jk) x^(i+k) y^(j+l)`, read as `0`
when `i + k ≥ n` or `j + l ≥ n`. The structure constants satisfy the associativity equations and
`1 = x^0 y^0` is the identity, so the algebra is an associative unital `K`-algebra. The record takes
`q ≠ 0`; the definitions are given for every `q` and agree with the record when `q ≠ 0`. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module HopfQuiverLocal

/-- The structure constants of `K⟨x, y⟩/(x^n, y^n, yx - qxy)` in the basis `x^i y^j`, where
`x^i y^j` has the index `n i + j`: `(x^i y^j)(x^k y^l) := q^(jk) x^(i+k) y^(j+l)`, read as `0`
when `i + k ≥ n` or `j + l ≥ n`. -/
def QuantumCompleteIntersections.tensor (n : ℕ) (K : Type*) [Field K] (q : K) :
    Tensor (n * n) (n * n) (n * n) K :=
  numbered finProdFinEquiv.symm
    (relTensor (fun (a b c : Fin n × Fin n) => (a.1 : ℕ) + b.1 = c.1 ∧ (a.2 : ℕ) + b.2 = c.2)
      fun a b => q ^ ((a.2 : ℕ) * b.1))

/-- The quantum complete intersection `K⟨x, y⟩/(x^n, y^n, yx - qxy)` over a field `K`: the
algebra with basis `x^i y^j` for `0 ≤ i, j < n` and the product
`(x^i y^j)(x^k y^l) := q^(jk) x^(i+k) y^(j+l)`, read as `0` when `i + k ≥ n` or `j + l ≥ n`. -/
abbrev QuantumCompleteIntersections (n : ℕ) (K : Type*) [Field K] (q : K) : Type _ :=
  StructAlg K (QuantumCompleteIntersections.tensor n K q)

/-- The basis `x^i y^j` of `K⟨x, y⟩/(x^n, y^n, yx - qxy)`, ordered lexicographically by
`(i, j)`: the element with index `n i + j` is `x^i y^j`. -/
noncomputable def QuantumCompleteIntersections.basis (n : ℕ) (K : Type*) [Field K] (q : K) :
    Basis (Fin (n * n)) K (QuantumCompleteIntersections n K q) :=
  StructAlg.basis

namespace QuantumCompleteIntersections

variable {n : ℕ} {K : Type*} [Field K] {q : K}

/-- The structure constants satisfy the associativity equations. -/
theorem tensor_assoc : IsAssoc (tensor n K q) := by
  refine numbered_assoc _ (relTensor_assoc _ _
    (fun a b c c' h h' => Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    (fun a b c l => ?_) (fun a b c l m m' h1 h2 h3 h4 => ?_))
  · constructor
    · rintro ⟨m, ⟨h1, h2⟩, h3, h4⟩
      refine ⟨(⟨b.1 + c.1, by omega⟩, ⟨b.2 + c.2, by omega⟩), ⟨rfl, rfl⟩, ?_, ?_⟩ <;>
        simp only <;> omega
    · rintro ⟨m, ⟨h1, h2⟩, h3, h4⟩
      refine ⟨(⟨a.1 + b.1, by omega⟩, ⟨a.2 + b.2, by omega⟩), ⟨rfl, rfl⟩, ?_, ?_⟩ <;>
        simp only <;> omega
  · rw [← pow_add, ← pow_add, ← h1.2, ← h3.1]
    congr 1
    ring

/-- The coordinates of the identity `x^0 y^0`. -/
def one (n : ℕ) (K : Type*) [Field K] : Fin (n * n) → K :=
  fun a => if (finProdFinEquiv.symm a : Fin n × Fin n).1 = (0 : ℕ) ∧
    ((finProdFinEquiv.symm a : Fin n × Fin n).2 : ℕ) = 0 then 1 else 0

/-- The monomial `1 = x^0 y^0` is a left identity. -/
theorem one_isLeftUnit : IsLeftUnit (tensor n K q) (one n K) := by
  refine numbered_isLeftUnit
    (u := fun a : Fin n × Fin n => if (a.1 : ℕ) = 0 ∧ (a.2 : ℕ) = 0 then (1 : K) else 0)
    _ (fun b c => ?_)
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) b.1.isLt
  rw [sum_eq_single (⟨0, hn⟩, ⟨0, hn⟩) (fun a _ ha => by
    have : ¬ ((a.1 : ℕ) = 0 ∧ (a.2 : ℕ) = 0) := fun h => ha (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
    simp [this]) (by simp)]
  simp [relTensor, Prod.ext_iff, Fin.ext_iff]

/-- The monomial `1 = x^0 y^0` is a right identity. -/
theorem one_isRightUnit : IsRightUnit (tensor n K q) (one n K) := by
  refine numbered_isRightUnit
    (u := fun a : Fin n × Fin n => if (a.1 : ℕ) = 0 ∧ (a.2 : ℕ) = 0 then (1 : K) else 0)
    _ (fun b c => ?_)
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) b.1.isLt
  rw [sum_eq_single (⟨0, hn⟩, ⟨0, hn⟩) (fun a _ ha => by
    have : ¬ ((a.1 : ℕ) = 0 ∧ (a.2 : ℕ) = 0) := fun h => ha (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
    simp [this]) (by simp)]
  simp [relTensor, Prod.ext_iff, Fin.ext_iff]

end QuantumCompleteIntersections

/-- The quantum complete intersection is an associative ring with identity `x^0 y^0`. -/
noncomputable instance QuantumCompleteIntersections.instRing (n : ℕ) (K : Type*) [Field K]
    (q : K) : Ring (QuantumCompleteIntersections n K q) :=
  StructAlg.ring (show StructAlg _ _ from QuantumCompleteIntersections.one n K)
    (StructAlg.mul_of_isLeftUnit QuantumCompleteIntersections.one_isLeftUnit)
    (StructAlg.mul_of_isRightUnit QuantumCompleteIntersections.one_isRightUnit)
    (StructAlg.mul_assoc_of_isAssoc QuantumCompleteIntersections.tensor_assoc)

/-- The quantum complete intersection is an associative unital `K`-algebra. -/
noncomputable instance QuantumCompleteIntersections.instAlgebra (n : ℕ) (K : Type*) [Field K]
    (q : K) : Algebra K (QuantumCompleteIntersections n K q) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- Quantum complete intersection multiplication `(u, v) ↦ uv`, whose coordinates are
`w_ab := ∑_{i+k=a} ∑_{j+l=b} q^(jk) u_ij v_kl`. -/
noncomputable def quantumCompleteIntersectionMultiplication (n : ℕ) (K : Type*) [Field K]
    (q : K) : QuantumCompleteIntersections n K q →ₗ[K] QuantumCompleteIntersections n K q →ₗ[K]
      QuantumCompleteIntersections n K q :=
  LinearMap.mul K (QuantumCompleteIntersections n K q)

/-- Quantum complete intersection squaring `u ↦ uu`: the coordinates
`w_ab := ∑_{i+k=a} ∑_{j+l=b} q^(jk) u_ij u_kl` of the square in the basis `x^i y^j`, as
polynomials in the coordinates of `u`. -/
noncomputable def quantumCompleteIntersectionSquaring (n : ℕ) (K : Type*) [Field K] (q : K) :
    Fin (n * n) → MvPolynomial (Fin (n * n)) K :=
  diagonalPolynomial (QuantumCompleteIntersections.basis n K q)
    (QuantumCompleteIntersections.basis n K q) (LinearMap.mul K (QuantumCompleteIntersections n K q))

/-- The quantum complete intersection commutator `(u, v) ↦ uv - vu`, whose coordinates are
`w_ab := ∑_{i+k=a} ∑_{j+l=b} (q^(jk) - q^(il)) u_ij v_kl`. -/
noncomputable def quantumCompleteIntersectionCommutator (n : ℕ) (K : Type*) [Field K] (q : K) :
    QuantumCompleteIntersections n K q →ₗ[K] QuantumCompleteIntersections n K q →ₗ[K]
      QuantumCompleteIntersections n K q :=
  LinearMap.mul K (QuantumCompleteIntersections n K q) -
    (LinearMap.mul K (QuantumCompleteIntersections n K q)).flip

end Catalogue
