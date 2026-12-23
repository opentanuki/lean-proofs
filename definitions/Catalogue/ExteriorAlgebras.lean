import Catalogue.Support.CliffordLie

/-! The exterior algebras `Λ(R^n)` and their maps: O000126 (Exterior algebras), M000326 (Exterior
product), and M000690 (Exterior algebra squaring).

The algebra `Λ(R^n)` is given by its structure constants in the basis `e_S`,
`S ⊆ {1, …, n}`, ordered by `∑ s ∈ S, 2^(s-1)`, so that the basis element with index `a` has as
`S` the binary digits of `a`, digit `s` (from `0`) standing for the generator `e_{s+1}`. Disjoint
sets have indices without a common binary digit, and their union has the bitwise or of the indices
as index. The structure constants are those of the Clifford algebra whose generators all square to
`0` (`ExteriorAlgebras.tensor_eq`), so the product is associative with identity `e_∅`, which makes
`Λ(R^n)` an `R`-algebra. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- The structure constants of `Λ(R^n)` in the basis `e_S`: `e_S e_T := (-1)^N(S, T) e_{S ∪ T}`
when `S` and `T` are disjoint and `e_S e_T := 0` otherwise, where `N(S, T)` counts the pairs
`(s, t) ∈ S × T` with `s > t`. -/
def ExteriorAlgebras.tensor (n : ℕ) (R : Type*) [CommRing R] :
    Tensor (2 ^ n) (2 ^ n) (2 ^ n) R :=
  fun a b c =>
    if (a : ℕ) &&& (b : ℕ) = 0 ∧ (a : ℕ) ||| (b : ℕ) = c then
      (-1) ^ (univ.filter fun st : Fin n × Fin n =>
        st.2 < st.1 ∧ (a : ℕ).testBit st.1 ∧ (b : ℕ).testBit st.2).card
    else 0

/-- The exterior algebra `Λ(R^n)` of the free module `R^n` over a commutative ring `R`, with the
basis `e_S` and the product `e_S e_T := (-1)^N(S, T) e_{S ∪ T}` for disjoint `S` and `T` and
`e_S e_T := 0` otherwise. -/
abbrev ExteriorAlgebras (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  StructAlg R (ExteriorAlgebras.tensor n R)

/-- The basis `e_S` of `Λ(R^n)`, where `e_S` has the index `∑ s ∈ S, 2^(s-1)`. -/
noncomputable def ExteriorAlgebras.basis (n : ℕ) (R : Type*) [CommRing R] :
    Basis (Fin (2 ^ n)) R (ExteriorAlgebras n R) :=
  StructAlg.basis

namespace ExteriorAlgebras

variable {n : ℕ} {R : Type*} [CommRing R]

/-- On indices below `2^n`, the signed disjoint union is the product of the Clifford algebra whose
generators all square to `0`. -/
theorem entry_eq {a b : ℕ} (ha : a < 2 ^ n) (c : ℕ) :
    (if a &&& b = 0 ∧ a ||| b = c then
      (-1 : R) ^ (univ.filter fun st : Fin n × Fin n =>
        st.2 < st.1 ∧ a.testBit st.1 ∧ b.testBit st.2).card else 0) =
      if a ^^^ b = c then Blade.sign (fun _ : Fin n => (0 : R)) a b else 0 := by
  by_cases h : a &&& b = 0
  · have hbit : ∀ i, (a.testBit i && b.testBit i) = false := fun i => by
      rw [← Nat.testBit_and, h, Nat.zero_testBit]
    have hor : a ||| b = a ^^^ b := Nat.eq_of_testBit_eq fun i => by
      have := hbit i
      rw [Nat.testBit_or, Nat.testBit_xor]
      cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    have hprod : ∏ s : Fin n, (if a.testBit s ∧ b.testBit s then (0 : R) else 1) = 1 :=
      prod_eq_one fun s _ => by
        have := hbit s
        rw [ite_eq_right_iff]
        intro ⟨h1, h2⟩
        simp [h1, h2] at this
    simp only [h, hor, true_and, Blade.sign, Blade.swaps, hprod, mul_one]
  · obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h
    have hin : i < n := by
      by_contra hn
      rw [Nat.testBit_lt_two_pow (lt_of_le_of_lt Nat.and_le_left
        (lt_of_lt_of_le ha (Nat.pow_le_pow_right two_pos (Nat.le_of_not_lt hn))))] at hi
      exact Bool.false_ne_true hi
    have hprod : ∏ s : Fin n, (if a.testBit s ∧ b.testBit s then (0 : R) else 1) = 0 := by
      refine prod_eq_zero (mem_univ ⟨i, hin⟩) ?_
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      simp [hi.1, hi.2]
    simp only [h, false_and, ↓reduceIte, Blade.sign, hprod, mul_zero, ite_self]

/-- The structure constants are those of the Clifford algebra whose generators all square to
`0`. -/
theorem tensor_eq : tensor n R = Blade.tensor fun _ : Fin n => (0 : R) := by
  funext a b c
  exact entry_eq a.2 c

/-- The coordinates in the basis `e_S` are the entries. -/
@[simp] theorem basis_repr (x : ExteriorAlgebras n R) (k : Fin (2 ^ n)) :
    (basis n R).repr x k = x k := rfl

/-- The structure tensor of `Λ(R^n)` in the basis `e_S` is `tensor n R`. -/
theorem structureTensor_basis : structureTensor (basis n R) = tensor n R :=
  StructAlg.structureTensor_basis

end ExteriorAlgebras

/-- `Λ(R^n)` is an associative ring with identity `e_∅`. -/
noncomputable instance ExteriorAlgebras.instRing (n : ℕ) (R : Type*) [CommRing R] :
    Ring (ExteriorAlgebras n R) :=
  StructAlg.ring (StructAlg.basis ⟨0, Nat.two_pow_pos _⟩)
    (StructAlg.basis_mul_of_tensor fun j k => by
      rw [ExteriorAlgebras.tensor_eq]; exact Blade.tensor_zero_left _ j k)
    (StructAlg.mul_basis_of_tensor fun i k => by
      rw [ExteriorAlgebras.tensor_eq]; exact Blade.tensor_zero_right _ i k)
    (StructAlg.mul_assoc_of_tensor fun i j k l => by
      rw [ExteriorAlgebras.tensor_eq]; exact Blade.tensor_assoc _ i j k l)

/-- `Λ(R^n)` is an associative unital `R`-algebra. -/
noncomputable instance ExteriorAlgebras.instAlgebra (n : ℕ) (R : Type*) [CommRing R] :
    Algebra R (ExteriorAlgebras n R) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- The exterior product of `Λ(R^n)`, the bilinear map `(x, y) ↦ xy`, whose coordinates are
`z_U := ∑_{S ∪ T = U, S ∩ T = ∅} (-1)^N(S, T) x_S y_T`. -/
noncomputable def exteriorProduct (n : ℕ) (R : Type*) [CommRing R] :
    ExteriorAlgebras n R →ₗ[R] ExteriorAlgebras n R →ₗ[R] ExteriorAlgebras n R :=
  LinearMap.mul R (ExteriorAlgebras n R)

/-- Squaring in `Λ(R^n)`, `x ↦ x^2 := xx`: the coordinates
`z_U := ∑_{S ∪ T = U, S ∩ T = ∅} (-1)^N(S, T) x_S x_T` of `x^2` as polynomials in the coordinates
of `x`. -/
noncomputable def exteriorAlgebraSquaring (n : ℕ) (R : Type*) [CommRing R] :
    Fin (2 ^ n) → MvPolynomial (Fin (2 ^ n)) R :=
  diagonalPolynomial (ExteriorAlgebras.basis n R) (ExteriorAlgebras.basis n R)
    (LinearMap.mul R (ExteriorAlgebras n R))

end Catalogue
