import Catalogue.ExteriorAlgebras

/-! The even exterior algebras `Λ^even(R^n)` and their maps: O000129 (Even exterior algebras),
M000329 (Even exterior product), and M000699 (Even exterior algebra squaring).

The algebra `Λ^even(R^n)` is spanned by the basis elements `e_S` of `Λ(R^n)` with `|S|` even, in
increasing order of `∑ s ∈ S, 2^(s-1)`, with the product of `Λ(R^n)`. The `k`-th of them has the
index `Blade.even n k = 2k + π(k)` in `Λ(R^n)`, where `π(k)` is the parity of the number of binary
digits of `k`; these indices are increasing, of even grade, and exhaust the indices of even grade
below `2^n` (`Blade.even_strictMono`, `Blade.parity_even`, `Blade.even_div_two_of_parity`). The
structure constants are those of the even subalgebra of the Clifford algebra whose generators
square to `0` (`EvenExteriorAlgebras.tensor_eq`), so the product is associative with identity
`e_∅`, which makes `Λ^even(R^n)` an `R`-algebra.

The record takes `n ≥ 1`. The definitions also cover `n = 0`, where the dimension `2^(n-1)` is
`1` with truncated subtraction and the algebra is `R`. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- The structure constants of `Λ^even(R^n)` in its basis `e_S` with `|S|` even, the `k`-th basis
element being `e_S` with index `Blade.even n k` in `Λ(R^n)`: `e_S e_T := (-1)^N(S, T) e_{S ∪ T}`
when `S` and `T` are disjoint and `e_S e_T := 0` otherwise. -/
def EvenExteriorAlgebras.tensor (n : ℕ) (R : Type*) [CommRing R] :
    Tensor (2 ^ (n - 1)) (2 ^ (n - 1)) (2 ^ (n - 1)) R :=
  fun a b c =>
    if Blade.even n a &&& Blade.even n b = 0 ∧ Blade.even n a ||| Blade.even n b = Blade.even n c
    then
      (-1) ^ (univ.filter fun st : Fin n × Fin n =>
        st.2 < st.1 ∧ (Blade.even n a).testBit st.1 ∧ (Blade.even n b).testBit st.2).card
    else 0

/-- The even exterior algebra `Λ^even(R^n)` over a commutative ring `R`: the span of the basis
elements `e_S` of the exterior algebra `Λ(R^n)` with `|S|` even, in increasing order of their
indices, with the product of `Λ(R^n)`. -/
abbrev EvenExteriorAlgebras (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  StructAlg R (EvenExteriorAlgebras.tensor n R)

/-- The basis `e_S`, `|S|` even, of `Λ^even(R^n)`, ordered by `∑ s ∈ S, 2^(s-1)`; the `k`-th is
`e_S` with index `Blade.even n k` in `Λ(R^n)`. -/
noncomputable def EvenExteriorAlgebras.basis (n : ℕ) (R : Type*) [CommRing R] :
    Basis (Fin (2 ^ (n - 1))) R (EvenExteriorAlgebras n R) :=
  StructAlg.basis

namespace EvenExteriorAlgebras

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The structure constants are those of `Λ(R^n)` at the basis elements of even grade. -/
theorem tensor_eq_exterior (a b c : Fin (2 ^ (n - 1))) :
    tensor n R a b c = ExteriorAlgebras.tensor n R
      (Blade.evenIndex _ a) (Blade.evenIndex _ b) (Blade.evenIndex _ c) := rfl

/-- The structure constants are those of the even subalgebra of the Clifford algebra whose
generators all square to `0`. -/
theorem tensor_eq : tensor n R = Blade.evenTensor fun _ : Fin n => (0 : R) := by
  funext a b c
  exact ExteriorAlgebras.entry_eq (Blade.even_lt a.2) _

/-- The coordinates in the basis are the entries. -/
@[simp] theorem basis_repr (x : EvenExteriorAlgebras n R) (k : Fin (2 ^ (n - 1))) :
    (basis n R).repr x k = x k := rfl

end EvenExteriorAlgebras

/-- `Λ^even(R^n)` is an associative ring with identity `e_∅`. -/
noncomputable instance EvenExteriorAlgebras.instRing (n : ℕ) (R : Type*) [CommRing R] :
    Ring (EvenExteriorAlgebras n R) :=
  StructAlg.ring (StructAlg.basis ⟨0, Nat.two_pow_pos _⟩)
    (StructAlg.basis_mul_of_tensor fun j k => by
      rw [EvenExteriorAlgebras.tensor_eq]; exact Blade.evenTensor_zero_left _ j k)
    (StructAlg.mul_basis_of_tensor fun i k => by
      rw [EvenExteriorAlgebras.tensor_eq]; exact Blade.evenTensor_zero_right _ i k)
    (StructAlg.mul_assoc_of_tensor fun i j k l => by
      rw [EvenExteriorAlgebras.tensor_eq]; exact Blade.evenTensor_assoc _ i j k l)

/-- `Λ^even(R^n)` is an associative unital `R`-algebra. -/
noncomputable instance EvenExteriorAlgebras.instAlgebra (n : ℕ) (R : Type*) [CommRing R] :
    Algebra R (EvenExteriorAlgebras n R) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- The product of `Λ^even(R^n)`, the bilinear map `(x, y) ↦ xy`, whose coordinates are
`z_U := ∑_{S ∪ T = U, S ∩ T = ∅} (-1)^N(S, T) x_S y_T` for the subsets `U` of even size. -/
noncomputable def evenExteriorProduct (n : ℕ) (R : Type*) [CommRing R] :
    EvenExteriorAlgebras n R →ₗ[R] EvenExteriorAlgebras n R →ₗ[R] EvenExteriorAlgebras n R :=
  LinearMap.mul R (EvenExteriorAlgebras n R)

/-- Squaring in `Λ^even(R^n)`, `x ↦ x^2 := xx`: the coordinates
`z_U := ∑_{S ∪ T = U, S ∩ T = ∅} (-1)^N(S, T) x_S x_T` of `x^2` as polynomials in the coordinates
of `x`. -/
noncomputable def evenExteriorAlgebraSquaring (n : ℕ) (R : Type*) [CommRing R] :
    Fin (2 ^ (n - 1)) → MvPolynomial (Fin (2 ^ (n - 1))) R :=
  diagonalPolynomial (EvenExteriorAlgebras.basis n R) (EvenExteriorAlgebras.basis n R)
    (LinearMap.mul R (EvenExteriorAlgebras n R))

end Catalogue
