import Catalogue.CayleyDicksonLoops

/-! The Cayley-Dickson loop algebras and their maps: O000008 (Cayley-Dickson loop algebras),
M000014 (Cayley-Dickson loop algebra multiplication), M000612 (Cayley-Dickson loop algebra
squaring), M000613 (Cayley-Dickson loop algebra commutator), and M000614 (Cayley-Dickson loop
algebra associator).

The loop algebra `R[Q_n]` of the Cayley-Dickson loop `Q_n` is the free `R`-module with one basis
element `[q]` for each element `q` of `Q_n`, and `[q][r] := [qr]`. The basis is ordered
`[e_0], …, [e_{2^n - 1}], [-e_0], …, [-e_{2^n - 1}]`, the numbering
`CayleyDicksonLoops.indexEquiv`, in which `[ε e_i]` has the index `i` for `ε = 1` and `2^n + i` for
`ε = -1`. The algebra is given by its structure constants in this basis, and
`basis_mul_basis` says that basis elements multiply as the loop does. The basis element `[e_0]`
is the identity. The algebra is not associative for `n ≥ 3` over a nonzero ring, so it has no
`Ring` instance. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The structure constants of `R[Q_n]` in the basis `[q_0], …, [q_{2^(n+1) - 1}]`, where `q_a`
is the element of `Q_n` with number `a`: `T a b c := 1` if `q_a q_b = q_c`, and `0` otherwise. -/
def CayleyDicksonLoopAlgebras.tensor (n : ℕ) (R : Type*) [CommRing R] :
    Tensor (2 ^ (n + 1)) (2 ^ (n + 1)) (2 ^ (n + 1)) R :=
  fun a b c => if CayleyDicksonLoops.ofIndex a * CayleyDicksonLoops.ofIndex b =
    CayleyDicksonLoops.ofIndex c then 1 else 0

/-- The loop algebra `R[Q_n]` of the Cayley-Dickson loop `Q_n` over a commutative ring `R`: the
free `R`-module with basis `[q]` for `q ∈ Q_n`, with the product `[q][r] := [qr]` extended
bilinearly. -/
abbrev CayleyDicksonLoopAlgebras (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  StructAlg R (CayleyDicksonLoopAlgebras.tensor n R)

/-- The basis `[e_0], …, [e_{2^n - 1}], [-e_0], …, [-e_{2^n - 1}]` of `R[Q_n]`: the element with
index `a` is `[q_a]` for `q_a := CayleyDicksonLoops.ofIndex a`. -/
noncomputable def CayleyDicksonLoopAlgebras.basis (n : ℕ) (R : Type*) [CommRing R] :
    Basis (Fin (2 ^ (n + 1))) R (CayleyDicksonLoopAlgebras n R) :=
  StructAlg.basis

namespace CayleyDicksonLoopAlgebras

open CayleyDicksonLoops

/-- Basis elements multiply as the loop does: `[q][r] = [qr]`. -/
theorem basis_mul_basis (n : ℕ) {R : Type*} [CommRing R] (q r : CayleyDicksonLoops n) :
    basis n R (toIndex q) * basis n R (toIndex r) = basis n R (toIndex (q * r)) := by
  refine StructAlg.ext fun k => ?_
  rw [basis, StructAlg.basis_mul_basis_apply, StructAlg.basis_apply, tensor, ofIndex_toIndex,
    ofIndex_toIndex]
  congr 1
  exact propext ⟨fun h => by rw [h, toIndex_ofIndex], fun h => by rw [← h, ofIndex_toIndex]⟩

private theorem ofIndex_zero (n : ℕ) :
    ofIndex (⟨0, Nat.two_pow_pos (n + 1)⟩ : Fin (2 ^ (n + 1))) = 1 := by
  simp [ofIndex]
  rfl

/-- The basis element `[e_0]` is a left identity. -/
theorem basis_zero_mul (n : ℕ) {R : Type*} [CommRing R] (x : CayleyDicksonLoopAlgebras n R) :
    basis n R ⟨0, Nat.two_pow_pos (n + 1)⟩ * x = x :=
  StructAlg.basis_mul_of_tensor (fun j k => by
    rw [tensor, ofIndex_zero, one_mul]
    exact if_congr ⟨fun h => (indexEquiv n).symm.injective h, fun h => h ▸ rfl⟩ rfl rfl) x

/-- The basis element `[e_0]` is a right identity. -/
theorem mul_basis_zero (n : ℕ) {R : Type*} [CommRing R] (x : CayleyDicksonLoopAlgebras n R) :
    x * basis n R ⟨0, Nat.two_pow_pos (n + 1)⟩ = x :=
  StructAlg.mul_basis_of_tensor (fun i k => by
    rw [tensor, ofIndex_zero, mul_one]
    exact if_congr ⟨fun h => (indexEquiv n).symm.injective h, fun h => h ▸ rfl⟩ rfl rfl) x

end CayleyDicksonLoopAlgebras

/-- Multiplication in the Cayley-Dickson loop algebra, the bilinear map `(x, y) ↦ xy` of
`R[Q_n]`. -/
noncomputable def cayleyDicksonLoopAlgebraMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    CayleyDicksonLoopAlgebras n R →ₗ[R] CayleyDicksonLoopAlgebras n R →ₗ[R]
      CayleyDicksonLoopAlgebras n R :=
  LinearMap.mul R (CayleyDicksonLoopAlgebras n R)

/-- Squaring in the Cayley-Dickson loop algebra, `x ↦ xx`: the coordinates of `xx` in the basis
of `R[Q_n]` as polynomials in the coordinates of `x`. -/
noncomputable def cayleyDicksonLoopAlgebraSquaring (n : ℕ) (R : Type*) [CommRing R] :
    Fin (2 ^ (n + 1)) → MvPolynomial (Fin (2 ^ (n + 1))) R :=
  diagonalPolynomial (CayleyDicksonLoopAlgebras.basis n R) (CayleyDicksonLoopAlgebras.basis n R)
    (LinearMap.mul R (CayleyDicksonLoopAlgebras n R))

/-- The commutator of the Cayley-Dickson loop algebra, the bilinear map `(x, y) ↦ xy - yx` of
`R[Q_n]`. -/
noncomputable def cayleyDicksonLoopAlgebraCommutator (n : ℕ) (R : Type*) [CommRing R] :
    CayleyDicksonLoopAlgebras n R →ₗ[R] CayleyDicksonLoopAlgebras n R →ₗ[R]
      CayleyDicksonLoopAlgebras n R :=
  LinearMap.mul R (CayleyDicksonLoopAlgebras n R) -
    (LinearMap.mul R (CayleyDicksonLoopAlgebras n R)).flip

/-- The associator of the Cayley-Dickson loop algebra, the trilinear map
`(x, y, z) ↦ (xy)z - x(yz)` of `R[Q_n]`. -/
noncomputable def cayleyDicksonLoopAlgebraAssociator (n : ℕ) (R : Type*) [CommRing R] :
    CayleyDicksonLoopAlgebras n R →ₗ[R] CayleyDicksonLoopAlgebras n R →ₗ[R]
      CayleyDicksonLoopAlgebras n R →ₗ[R] CayleyDicksonLoopAlgebras n R :=
  Hypercomplex.associatorMap R (CayleyDicksonLoopAlgebras n R)

end Catalogue
