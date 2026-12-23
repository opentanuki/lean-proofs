import Catalogue.Support.Combinatorial

/-! The Boolean union semilattice algebras and their maps: O000286 (Boolean union semilattice
algebras), M000536 (Multiplication of the Boolean union semilattice algebras), M000872 (Boolean
union semilattice algebra squaring), and M000911 (Boolean union semilattice algebra Fourier
transform).

A subset `S` of `{1, …, n}` is written as the binary number `∑ s ∈ S, 2^(s-1)`, so that the
union of two subsets is the bitwise or of their numbers. The algebra `F[2^[n], ∪]` is Mathlib's
`MonoidAlgebra` of the monoid of these numbers under bitwise or, with the basis `e_S` ordered by
the numbers of the subsets. -/

namespace Catalogue

open OpenTanuki Module

/-- The monoid of the subsets of `{1, …, n}` under union, with the subset `S` written as the
binary number `∑ s ∈ S, 2^(s-1)`: its elements are `0, 1, …, 2^n - 1` in increasing order, its
product is bitwise or, and its identity is the empty set `0`. -/
def BooleanUnionSemilatticeAlgebras.monoid (n : ℕ) : ListMonoid ℕ where
  elems := List.range (2 ^ n)
  mul := (· ||| ·)
  one := 0
  nodup := List.nodup_range
  one_mem := List.mem_range.mpr (Nat.two_pow_pos n)
  mul_mem := fun _ hx _ hy =>
    List.mem_range.mpr (Nat.or_lt_two_pow (List.mem_range.mp hx) (List.mem_range.mp hy))
  one_mul := fun x _ => Nat.zero_or x
  mul_one := fun x _ => Nat.or_zero x
  mul_assoc := fun x _ y _ z _ => Nat.or_assoc x y z

/-- The monoid of subsets of `{1, …, n}` has `2^n` elements. -/
theorem BooleanUnionSemilatticeAlgebras.length_elems (n : ℕ) :
    (BooleanUnionSemilatticeAlgebras.monoid n).elems.length = 2 ^ n :=
  List.length_range

/-- The Boolean union semilattice algebra `F[2^[n], ∪]` over a field `F`: the algebra with basis
`e_S` for the subsets `S` of `{1, …, n}` and product `e_S e_T := e_{S ∪ T}`. The record takes
`n ≥ 1`; the definition also accepts `n = 0`. -/
abbrev BooleanUnionSemilatticeAlgebras (n : ℕ) (F : Type*) [Field F] : Type _ :=
  MonoidAlgebra F (BooleanUnionSemilatticeAlgebras.monoid n).Carrier

/-- The basis `e_S` of `F[2^[n], ∪]`, where `e_S` has the index `∑ s ∈ S, 2^(s-1)`. -/
noncomputable def BooleanUnionSemilatticeAlgebras.basis (n : ℕ) (F : Type*) [Field F] :
    Basis (Fin (2 ^ n)) F (BooleanUnionSemilatticeAlgebras n F) :=
  (BooleanUnionSemilatticeAlgebras.monoid n).basisOfLength F
    (BooleanUnionSemilatticeAlgebras.length_elems n)

namespace BooleanUnionSemilatticeAlgebras

/-- The basis element with index `a` is the subset with number `a` in the monoid algebra. -/
theorem basis_apply (n : ℕ) (F : Type*) [Field F] (a : Fin (2 ^ n)) :
    basis n F a = MonoidAlgebra.single ⟨a, List.mem_range.mpr a.2⟩ 1 := by
  rw [basis, ListMonoid.basisOfLength_apply, ListMonoid.basis_apply]
  congr 1
  exact Subtype.ext (by rw [ListMonoid.equivFin_symm_apply]; simp [monoid]; rfl)

/-- The product of basis elements is `e_S e_T = e_{S ∪ T}`, where the number of `S ∪ T` is the
bitwise or of the numbers of `S` and `T`. -/
theorem basis_mul_basis (n : ℕ) (F : Type*) [Field F] (a b c : Fin (2 ^ n))
    (h : (a : ℕ) ||| b = c) : basis n F a * basis n F b = basis n F c := by
  refine ListMonoid.basisOfLength_mul _ F _ ?_
  simp only [monoid, List.get_eq_getElem, List.getElem_range]
  exact h

end BooleanUnionSemilatticeAlgebras

/-- Multiplication of the Boolean union semilattice algebra, the bilinear map `(x, y) ↦ xy` of
`F[2^[n], ∪]`, whose coordinates are `z_U := ∑_{S ∪ T = U} x_S y_T`. The record takes `n ≥ 1`; the
definition also accepts `n = 0`. -/
noncomputable def booleanSemilatticeMultiplication (n : ℕ) (F : Type*) [Field F] :
    BooleanUnionSemilatticeAlgebras n F →ₗ[F] BooleanUnionSemilatticeAlgebras n F →ₗ[F]
      BooleanUnionSemilatticeAlgebras n F :=
  LinearMap.mul F (BooleanUnionSemilatticeAlgebras n F)

/-- Squaring in `F[2^[n], ∪]`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis `e_S` as
polynomials in the coordinates of `x`. The record takes `n ≥ 1`; the definition also accepts
`n = 0`. -/
noncomputable def booleanSemilatticeSquaring (n : ℕ) (F : Type*) [Field F] :
    Fin (2 ^ n) → MvPolynomial (Fin (2 ^ n)) F :=
  diagonalPolynomial (BooleanUnionSemilatticeAlgebras.basis n F)
    (BooleanUnionSemilatticeAlgebras.basis n F)
    (LinearMap.mul F (BooleanUnionSemilatticeAlgebras n F))

/-- The zeta transform of `F[2^[n], ∪]`, `x ↦ x̂` with `x̂_U := ∑_{S ⊆ U} x_S`, a linear map to the
coordinate space `Fin (2^n) → F` indexed by the numbers of the subsets `U`. The subset with number
`S` lies in the one with number `U` when `S ||| U = U`. The record takes `n ≥ 1`; the definition
also accepts `n = 0`. -/
noncomputable def booleanSemilatticeFourierTransform (n : ℕ) (F : Type*) [Field F] :
    BooleanUnionSemilatticeAlgebras n F →ₗ[F] (Fin (2 ^ n) → F) :=
  (Matrix.of fun U S : Fin (2 ^ n) => if (S : ℕ) ||| U = U then (1 : F) else 0).mulVecLin ∘ₗ
    (BooleanUnionSemilatticeAlgebras.basis n F).equivFun.toLinearMap

end Catalogue
