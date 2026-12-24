import Catalogue.StrictlyUpperTriangularMatrixAlgebras
import Catalogue.Properties.Support.MatricesSemigroups

/-! The properties of the strictly upper triangular matrix algebras `N_n(R)` that the record O000102
asserts.

* `N_n(R)` is associative over every commutative ring (`isAssociative`), being a non-unital
  subalgebra of `M_n(R)`.
* A product of `k` strictly upper triangular matrices, in any bracketing, vanishes in every entry
  `(i, j)` with `j < i + k` (`product_apply_eq_zero`), so every product of `n` elements of `N_n(R)`
  is zero and `N_n(R)` is nilpotent (`isNilpotentAlgebra`).
* For `n ≥ 2`, `N_n(R)` is not unital over a nontrivial commutative ring (`not_isUnital`): an
  identity `e` would be a product of `n` copies of itself and thus zero.
* `N_n(R)` is commutative for `n ≤ 2` (`isCommutative`), since then every product of two elements
  vanishes, and not commutative for `n ≥ 3` over every nontrivial commutative ring, since
  `E_12 E_23 = E_13` and `E_23 E_12 = 0` (`not_isCommutative`). -/

namespace Catalogue

open OpenTanuki Properties

namespace StrictlyUpperTriangularMatrixAlgebras

/-- The matrix unit `E_ij` with `i < j` as an element of `N_n(R)`. -/
def unit {n : ℕ} (R : Type*) [CommRing R] (i j : Fin n) (h : i < j) :
    StrictlyUpperTriangularMatrixAlgebras n R :=
  ⟨Matrix.single i j 1, fun a b hab => Matrix.single_apply_of_ne _ _ _ _ _ (by
    rintro ⟨rfl, rfl⟩
    exact absurd h (not_lt.2 hab))⟩

/-- The underlying matrix of `unit R i j h` is `E_ij`. -/
@[simp] theorem coe_unit {n : ℕ} (R : Type*) [CommRing R] (i j : Fin n) (h : i < j) :
    (unit R i j h : Matrix (Fin n) (Fin n) R) = Matrix.single i j 1 :=
  rfl

/-- `N_n(R)` is associative. -/
theorem isAssociative (n : ℕ) (R : Type*) [CommRing R] :
    IsAssociative (StrictlyUpperTriangularMatrixAlgebras n R) :=
  isAssociative_of_semigroup _

/-- A product of `k` elements of `N_n(R)`, in any bracketing, has zero entries `(i, j)` for
`j < i + k`. -/
theorem product_apply_eq_zero {n : ℕ} {R : Type*} [CommRing R] {k : ℕ}
    {y : StrictlyUpperTriangularMatrixAlgebras n R} (hy : IsProductOf Set.univ k y) :
    ∀ i j : Fin n, (j : ℕ) < i + k → (y : Matrix (Fin n) (Fin n) R) i j = 0 := by
  induction hy with
  | single _ =>
    rename_i y _
    intro i j hij
    exact y.2 i j (Fin.le_def.2 (by omega))
  | @mul a b y z _ _ ihy ihz =>
    intro i j hij
    rw [NonUnitalSubalgebra.coe_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : (l : ℕ) < i + a
    · rw [ihy i l hl, zero_mul]
    · rw [ihz l j (by omega), mul_zero]

/-- `N_n(R)` is nilpotent: every product of `n + 1` of its elements, in any bracketing, is zero
(indeed every product of `n`). -/
theorem isNilpotentAlgebra (n : ℕ) (R : Type*) [CommRing R] :
    IsNilpotentAlgebra (StrictlyUpperTriangularMatrixAlgebras n R) :=
  ⟨n + 1, Nat.succ_pos n, fun y hy => Subtype.ext (Matrix.ext fun i j =>
    product_apply_eq_zero hy i j (by omega))⟩

/-- An element `e` with `ee = e` is a product of `k + 1` copies of itself. -/
private theorem isProductOf_of_mul_self {A : Type*} [Mul A] {e : A} (he : e * e = e) (k : ℕ) :
    IsProductOf Set.univ (k + 1) e := by
  induction k with
  | zero => exact IsProductOf.single (Set.mem_univ e)
  | succ k ih =>
    have := IsProductOf.mul (IsProductOf.single (Set.mem_univ e)) ih
    rwa [he, Nat.add_comm 1] at this

/-- `N_n(R)` is not unital for `n ≥ 2` over every nontrivial commutative ring: an identity `e`
would satisfy `e = e^n = 0`, while `E_12 ≠ 0`. -/
theorem not_isUnital {n : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬Properties.IsUnital (StrictlyUpperTriangularMatrixAlgebras n R) := by
  rintro ⟨⟨e, he⟩⟩
  have he0 : e = 0 := Subtype.ext (Matrix.ext fun i j =>
    product_apply_eq_zero (isProductOf_of_mul_self (he e).1 n) i j (by omega))
  have h := (he (unit R ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.lt_def]))).1
  rw [he0, zero_mul] at h
  exact Matrix.single_one_ne_zero (R := R) _ _ (congrArg Subtype.val h).symm

/-- `N_n(R)` is commutative for `n ≤ 2`: every product of two elements vanishes. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 2) (R : Type*) [CommRing R] :
    IsCommutative (StrictlyUpperTriangularMatrixAlgebras n R) := by
  have h2 : ∀ x y : StrictlyUpperTriangularMatrixAlgebras n R, x * y = 0 := fun x y =>
    Subtype.ext (Matrix.ext fun i j => product_apply_eq_zero
      (IsProductOf.mul (IsProductOf.single (Set.mem_univ x)) (IsProductOf.single (Set.mem_univ y)))
      i j (by omega))
  exact isCommutative_iff.2 fun x y => by rw [h2, h2]

/-- `N_n(R)` is not commutative for `n ≥ 3` over every nontrivial commutative ring: the matrix
units satisfy `E_12 E_23 = E_13` and `E_23 E_12 = 0`. -/
theorem not_isCommutative {n : ℕ} (hn : 3 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsCommutative (StrictlyUpperTriangularMatrixAlgebras n R) := by
  intro h
  have h1 := congrArg Subtype.val (isCommutative_iff.1 h
    (unit R ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.lt_def]))
    (unit R ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def])))
  simp only [NonUnitalSubalgebra.coe_mul, coe_unit] at h1
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _
    (by simp [Fin.ext_iff]), one_mul] at h1
  exact Matrix.single_one_ne_zero _ _ h1

end StrictlyUpperTriangularMatrixAlgebras

end Catalogue
