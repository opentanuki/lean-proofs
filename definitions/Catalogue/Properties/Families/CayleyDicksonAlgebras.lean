import Catalogue.CayleyDicksonLoops
import Catalogue.Properties.CayleyDicksonAlgebras
import Catalogue.Properties.Transfer

/-! Properties shared by the Cayley-Dickson algebras `A_n` beyond those of the record O000006,
which the records of the quaternions, the octonions, the sedenions, the trigintaduonions, and the
complex numbers use.

* In a commutative ring in which `2 = 0`, every sign `s_n(i, j)` is `1`, so that
  `e_i e_j = e_{i ⊕ j}` and `A_n` is commutative and associative for every `n`
  (`isCommutative_of_two_eq_zero`, `isAssociative_of_two_eq_zero`).
* Every element satisfies `x x = 2 x_0 x - N(x) e_0` with `N(x) := ∑ i, x_i^2` (`mul_self_eq`),
  so `A_n` is power-associative for every `n` (`isPowerAssociative`).
* The signs of `A_5` satisfy the equations of the flexible law on basis elements, checked by
  evaluation, so `A_5` is flexible, and so is every `A_n` with `n ≤ 5`, a subalgebra of `A_5`
  (`isFlexible`). -/

namespace Catalogue

open OpenTanuki Finset Properties

namespace CayleyDicksonAlgebras

/-! ### Characteristic 2 -/

/-- In a commutative ring in which `2 = 0`, every sign `s_n(i, j)` is `1`. -/
theorem cdSign_cast_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (n i j : ℕ) :
    (cdSign n i j : R) = 1 := by
  rcases cdSign_eq_one_or n i j with h | h
  · rw [h, Int.cast_one]
  · rw [h, Int.cast_neg, Int.cast_one]
    linear_combination -h2

/-- In a commutative ring in which `2 = 0`, the basis elements multiply as `e_i e_j = e_{i ⊕ j}`. -/
theorem basis_mul_basis_of_two_eq_zero {n : ℕ} {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (i j : Fin (2 ^ n)) :
    basis n R i * basis n R j = basis n R ⟨(i : ℕ) ^^^ (j : ℕ), Nat.xor_lt_two_pow i.2 j.2⟩ := by
  rw [basis_mul_basis, cdSign_cast_of_two_eq_zero h2, one_smul]

/-- Over a commutative ring in which `2 = 0`, `A_n` is commutative for every `n`. -/
theorem isCommutative_of_two_eq_zero (n : ℕ) {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    Properties.IsCommutative (CayleyDicksonAlgebras n R) :=
  isCommutative_of_basis (basis n R) fun i j => by
    rw [basis_mul_basis_of_two_eq_zero h2, basis_mul_basis_of_two_eq_zero h2]
    exact congrArg (basis n R) (Fin.ext (Nat.xor_comm _ _))

/-- Over a commutative ring in which `2 = 0`, `A_n` is associative for every `n`. -/
theorem isAssociative_of_two_eq_zero (n : ℕ) {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    Properties.IsAssociative (CayleyDicksonAlgebras n R) :=
  isAssociative_of_basis (basis n R) fun i j k => by
    rw [basis_mul_basis_of_two_eq_zero h2, basis_mul_basis_of_two_eq_zero h2,
      basis_mul_basis_of_two_eq_zero h2, basis_mul_basis_of_two_eq_zero h2]
    exact congrArg (basis n R) (Fin.ext (Nat.xor_assoc _ _ _))

/-! ### Power-associativity -/

/-- The conjugate is `x̄ = 2x_0 e_0 - x`. -/
theorem conjugation_eq_sub {n : ℕ} {R : Type*} [CommRing R] (x : CayleyDicksonAlgebras n R) :
    cayleyDicksonConjugation n R x =
      (2 * x ⟨0, Nat.two_pow_pos n⟩) • basis n R ⟨0, Nat.two_pow_pos n⟩ - x := by
  refine StructAlg.ext fun k => ?_
  rw [conjugation_apply, StructAlg.sub_apply, StructAlg.smul_apply, basis_apply]
  by_cases hk : (k : ℕ) = 0
  · have h0 : (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) = k := Fin.ext hk.symm
    rw [ite_eq_left hk, ite_eq_left h0, ← h0]
    ring
  · have h0 : (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) ≠ k := fun h => hk (by rw [← h])
    rw [ite_eq_right hk, ite_eq_right h0]
    ring

/-- Every element of `A_n` satisfies `x x = 2x_0 x - N(x) e_0` with `N(x) := ∑ i, x_i^2`. -/
theorem mul_self_eq {n : ℕ} {R : Type*} [CommRing R] (x : CayleyDicksonAlgebras n R) :
    x * x = (2 * x ⟨0, Nat.two_pow_pos n⟩) • x -
      (∑ i, x i ^ 2) • basis n R ⟨0, Nat.two_pow_pos n⟩ := by
  have h := mul_conjugation n x
  rw [conjugation_eq_sub, mul_sub, mul_smul_comm, mul_basis_zero] at h
  rw [← h]
  abel

/-- `A_n` is power-associative for every `n`, over every commutative ring. -/
theorem isPowerAssociative (n : ℕ) (R : Type*) [CommRing R] :
    Properties.IsPowerAssociative (CayleyDicksonAlgebras n R) :=
  isPowerAssociative_of_mul_self_eq (R := R) (basis n R ⟨0, Nat.two_pow_pos n⟩)
    (fun x => ⟨basis_zero_mul n x, mul_basis_zero n x⟩)
    (fun x => ⟨2 * x ⟨0, Nat.two_pow_pos n⟩, -∑ i, x i ^ 2, by rw [mul_self_eq, neg_smul,
      sub_eq_add_neg]⟩)

/-! ### Flexibility -/

/-- `(e_i e_j) e_k = s_n(i, j) s_n(i ⊕ j, k) e_l` for `l = i ⊕ j ⊕ k`. -/
private theorem triple_left {n : ℕ} {R : Type*} [CommRing R] (i j k l : Fin (2 ^ n))
    (h : (i : ℕ) ^^^ (j : ℕ) ^^^ (k : ℕ) = l) :
    basis n R i * basis n R j * basis n R k =
      ((cdSign n i j * cdSign n ((i : ℕ) ^^^ (j : ℕ)) k : ℤ) : R) • basis n R l := by
  rw [basis_mul_basis_eq (i := i) (j := j) (k := ⟨_, Nat.xor_lt_two_pow i.2 j.2⟩) rfl,
    smul_mul_assoc, basis_mul_basis_eq (i := ⟨_, Nat.xor_lt_two_pow i.2 j.2⟩) (j := k) (k := l) h,
    smul_smul, Int.cast_mul]

/-- `e_i (e_j e_k) = s_n(j, k) s_n(i, j ⊕ k) e_l` for `l = i ⊕ j ⊕ k`. -/
private theorem triple_right {n : ℕ} {R : Type*} [CommRing R] (i j k l : Fin (2 ^ n))
    (h : (i : ℕ) ^^^ (j : ℕ) ^^^ (k : ℕ) = l) :
    basis n R i * (basis n R j * basis n R k) =
      ((cdSign n j k * cdSign n i ((j : ℕ) ^^^ (k : ℕ)) : ℤ) : R) • basis n R l := by
  rw [basis_mul_basis_eq (i := j) (j := k) (k := ⟨_, Nat.xor_lt_two_pow j.2 k.2⟩) rfl,
    mul_smul_comm, basis_mul_basis_eq (i := i) (j := ⟨_, Nat.xor_lt_two_pow j.2 k.2⟩) (k := l)
      (by rw [← h, Nat.xor_assoc]), smul_smul, Int.cast_mul]

/-- The index `i ⊕ j ⊕ k`. -/
private def xorThree {n : ℕ} (i j k : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨(i : ℕ) ^^^ (j : ℕ) ^^^ (k : ℕ), Nat.xor_lt_two_pow (Nat.xor_lt_two_pow i.2 j.2) k.2⟩

/-- Reversing the order of three indices leaves `i ⊕ j ⊕ k` unchanged. -/
private theorem xor_rev (a b c : ℕ) : c ^^^ b ^^^ a = a ^^^ b ^^^ c := by
  rw [Nat.xor_comm c b, Nat.xor_assoc, Nat.xor_comm c a, ← Nat.xor_assoc, Nat.xor_comm b a]

/-- The signs of `A_5` satisfy `s(i, j) s(i ⊕ j, i) = s(j, i) s(i, j ⊕ i)`, the flexible law
`(e_i e_j) e_i = e_i (e_j e_i)` on basis elements, checked by evaluation. -/
private theorem signs_flexible_diag : ∀ i j : Fin (2 ^ 5),
    cdSign 5 i j * cdSign 5 ((i : ℕ) ^^^ (j : ℕ)) i =
      cdSign 5 j i * cdSign 5 i ((j : ℕ) ^^^ (i : ℕ)) := by
  decide +kernel

/-- The signs of `A_5` satisfy the linearized flexible law
`(e_i e_j) e_k + (e_k e_j) e_i = e_i (e_j e_k) + e_k (e_j e_i)` on basis elements, checked by
evaluation. -/
private theorem signs_flexible_off : ∀ i j k : Fin (2 ^ 5),
    cdSign 5 i j * cdSign 5 ((i : ℕ) ^^^ (j : ℕ)) k +
        cdSign 5 k j * cdSign 5 ((k : ℕ) ^^^ (j : ℕ)) i =
      cdSign 5 j k * cdSign 5 i ((j : ℕ) ^^^ (k : ℕ)) +
        cdSign 5 j i * cdSign 5 k ((j : ℕ) ^^^ (i : ℕ)) := by
  decide +kernel

/-- The trigintaduonions `A_5` are flexible. -/
private theorem isFlexible_five (R : Type*) [CommRing R] :
    Properties.IsFlexible (CayleyDicksonAlgebras 5 R) := by
  refine isFlexible_of_basis (basis 5 R) (fun i j => ?_) (fun i j k => ?_)
  · rw [triple_left i j i (xorThree i j i) rfl, triple_right i j i (xorThree i j i) rfl,
      signs_flexible_diag i j]
  · rw [triple_left i j k (xorThree i j k) rfl, triple_left k j i (xorThree i j k) (xor_rev _ _ _),
      triple_right i j k (xorThree i j k) rfl, triple_right k j i (xorThree i j k) (xor_rev _ _ _),
      ← add_smul, ← add_smul, ← Int.cast_add, ← Int.cast_add, signs_flexible_off i j k]

/-- `A_n` is flexible for `n ≤ 5`, over every commutative ring. -/
theorem isFlexible {n : ℕ} (hn : n ≤ 5) (R : Type*) [CommRing R] :
    Properties.IsFlexible (CayleyDicksonAlgebras n R) :=
  (isFlexible_five R).of_injective (inclusion_injective_mul hn R).1
    (inclusion_injective_mul hn R).2

end CayleyDicksonAlgebras

end Catalogue
