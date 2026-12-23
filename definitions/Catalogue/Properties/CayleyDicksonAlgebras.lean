import Catalogue.CayleyDicksonAlgebras
import Catalogue.Properties.Lemmas

/-! The properties of the Cayley-Dickson algebras `A_n` that the record O000006 asserts.

* `A_n` is unital, with identity `e_0` (`isUnital`).
* `A_n` is commutative for `n ≤ 1` (`isCommutative`), associative for `n ≤ 2` (`isAssociative`),
  and alternative for `n ≤ 3` (`isAlternative`), over every commutative ring.
* Over every commutative ring in which `2 ≠ 0`, `A_n` is not commutative for `n ≥ 2`
  (`not_isCommutative`), not associative for `n ≥ 3` (`not_isAssociative`), and not alternative
  for `n ≥ 4` (`not_isAlternative`).
* Over every formally real field, such as the real numbers, `A_n` is a division algebra for
  `n ≤ 3` (`isDivisionAlgebra`), and over every commutative ring it is not one for `n ≥ 4`
  (`not_isDivisionAlgebra`).

For `m ≤ n` the map `ι : A_m → A_n` that keeps the coordinates of `e_0, …, e_{2^m - 1}` and sets
the others to zero is injective and multiplicative (`inclusion_injective_mul`), because the sign
`s_n(i, j)` equals `s_m(i, j)` for `i, j < 2^m`. So the positive properties, checked on the basis
of `A_1`, `A_2`, and `A_3`, pass down to smaller `n`, and the failures, witnessed in the
quaternions `A_2` (`quaternion_witness`), the octonions `A_3` (`octonion_witness`), and the
sedenions `A_4` (`sedenion_witness`), pass up to larger `n`. For `n ≤ 3` alternativity gives
`ā(ax) = a(āx) = N(a) x` and `(xa)ā = (xā)a = N(a) x` with `N(a) := ∑ i, a_i^2`
(`conjugation_cancel`), so multiplication by `a` on either side is inverted by multiplication by
`N(a)⁻¹ ā` when `N(a)` is invertible. -/

namespace Catalogue

open OpenTanuki Finset Properties

namespace CayleyDicksonAlgebras

/-! ### The signs and the products of basis elements -/

/-- The sign `s_{n+1}(i, j)` equals `s_n(i, j)` for `i, j < 2^n`. -/
theorem cdSign_succ {n i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    cdSign (n + 1) i j = cdSign n i j := by
  simp only [cdSign, ite_eq_left hi, ite_eq_left hj]

/-- The sign `s_n(i, j)` equals `s_m(i, j)` for `m ≤ n` and `i, j < 2^m`. -/
theorem cdSign_of_le {m n i j : ℕ} (hmn : m ≤ n) (hi : i < 2 ^ m) (hj : j < 2 ^ m) :
    cdSign n i j = cdSign m i j := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ k hmk ih =>
    have hk : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hmk
    rw [cdSign_succ (lt_of_lt_of_le hi hk) (lt_of_lt_of_le hj hk), ih]

/-- The coordinates of a basis element: `e_i` has coordinate `1` at `i` and `0` elsewhere. -/
theorem basis_apply {n : ℕ} {R : Type*} [CommRing R] (i k : Fin (2 ^ n)) :
    basis n R i k = if i = k then 1 else 0 :=
  StructAlg.basis_apply i k

/-- The product of two basis elements, `e_i e_j = s_n(i, j) e_k` for `k = i ⊕ j`. -/
theorem basis_mul_basis_eq {n : ℕ} {R : Type*} [CommRing R] {i j k : Fin (2 ^ n)}
    (h : (i : ℕ) ^^^ (j : ℕ) = k) :
    basis n R i * basis n R j = (cdSign n i j : R) • basis n R k := by
  obtain rfl : (⟨(i : ℕ) ^^^ (j : ℕ), Nat.xor_lt_two_pow i.2 j.2⟩ : Fin (2 ^ n)) = k := Fin.ext h
  exact basis_mul_basis n i j

/-- The product of two basis elements with a given index and sign. -/
private theorem basis_mul_basis_of {n : ℕ} {R : Type*} [CommRing R] (i j k : Fin (2 ^ n))
    (s : ℤ) (hk : (i : ℕ) ^^^ (j : ℕ) = k) (hs : cdSign n i j = s) :
    basis n R i * basis n R j = (s : R) • basis n R k := by
  rw [basis_mul_basis_eq hk, hs]

/-- The index `i ⊕ j ⊕ k` of the products of three basis elements. -/
private def xor3 {n : ℕ} (i j k : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨(i : ℕ) ^^^ (j : ℕ) ^^^ (k : ℕ), Nat.xor_lt_two_pow (Nat.xor_lt_two_pow i.2 j.2) k.2⟩

private theorem xor_swap12 (a b c : ℕ) : b ^^^ a ^^^ c = a ^^^ b ^^^ c := by
  rw [Nat.xor_comm b a]

private theorem xor_swap23 (a b c : ℕ) : a ^^^ c ^^^ b = a ^^^ b ^^^ c := by
  rw [Nat.xor_assoc, Nat.xor_comm c b, ← Nat.xor_assoc]

/-- `(e_i e_j) e_k = s_n(i, j) s_n(i ⊕ j, k) e_l` for `l = i ⊕ j ⊕ k`. -/
private theorem basis_mul_basis_mul_basis {n : ℕ} {R : Type*} [CommRing R] (i j k l : Fin (2 ^ n))
    (h : (i : ℕ) ^^^ (j : ℕ) ^^^ (k : ℕ) = l) :
    basis n R i * basis n R j * basis n R k =
      ((cdSign n i j * cdSign n ((i : ℕ) ^^^ (j : ℕ)) k : ℤ) : R) • basis n R l := by
  rw [basis_mul_basis_eq (i := i) (j := j) (k := ⟨_, Nat.xor_lt_two_pow i.2 j.2⟩) rfl,
    smul_mul_assoc, basis_mul_basis_eq (i := ⟨_, Nat.xor_lt_two_pow i.2 j.2⟩) (j := k) (k := l) h,
    smul_smul, Int.cast_mul]

/-- `e_i (e_j e_k) = s_n(j, k) s_n(i, j ⊕ k) e_l` for `l = i ⊕ j ⊕ k`. -/
private theorem basis_mul_basis_mul_basis' {n : ℕ} {R : Type*} [CommRing R]
    (i j k l : Fin (2 ^ n)) (h : (i : ℕ) ^^^ (j : ℕ) ^^^ (k : ℕ) = l) :
    basis n R i * (basis n R j * basis n R k) =
      ((cdSign n j k * cdSign n i ((j : ℕ) ^^^ (k : ℕ)) : ℤ) : R) • basis n R l := by
  rw [basis_mul_basis_eq (i := j) (j := k) (k := ⟨_, Nat.xor_lt_two_pow j.2 k.2⟩) rfl,
    mul_smul_comm, basis_mul_basis_eq (i := i) (j := ⟨_, Nat.xor_lt_two_pow j.2 k.2⟩) (k := l)
      (by rw [← h, Nat.xor_assoc]), smul_smul, Int.cast_mul]

private theorem intCast_smul_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (v : M)
    {a b : ℤ} (h : a = b) : (a : R) • v = (b : R) • v := by
  rw [h]

private theorem intCast_smul_add_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (v : M) {a b c d : ℤ} (h : a + b = c + d) :
    (a : R) • v + (b : R) • v = (c : R) • v + (d : R) • v := by
  rw [← add_smul, ← add_smul, ← Int.cast_add, ← Int.cast_add, h]

/-! ### Identities between signs, checked by evaluation -/

private theorem signs_comm_one : ∀ i j : Fin (2 ^ 1), cdSign 1 i j = cdSign 1 j i := by
  decide +kernel

private theorem signs_assoc_two : ∀ i j k : Fin (2 ^ 2),
    cdSign 2 i j * cdSign 2 ((i : ℕ) ^^^ (j : ℕ)) k =
      cdSign 2 j k * cdSign 2 i ((j : ℕ) ^^^ (k : ℕ)) := by
  decide +kernel

private theorem signs_left_diag : ∀ i k : Fin (2 ^ 3),
    cdSign 3 i k * cdSign 3 i ((i : ℕ) ^^^ (k : ℕ)) =
      cdSign 3 i i * cdSign 3 ((i : ℕ) ^^^ (i : ℕ)) k := by
  decide +kernel

private theorem signs_left_off : ∀ i j k : Fin (2 ^ 3),
    cdSign 3 j k * cdSign 3 i ((j : ℕ) ^^^ (k : ℕ)) +
        cdSign 3 i k * cdSign 3 j ((i : ℕ) ^^^ (k : ℕ)) =
      cdSign 3 i j * cdSign 3 ((i : ℕ) ^^^ (j : ℕ)) k +
        cdSign 3 j i * cdSign 3 ((j : ℕ) ^^^ (i : ℕ)) k := by
  decide +kernel

private theorem signs_right_diag : ∀ i k : Fin (2 ^ 3),
    cdSign 3 k i * cdSign 3 ((k : ℕ) ^^^ (i : ℕ)) i =
      cdSign 3 i i * cdSign 3 k ((i : ℕ) ^^^ (i : ℕ)) := by
  decide +kernel

private theorem signs_right_off : ∀ i j k : Fin (2 ^ 3),
    cdSign 3 k i * cdSign 3 ((k : ℕ) ^^^ (i : ℕ)) j +
        cdSign 3 k j * cdSign 3 ((k : ℕ) ^^^ (j : ℕ)) i =
      cdSign 3 i j * cdSign 3 k ((i : ℕ) ^^^ (j : ℕ)) +
        cdSign 3 j i * cdSign 3 k ((j : ℕ) ^^^ (i : ℕ)) := by
  decide +kernel

/-! ### The inclusion `A_m ⊆ A_n` -/

/-- The inclusion `ι : A_m → A_n`, which keeps the coordinates of `e_0, …, e_{2^m - 1}` and sets
the coordinates of `e_{2^m}, …, e_{2^n - 1}` to zero, so that `ι(e_i) = e_i`. For `n = m + 1` it
is the map `a ↦ (a, 0)` of the doubling. -/
def inclusion {m n : ℕ} (R : Type*) [CommRing R] (x : CayleyDicksonAlgebras m R) :
    CayleyDicksonAlgebras n R :=
  fun k : Fin (2 ^ n) => if h : (k : ℕ) < 2 ^ m then x ⟨k, h⟩ else 0

/-- The coordinates of the inclusion. -/
theorem inclusion_apply {m n : ℕ} {R : Type*} [CommRing R] (x : CayleyDicksonAlgebras m R)
    (k : Fin (2 ^ n)) : inclusion (n := n) R x k = if h : (k : ℕ) < 2 ^ m then x ⟨k, h⟩ else 0 :=
  rfl

/-- The inclusion sends `0` to `0`. -/
theorem inclusion_zero {m n : ℕ} (R : Type*) [CommRing R] :
    inclusion (n := n) R (0 : CayleyDicksonAlgebras m R) = 0 :=
  StructAlg.ext fun k => by
    rw [inclusion_apply]
    split <;> rfl

/-- A sum over `Fin b` of terms that vanish from index `a` on is a sum over `Fin a`. -/
private theorem sum_castLE {M : Type*} [AddCommMonoid M] {a b : ℕ} (h : a ≤ b) (g : Fin b → M)
    (hg : ∀ i : Fin b, a ≤ (i : ℕ) → g i = 0) : ∑ i, g i = ∑ i : Fin a, g (Fin.castLE h i) :=
  (Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ g
    (fun i hi => hg i (not_lt.1 fun hlt => hi ⟨⟨i, hlt⟩, rfl⟩)) (fun _ => rfl)).symm

/-- For `m ≤ n` the inclusion `ι : A_m → A_n` is injective and multiplicative,
`ι(xy) = ι(x) ι(y)`, so `A_m` is a subalgebra of `A_n`. -/
theorem inclusion_injective_mul {m n : ℕ} (hmn : m ≤ n) (R : Type*) [CommRing R] :
    Function.Injective (inclusion (m := m) (n := n) R) ∧
      ∀ x y : CayleyDicksonAlgebras m R,
        inclusion (n := n) R (x * y) = inclusion R x * inclusion R y := by
  have hpow : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hmn
  have hc : ∀ (z : CayleyDicksonAlgebras m R) (i : Fin (2 ^ m)),
      inclusion (n := n) R z (Fin.castLE hpow i) = z i := fun z i => dite_eq_left i.2
  have h0 : ∀ (z : CayleyDicksonAlgebras m R) (i : Fin (2 ^ n)), 2 ^ m ≤ (i : ℕ) →
      inclusion (n := n) R z i = 0 := fun z i hi => dite_eq_right (not_lt.2 hi)
  refine ⟨fun x y hxy => StructAlg.ext fun i => ?_, fun x y => StructAlg.ext fun k => ?_⟩
  · rw [← hc x i, ← hc y i, hxy]
  · have hsum : ∑ i, ∑ j, Tensor.cayleyDickson R n i j k * inclusion R x i * inclusion R y j =
        ∑ i : Fin (2 ^ m), ∑ j : Fin (2 ^ m),
          Tensor.cayleyDickson R n (Fin.castLE hpow i) (Fin.castLE hpow j) k * x i * y j := by
      refine (sum_castLE hpow _ fun i hi => ?_).trans (Finset.sum_congr rfl fun i _ => ?_)
      · simp only [h0 x i hi, mul_zero, zero_mul, Finset.sum_const_zero]
      · refine (sum_castLE hpow _ fun j hj => ?_).trans (Finset.sum_congr rfl fun j _ => ?_)
        · rw [h0 y j hj, mul_zero]
        · rw [hc x, hc y]
    rw [StructAlg.mul_apply, hsum]
    by_cases hk : (k : ℕ) < 2 ^ m
    · rw [inclusion_apply, dite_eq_left hk, StructAlg.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Tensor.cayleyDickson, Fin.val_castLE, cdSign_of_le hmn i.2 j.2]
    · rw [inclusion_apply, dite_eq_right hk]
      refine (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_).symm
      have hne : (i : ℕ) ^^^ (j : ℕ) ≠ k := fun h =>
        hk (by rw [← h]; exact Nat.xor_lt_two_pow i.2 j.2)
      simp only [Tensor.cayleyDickson, Fin.val_castLE, ite_eq_right hne, zero_mul]

/-! ### The positive properties -/

/-- `A_n` is unital: `e_0` is a two-sided identity. -/
theorem isUnital (n : ℕ) (R : Type*) [CommRing R] :
    Properties.IsUnital (CayleyDicksonAlgebras n R) :=
  ⟨⟨basis n R ⟨0, Nat.two_pow_pos n⟩, fun x => ⟨basis_zero_mul n x, mul_basis_zero n x⟩⟩⟩

/-- The complex numbers `A_1` are commutative. -/
private theorem isCommutative_one (R : Type*) [CommRing R] :
    Properties.IsCommutative (CayleyDicksonAlgebras 1 R) :=
  isCommutative_of_basis (basis 1 R) fun i j => by
    rw [basis_mul_basis_eq (i := i) (j := j) (k := ⟨_, Nat.xor_lt_two_pow i.2 j.2⟩) rfl,
      basis_mul_basis_eq (i := j) (j := i) (k := ⟨_, Nat.xor_lt_two_pow i.2 j.2⟩)
        (Nat.xor_comm _ _)]
    exact intCast_smul_eq _ (signs_comm_one i j)

/-- The quaternions `A_2` are associative. -/
private theorem isAssociative_two (R : Type*) [CommRing R] :
    Properties.IsAssociative (CayleyDicksonAlgebras 2 R) :=
  isAssociative_of_basis (basis 2 R) fun i j k => by
    rw [basis_mul_basis_mul_basis i j k (xor3 i j k) rfl,
      basis_mul_basis_mul_basis' i j k (xor3 i j k) rfl]
    exact intCast_smul_eq _ (signs_assoc_two i j k)

/-- The octonions `A_3` are alternative. -/
private theorem isAlternative_three (R : Type*) [CommRing R] :
    Properties.IsAlternative (CayleyDicksonAlgebras 3 R) := by
  refine isAlternative_of_basis (basis 3 R) (fun i k => ?_) (fun i j k => ?_) (fun i k => ?_)
    (fun i j k => ?_)
  · rw [basis_mul_basis_mul_basis' i i k (xor3 i i k) rfl,
      basis_mul_basis_mul_basis i i k (xor3 i i k) rfl]
    exact intCast_smul_eq _ (signs_left_diag i k)
  · rw [basis_mul_basis_mul_basis' i j k (xor3 i j k) rfl,
      basis_mul_basis_mul_basis' j i k (xor3 i j k) (xor_swap12 i j k),
      basis_mul_basis_mul_basis i j k (xor3 i j k) rfl,
      basis_mul_basis_mul_basis j i k (xor3 i j k) (xor_swap12 i j k)]
    exact intCast_smul_add_eq _ (signs_left_off i j k)
  · rw [basis_mul_basis_mul_basis k i i (xor3 k i i) rfl,
      basis_mul_basis_mul_basis' k i i (xor3 k i i) rfl]
    exact intCast_smul_eq _ (signs_right_diag i k)
  · rw [basis_mul_basis_mul_basis k i j (xor3 k i j) rfl,
      basis_mul_basis_mul_basis k j i (xor3 k i j) (xor_swap23 k i j),
      basis_mul_basis_mul_basis' k i j (xor3 k i j) rfl,
      basis_mul_basis_mul_basis' k j i (xor3 k i j) (xor_swap23 k i j)]
    exact intCast_smul_add_eq _ (signs_right_off i j k)

/-- `A_n` is commutative for `n ≤ 1`, over every commutative ring. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 1) (R : Type*) [CommRing R] :
    Properties.IsCommutative (CayleyDicksonAlgebras n R) :=
  (isCommutative_one R).of_injective (inclusion_injective_mul hn R).1
    (inclusion_injective_mul hn R).2

/-- `A_n` is associative for `n ≤ 2`, over every commutative ring. -/
theorem isAssociative {n : ℕ} (hn : n ≤ 2) (R : Type*) [CommRing R] :
    Properties.IsAssociative (CayleyDicksonAlgebras n R) :=
  (isAssociative_two R).of_injective (inclusion_injective_mul hn R).1
    (inclusion_injective_mul hn R).2

/-- `A_n` is alternative for `n ≤ 3`, over every commutative ring. -/
theorem isAlternative {n : ℕ} (hn : n ≤ 3) (R : Type*) [CommRing R] :
    Properties.IsAlternative (CayleyDicksonAlgebras n R) :=
  (isAlternative_three R).of_injective (inclusion_injective_mul hn R).1
    (inclusion_injective_mul hn R).2

/-- The conjugate is `ā = 2a_0 e_0 - a`. -/
private theorem conjugation_eq {n : ℕ} {R : Type*} [CommRing R] (a : CayleyDicksonAlgebras n R) :
    cayleyDicksonConjugation n R a =
      (2 * a ⟨0, Nat.two_pow_pos n⟩) • basis n R ⟨0, Nat.two_pow_pos n⟩ - a := by
  refine StructAlg.ext fun k => ?_
  rw [conjugation_apply, StructAlg.sub_apply, StructAlg.smul_apply, basis_apply]
  by_cases hk : (k : ℕ) = 0
  · have h0 : (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) = k := Fin.ext hk.symm
    rw [ite_eq_left hk, ite_eq_left h0, ← h0]
    ring
  · have h0 : (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) ≠ k := fun h => hk (by rw [← h])
    rw [ite_eq_right hk, ite_eq_right h0]
    ring

/-- For `n ≤ 3`, multiplication by `a` and by its conjugate `ā` cancel up to the norm
`N(a) := ∑ i, a_i^2`: `ā(ax) = a(āx) = N(a) x` and `(xa)ā = (xā)a = N(a) x`. -/
theorem conjugation_cancel {n : ℕ} (hn : n ≤ 3) {R : Type*} [CommRing R]
    (a x : CayleyDicksonAlgebras n R) :
    cayleyDicksonConjugation n R a * (a * x) = (∑ i, a i ^ 2) • x ∧
      a * (cayleyDicksonConjugation n R a * x) = (∑ i, a i ^ 2) • x ∧
      x * a * cayleyDicksonConjugation n R a = (∑ i, a i ^ 2) • x ∧
      x * cayleyDicksonConjugation n R a * a = (∑ i, a i ^ 2) • x := by
  have halt := isAlternative hn R
  have e1 : cayleyDicksonConjugation n R a * (a * x) = cayleyDicksonConjugation n R a * a * x := by
    rw [conjugation_eq]
    simp only [sub_mul, smul_mul_assoc, basis_zero_mul, (halt a x).1]
  have e2 : a * (cayleyDicksonConjugation n R a * x) = a * cayleyDicksonConjugation n R a * x := by
    rw [conjugation_eq]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, basis_zero_mul, mul_basis_zero,
      (halt a x).1]
  have e3 : x * a * cayleyDicksonConjugation n R a = x * (a * cayleyDicksonConjugation n R a) := by
    rw [conjugation_eq]
    simp only [mul_sub, mul_smul_comm, mul_basis_zero, (halt a x).2]
  have e4 : x * cayleyDicksonConjugation n R a * a = x * (cayleyDicksonConjugation n R a * a) := by
    rw [conjugation_eq]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, basis_zero_mul, mul_basis_zero,
      (halt a x).2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, conjugation_mul, smul_mul_assoc, basis_zero_mul]
  · rw [e2, mul_conjugation, smul_mul_assoc, basis_zero_mul]
  · rw [e3, mul_conjugation, mul_smul_comm, mul_basis_zero]
  · rw [e4, conjugation_mul, mul_smul_comm, mul_basis_zero]

/-- `A_n` is a division algebra for `n ≤ 3` over every formally real field `F`, such as the real
numbers. -/
theorem isDivisionAlgebra {n : ℕ} (hn : n ≤ 3) (F : Type*) [Field F] [IsFormallyReal F] :
    Properties.IsDivisionAlgebra (CayleyDicksonAlgebras n F) := by
  have he0 : basis n F ⟨0, Nat.two_pow_pos n⟩ ≠ 0 := fun h => by
    have h0 : basis n F ⟨0, Nat.two_pow_pos n⟩ ⟨0, Nat.two_pow_pos n⟩ =
        (0 : CayleyDicksonAlgebras n F) ⟨0, Nat.two_pow_pos n⟩ := by
      rw [h]
    rw [basis_apply, ite_eq_left rfl, StructAlg.zero_apply] at h0
    exact one_ne_zero h0
  refine ⟨nontrivial_of_ne _ _ he0, fun a ha => ?_⟩
  have hN : ∑ i, a i ^ 2 ≠ 0 := fun h0 =>
    ha (StructAlg.ext fun j => eq_zero_of_sum_sq_eq_zero h0 j)
  refine ⟨Function.bijective_iff_has_inverse.2
      ⟨fun w => (∑ i, a i ^ 2)⁻¹ • (cayleyDicksonConjugation n F a * w), fun y => ?_, fun w => ?_⟩,
    Function.bijective_iff_has_inverse.2
      ⟨fun w => (∑ i, a i ^ 2)⁻¹ • (w * cayleyDicksonConjugation n F a), fun y => ?_, fun w => ?_⟩⟩
  · show (∑ i, a i ^ 2)⁻¹ • (cayleyDicksonConjugation n F a * (a * y)) = y
    rw [(conjugation_cancel hn a y).1, inv_smul_smul₀ hN]
  · show a * ((∑ i, a i ^ 2)⁻¹ • (cayleyDicksonConjugation n F a * w)) = w
    rw [mul_smul_comm, (conjugation_cancel hn a w).2.1, inv_smul_smul₀ hN]
  · show (∑ i, a i ^ 2)⁻¹ • (y * a * cayleyDicksonConjugation n F a) = y
    rw [(conjugation_cancel hn a y).2.2.1, inv_smul_smul₀ hN]
  · show (∑ i, a i ^ 2)⁻¹ • (w * cayleyDicksonConjugation n F a) * a = w
    rw [smul_mul_assoc, (conjugation_cancel hn a w).2.2.2, inv_smul_smul₀ hN]

/-! ### The witnesses -/

/-- In the quaternions `A_2` over a commutative ring, `e_1 e_2 = e_3` and `e_2 e_1 = -e_3`. -/
theorem quaternion_witness (R : Type*) [CommRing R] :
    basis 2 R 1 * basis 2 R 2 = basis 2 R 3 ∧ basis 2 R 2 * basis 2 R 1 = -basis 2 R 3 := by
  constructor
  · rw [basis_mul_basis_of (n := 2) 1 2 3 1 (by decide) (by decide), Int.cast_one, one_smul]
  · rw [basis_mul_basis_of (n := 2) 2 1 3 (-1) (by decide) (by decide), Int.cast_neg, Int.cast_one,
      neg_one_smul]

/-- In the octonions `A_3` over a commutative ring, `(e_1 e_2) e_4 = e_7` and
`e_1 (e_2 e_4) = -e_7`. -/
theorem octonion_witness (R : Type*) [CommRing R] :
    basis 3 R 1 * basis 3 R 2 * basis 3 R 4 = basis 3 R 7 ∧
      basis 3 R 1 * (basis 3 R 2 * basis 3 R 4) = -basis 3 R 7 := by
  constructor
  · rw [basis_mul_basis_of (n := 3) 1 2 3 1 (by decide) (by decide), Int.cast_one, one_smul,
      basis_mul_basis_of (n := 3) 3 4 7 1 (by decide) (by decide), Int.cast_one, one_smul]
  · rw [basis_mul_basis_of (n := 3) 2 4 6 1 (by decide) (by decide), Int.cast_one, one_smul,
      basis_mul_basis_of (n := 3) 1 6 7 (-1) (by decide) (by decide), Int.cast_neg, Int.cast_one,
      neg_one_smul]

/-- In the sedenions `A_4` over a commutative ring, `x := e_1 + e_10` and `y := e_4 - e_15` satisfy
`xy = 0` and `xx = -2 e_0`. -/
theorem sedenion_witness (R : Type*) [CommRing R] :
    (basis 4 R 1 + basis 4 R 10) * (basis 4 R 4 - basis 4 R 15) = 0 ∧
      (basis 4 R 1 + basis 4 R 10) * (basis 4 R 1 + basis 4 R 10) = (-2 : R) • basis 4 R 0 := by
  constructor
  · rw [add_mul, mul_sub, mul_sub, basis_mul_basis_of (n := 4) 1 4 5 1 (by decide) (by decide),
      basis_mul_basis_of (n := 4) 1 15 14 (-1) (by decide) (by decide),
      basis_mul_basis_of (n := 4) 10 4 14 (-1) (by decide) (by decide),
      basis_mul_basis_of (n := 4) 10 15 5 1 (by decide) (by decide)]
    module
  · rw [add_mul, mul_add, mul_add, basis_mul_basis_of (n := 4) 1 1 0 (-1) (by decide) (by decide),
      basis_mul_basis_of (n := 4) 1 10 11 (-1) (by decide) (by decide),
      basis_mul_basis_of (n := 4) 10 1 11 1 (by decide) (by decide),
      basis_mul_basis_of (n := 4) 10 10 0 (-1) (by decide) (by decide)]
    module

/-! ### The failures -/

/-- `A_n` is not commutative for `n ≥ 2` over every commutative ring in which `2 ≠ 0`. -/
theorem not_isCommutative {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬Properties.IsCommutative (CayleyDicksonAlgebras n R) := by
  intro h
  obtain ⟨hinj, hmul⟩ := inclusion_injective_mul hn R
  have hc := isCommutative_iff.1 (h.of_injective hinj hmul) (basis 2 R 1) (basis 2 R 2)
  obtain ⟨h12, h21⟩ := quaternion_witness R
  rw [h12, h21] at hc
  have h3 : basis 2 R 3 3 = (-basis 2 R 3) 3 :=
    congrArg (fun v : CayleyDicksonAlgebras 2 R => v 3) hc
  rw [StructAlg.neg_apply, basis_apply, ite_eq_left rfl] at h3
  exact h2 (by linear_combination h3)

/-- `A_n` is not associative for `n ≥ 3` over every commutative ring in which `2 ≠ 0`. -/
theorem not_isAssociative {n : ℕ} (hn : 3 ≤ n) {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬Properties.IsAssociative (CayleyDicksonAlgebras n R) := by
  intro h
  obtain ⟨hinj, hmul⟩ := inclusion_injective_mul hn R
  have hc := isAssociative_iff.1 (h.of_injective hinj hmul) (basis 3 R 1) (basis 3 R 2)
    (basis 3 R 4)
  obtain ⟨hl, hr⟩ := octonion_witness R
  rw [hl, hr] at hc
  have h7 : basis 3 R 7 7 = (-basis 3 R 7) 7 :=
    congrArg (fun v : CayleyDicksonAlgebras 3 R => v 7) hc
  rw [StructAlg.neg_apply, basis_apply, ite_eq_left rfl] at h7
  exact h2 (by linear_combination h7)

/-- `A_n` is not alternative for `n ≥ 4` over every commutative ring in which `2 ≠ 0`. -/
theorem not_isAlternative {n : ℕ} (hn : 4 ≤ n) {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬Properties.IsAlternative (CayleyDicksonAlgebras n R) := by
  intro h
  obtain ⟨hinj, hmul⟩ := inclusion_injective_mul hn R
  have h4 : Properties.IsAlternative (CayleyDicksonAlgebras 4 R) := h.of_injective hinj hmul
  obtain ⟨hxy, hxx⟩ := sedenion_witness R
  have he : basis 4 R 0 = basis 4 R ⟨0, Nat.two_pow_pos 4⟩ := congrArg (basis 4 R) (by decide)
  have hl := (h4 (basis 4 R 1 + basis 4 R 10) (basis 4 R 4 - basis 4 R 15)).1
  rw [hxy, mul_zero, hxx, smul_mul_assoc, he, basis_zero_mul] at hl
  have hc : (0 : CayleyDicksonAlgebras 4 R) 4 = ((-2 : R) • (basis 4 R 4 - basis 4 R 15)) 4 := by
    rw [← hl]
  rw [StructAlg.zero_apply, StructAlg.smul_apply, StructAlg.sub_apply, basis_apply, basis_apply,
    ite_eq_left rfl, ite_eq_right (show ¬(15 : Fin (2 ^ 4)) = 4 by decide), sub_zero] at hc
  exact h2 (by linear_combination hc)

/-- `A_n` is not a division algebra for `n ≥ 4`, over every commutative ring. -/
theorem not_isDivisionAlgebra {n : ℕ} (hn : 4 ≤ n) (R : Type*) [CommRing R] :
    ¬Properties.IsDivisionAlgebra (CayleyDicksonAlgebras n R) := by
  intro h
  obtain ⟨hinj, hmul⟩ := inclusion_injective_mul hn R
  have hzero : inclusion (n := n) R (0 : CayleyDicksonAlgebras 4 R) = 0 := inclusion_zero R
  obtain ⟨hxy, -⟩ := sedenion_witness R
  have hx1 : (basis 4 R 1 + basis 4 R 10 : CayleyDicksonAlgebras 4 R) 1 = 1 := by
    rw [StructAlg.add_apply, basis_apply, basis_apply, ite_eq_left rfl,
      ite_eq_right (show ¬(10 : Fin (2 ^ 4)) = 1 by decide), add_zero]
  have hy4 : (basis 4 R 4 - basis 4 R 15 : CayleyDicksonAlgebras 4 R) 4 = 1 := by
    rw [StructAlg.sub_apply, basis_apply, basis_apply, ite_eq_left rfl,
      ite_eq_right (show ¬(15 : Fin (2 ^ 4)) = 4 by decide), sub_zero]
  have hprod : inclusion (n := n) R (basis 4 R 1 + basis 4 R 10) *
      inclusion R (basis 4 R 4 - basis 4 R 15) = 0 := by
    rw [← hmul, hxy, hzero]
  -- a factor that vanishes has a coordinate `1 = 0`, so `R` and `A_n` would be zero rings
  have htriv : ∀ v : CayleyDicksonAlgebras 4 R, v = 0 → ∀ k, v k = 1 → False := by
    intro v hv k hk
    rw [hv, StructAlg.zero_apply] at hk
    obtain ⟨u, w, huw⟩ := h.1.exists_pair_ne
    exact huw (StructAlg.ext fun j => by
      rw [← mul_one (u j), ← mul_one (w j), ← hk, mul_zero, mul_zero])
  rcases h.eq_zero_or_eq_zero_of_mul_eq_zero hprod with hx | hy
  · exact htriv _ (hinj (hx.trans hzero.symm)) 1 hx1
  · exact htriv _ (hinj (hy.trans hzero.symm)) 4 hy4

end CayleyDicksonAlgebras

end Catalogue
