import Catalogue.MulticomplexNumbers
import Catalogue.Properties.Families.CayleyDicksonAlgebras
import Catalogue.Properties.Support.Hypercomplex

/-! The properties of the multicomplex numbers `ℂ_n(R)` that the record O000308 asserts.

* `ℂ_n(R)` is a commutative ring, so it is unital, associative, and commutative
  (`isUnital`, `isAssociative`, `isCommutative`).
* The sign `(-1)^|S ∩ T|` of `e_S e_T` depends only on the binary digits that `S` and `T` share, so
  for `m ≤ n` the map `ι : ℂ_m(R) → ℂ_n(R)` that keeps the coordinates of the `e_S` with
  `S ⊆ {1, …, m}` and sets the others to `0` is an injective ring homomorphism (`inclusion`,
  `inclusion_injective`).
* For `n ≤ 1` the structure constants of `ℂ_n(R)` are those of the Cayley-Dickson algebra `A_n`
  (`tensor_eq_cayleyDickson`), so `ℂ_n` is a division algebra over every formally real field, such
  as the real numbers (`isDivisionAlgebra`). In `ℂ_2(R)`, `(i_1 + i_2)(i_1 - i_2) = 0`
  (`zero_divisors`), so `ℂ_n(R)` is not a division algebra for `n ≥ 2` over any commutative ring
  (`not_isDivisionAlgebra`).
* Every element of `ℂ_{n+1}(R)` is `ι(u) + ι(v) i_{n+1}` for unique `u, v ∈ ℂ_n(R)`
  (`eq_inclusion_add`, `inclusion_add_eq_zero`), with `i_{n+1}^2 = -1`. Over a field in which
  `2 ≠ 0`, if `(u + v i_{n+1})^2 = 0` then `u^2 = v^2` and `uv = 0`, so `u^3 = 0`; by induction on
  `n`, only `0` squares to `0` in `ℂ_n` (`eq_zero_of_mul_self_eq_zero`), and `ℂ_n` is semisimple
  (`isSemisimple`). Over a field in which `2 = 0`, `(1 + i_1)^2 = 0` with `1 + i_1 ≠ 0`, so
  `ℂ_n` is not semisimple for `n ≥ 1` (`not_isSemisimple`). -/

namespace Catalogue

open OpenTanuki Properties Finset

namespace MulticomplexNumbers

/-! ### Signs -/

/-- The sign `(-1)^|S ∩ T|` is the product over the binary digits `s < n` of `-1` when `a` and `b`
both have digit `s`, and `1` otherwise. -/
theorem sign_eq_prod (n : ℕ) (R : Type*) [CommRing R] (a b : ℕ) :
    sign n R a b = ∏ s ∈ range n, if a.testBit s ∧ b.testBit s then (-1 : R) else 1 := by
  rw [sign, ← Fin.prod_univ_eq_prod_range (fun s => if a.testBit s ∧ b.testBit s then (-1 : R)
    else 1) n, prod_ite]
  simp

/-- The sign `(-1)^|S ∩ T|` is `sign m` for `m ≤ n` when `a < 2^m`. -/
theorem sign_of_le {m n : ℕ} (hmn : m ≤ n) (R : Type*) [CommRing R] {a : ℕ} (ha : a < 2 ^ m)
    (b : ℕ) : sign n R a b = sign m R a b := by
  rw [sign_eq_prod, sign_eq_prod, ← prod_range_mul_prod_Ico _ hmn,
    prod_eq_one (s := Ico m n) fun s hs => ?_, mul_one]
  have hs' : a.testBit s = false := Nat.testBit_eq_false_of_lt
    (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (mem_Ico.1 hs).1))
  simp [hs']

/-- For `a < 2^n`, the exclusive or `a ⊕ 2^n` is `2^n + a`. -/
theorem xor_two_pow_of_lt {a n : ℕ} (ha : a < 2 ^ n) : a ^^^ 2 ^ n = 2 ^ n + a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases lt_trichotomy i n with h | rfl | h
  · rw [Nat.testBit_two_pow_add_gt h]
    simp [h.ne']
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt ha]
    simp
  · have h1 : a < 2 ^ i := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) h.le)
    have h2 : 2 ^ n + a < 2 ^ i :=
      calc 2 ^ n + a < 2 ^ n + 2 ^ n := by omega
        _ = 2 ^ (n + 1) := by ring
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]
    simp [h.ne]

/-! ### The inclusion `ℂ_m ⊆ ℂ_n` -/

/-- The inclusion `ι : ℂ_m(R) → ℂ_n(R)`, which keeps the coordinates of the `e_S` with index below
`2^m` and sets the others to zero, so that `ι(e_S) = e_S`. -/
def inclusionFun {m n : ℕ} (R : Type*) [CommRing R] (x : MulticomplexNumbers m R) :
    MulticomplexNumbers n R :=
  fun k : Fin (2 ^ n) => if h : (k : ℕ) < 2 ^ m then x ⟨k, h⟩ else 0

/-- The coordinates of the inclusion. -/
theorem inclusionFun_apply {m n : ℕ} {R : Type*} [CommRing R] (x : MulticomplexNumbers m R)
    (k : Fin (2 ^ n)) :
    inclusionFun (n := n) R x k = if h : (k : ℕ) < 2 ^ m then x ⟨k, h⟩ else 0 :=
  rfl

/-- A sum over `Fin b` of terms that vanish from index `a` on is a sum over `Fin a`. -/
private theorem sum_castLE {M : Type*} [AddCommMonoid M] {a b : ℕ} (h : a ≤ b) (g : Fin b → M)
    (hg : ∀ i : Fin b, a ≤ (i : ℕ) → g i = 0) : ∑ i, g i = ∑ i : Fin a, g (Fin.castLE h i) :=
  (Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ g
    (fun i hi => hg i (not_lt.1 fun hlt => hi ⟨⟨i, hlt⟩, rfl⟩)) (fun _ => rfl)).symm

/-- For `m ≤ n` the inclusion is multiplicative. -/
theorem inclusionFun_mul {m n : ℕ} (hmn : m ≤ n) {R : Type*} [CommRing R]
    (x y : MulticomplexNumbers m R) :
    inclusionFun (n := n) R (x * y) = inclusionFun R x * inclusionFun R y := by
  have hpow : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hmn
  have hc : ∀ (z : MulticomplexNumbers m R) (i : Fin (2 ^ m)),
      inclusionFun (n := n) R z (Fin.castLE hpow i) = z i := fun z i => dite_eq_left i.2
  have h0 : ∀ (z : MulticomplexNumbers m R) (i : Fin (2 ^ n)), 2 ^ m ≤ (i : ℕ) →
      inclusionFun (n := n) R z i = 0 := fun z i hi => dite_eq_right (not_lt.2 hi)
  refine StructAlg.ext fun k => ?_
  have hsum : ∑ i, ∑ j, tensor n R i j k * inclusionFun R x i * inclusionFun R y j =
      ∑ i : Fin (2 ^ m), ∑ j : Fin (2 ^ m),
        tensor n R (Fin.castLE hpow i) (Fin.castLE hpow j) k * x i * y j := by
    refine (sum_castLE hpow _ fun i hi => ?_).trans (Finset.sum_congr rfl fun i _ => ?_)
    · simp only [h0 x i hi, mul_zero, zero_mul, Finset.sum_const_zero]
    · refine (sum_castLE hpow _ fun j hj => ?_).trans (Finset.sum_congr rfl fun j _ => ?_)
      · rw [h0 y j hj, mul_zero]
      · rw [hc x, hc y]
  rw [StructAlg.mul_apply, hsum]
  by_cases hk : (k : ℕ) < 2 ^ m
  · rw [inclusionFun_apply, dite_eq_left hk, StructAlg.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [tensor, Fin.val_castLE, sign_of_le hmn R i.2]
  · rw [inclusionFun_apply, dite_eq_right hk]
    refine (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_).symm
    have hne : (i : ℕ) ^^^ (j : ℕ) ≠ k := fun h =>
      hk (by rw [← h]; exact Nat.xor_lt_two_pow i.2 j.2)
    simp only [tensor, Fin.val_castLE, ite_eq_right hne, zero_mul]

/-- For `m ≤ n` the inclusion `ι : ℂ_m(R) → ℂ_n(R)` as a ring homomorphism. -/
noncomputable def inclusion {m n : ℕ} (hmn : m ≤ n) (R : Type*) [CommRing R] :
    MulticomplexNumbers m R →+* MulticomplexNumbers n R where
  toFun := inclusionFun R
  map_one' := StructAlg.ext fun k => by
    show inclusionFun R (StructAlg.basis ⟨0, Nat.two_pow_pos m⟩) k =
      (StructAlg.basis ⟨0, Nat.two_pow_pos n⟩ : MulticomplexNumbers n R) k
    rw [inclusionFun_apply, StructAlg.basis_apply]
    by_cases hk : (k : ℕ) = 0
    · have hk' : (k : ℕ) < 2 ^ m := hk ▸ Nat.two_pow_pos m
      rw [dite_eq_left hk', StructAlg.basis_apply, ite_eq_left (Fin.ext hk.symm),
        ite_eq_left (Fin.ext hk.symm)]
    · rw [ite_eq_right (fun h => hk (congrArg Fin.val h).symm)]
      split
      · rw [StructAlg.basis_apply, ite_eq_right (fun h => hk (congrArg Fin.val h).symm)]
      · rfl
  map_mul' := inclusionFun_mul hmn
  map_zero' := StructAlg.ext fun k => by
    rw [inclusionFun_apply]
    split <;> rfl
  map_add' x y := StructAlg.ext fun k => by
    simp only [inclusionFun_apply, StructAlg.add_apply]
    split <;> simp

/-- The coordinates of the inclusion. -/
theorem inclusion_apply {m n : ℕ} (hmn : m ≤ n) {R : Type*} [CommRing R]
    (x : MulticomplexNumbers m R) (k : Fin (2 ^ n)) :
    inclusion hmn R x k = if h : (k : ℕ) < 2 ^ m then x ⟨k, h⟩ else 0 :=
  rfl

/-- The inclusion is injective. -/
theorem inclusion_injective {m n : ℕ} (hmn : m ≤ n) (R : Type*) [CommRing R] :
    Function.Injective (inclusion hmn R) := by
  have hpow : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hmn
  intro x y hxy
  refine StructAlg.ext fun i => ?_
  have := congrArg (fun z : MulticomplexNumbers n R => z (Fin.castLE hpow i)) hxy
  simpa only [inclusion_apply, Fin.val_castLE, dite_eq_left i.2] using this

/-! ### The decomposition `ℂ_{n+1} = ℂ_n ⊕ ℂ_n i_{n+1}` -/

/-- The coordinate `k` of `1` is `1` at `k = 0` and `0` elsewhere. -/
theorem one_apply {n : ℕ} {R : Type*} [CommRing R] (k : Fin (2 ^ n)) :
    (1 : MulticomplexNumbers n R) k = if (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) = k then 1 else 0 :=
  StructAlg.basis_apply _ k

/-- The imaginary unit `i_{n+1}` of `ℂ_{n+1}(R)`, the basis element with index `2^n`. -/
noncomputable def imagUnit (n : ℕ) (R : Type*) [CommRing R] : MulticomplexNumbers (n + 1) R :=
  basis (n + 1) R ⟨2 ^ n, by rw [pow_succ]; have := Nat.two_pow_pos n; omega⟩

/-- The sign of `e_S i_{n+1}` is `1` when `S ⊆ {1, …, n}`. -/
theorem sign_two_pow {n : ℕ} (R : Type*) [CommRing R] {a : ℕ} (ha : a < 2 ^ n) :
    sign (n + 1) R a (2 ^ n) = 1 := by
  rw [sign_eq_prod]
  refine prod_eq_one fun s _ => ?_
  rw [Nat.testBit_two_pow]
  by_cases h : n = s
  · subst h
    simp [Nat.testBit_eq_false_of_lt ha]
  · simp [h]

/-- The imaginary unit squares to `-1`: `i_{n+1}^2 = -1`. -/
theorem imagUnit_mul_self (n : ℕ) (R : Type*) [CommRing R] :
    imagUnit n R * imagUnit n R = -1 := by
  refine StructAlg.ext fun k => ?_
  rw [imagUnit, basis, StructAlg.basis_mul_basis_apply, StructAlg.neg_apply, one_apply, tensor,
    Nat.xor_self]
  by_cases hk : (k : ℕ) = 0
  · rw [ite_eq_left hk.symm, ite_eq_left (Fin.ext hk.symm), sign_eq_prod, prod_range_succ,
      prod_eq_one fun s hs => ?_]
    · simp
    · simp [(mem_range.1 hs).ne']
  · rw [ite_eq_right (Ne.symm hk), ite_eq_right (fun h => hk (congrArg Fin.val h).symm), neg_zero]

/-- The coordinates of `ι(v) i_{n+1}`: those of `v`, shifted by `2^n`. -/
theorem inclusion_mul_imagUnit_apply {n : ℕ} {R : Type*} [CommRing R]
    (v : MulticomplexNumbers n R) (c : Fin (2 ^ (n + 1))) :
    (inclusion (Nat.le_succ n) R v * imagUnit n R) c =
      if h : (c : ℕ) < 2 ^ n then 0 else
        v ⟨c - 2 ^ n, by have := c.2; have := pow_succ 2 n; omega⟩ := by
  have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  rw [StructAlg.mul_apply]
  simp only [imagUnit, basis, StructAlg.basis_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hc : (c : ℕ) < 2 ^ n
  · rw [dite_eq_left hc]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [inclusion_apply]
    split
    · rename_i ha
      have hne : (a : ℕ) ^^^ 2 ^ n ≠ c := by rw [xor_two_pow_of_lt ha]; omega
      simp only [tensor, ite_eq_right hne, zero_mul]
    · rw [mul_zero]
  · rw [dite_eq_right hc]
    have hlt : (c : ℕ) - 2 ^ n < 2 ^ (n + 1) := by omega
    rw [Finset.sum_eq_single ⟨c - 2 ^ n, hlt⟩]
    · have ha : (c : ℕ) - 2 ^ n < 2 ^ n := by omega
      have hx : (c : ℕ) - 2 ^ n ^^^ 2 ^ n = c := by rw [xor_two_pow_of_lt ha]; omega
      rw [inclusion_apply, dite_eq_left ha, tensor, ite_eq_left hx, sign_two_pow R ha, one_mul]
    · intro a _ hne
      rw [inclusion_apply]
      split
      · rename_i ha
        have hne' : (a : ℕ) ^^^ 2 ^ n ≠ c := by
          rw [xor_two_pow_of_lt ha]
          intro h
          exact hne (Fin.ext (by simp only; omega))
        simp only [tensor, ite_eq_right hne', zero_mul]
      · rw [mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The first half of the coordinates of an element of `ℂ_{n+1}(R)`, an element of `ℂ_n(R)`. -/
def lowerHalf {n : ℕ} {R : Type*} [CommRing R] (x : MulticomplexNumbers (n + 1) R) :
    MulticomplexNumbers n R :=
  fun a => x ⟨a, by have := a.2; rw [pow_succ]; omega⟩

/-- The second half of the coordinates of an element of `ℂ_{n+1}(R)`, an element of `ℂ_n(R)`. -/
def upperHalf {n : ℕ} {R : Type*} [CommRing R] (x : MulticomplexNumbers (n + 1) R) :
    MulticomplexNumbers n R :=
  fun a => x ⟨2 ^ n + a, by have := a.2; rw [pow_succ]; omega⟩

/-- Every element of `ℂ_{n+1}(R)` is `ι(u) + ι(v) i_{n+1}` with `u, v ∈ ℂ_n(R)` its two halves. -/
theorem eq_inclusion_add {n : ℕ} {R : Type*} [CommRing R] (x : MulticomplexNumbers (n + 1) R) :
    x = inclusion (Nat.le_succ n) R (lowerHalf x) +
      inclusion (Nat.le_succ n) R (upperHalf x) * imagUnit n R := by
  refine StructAlg.ext fun c => ?_
  rw [StructAlg.add_apply, inclusion_apply, inclusion_mul_imagUnit_apply]
  by_cases hc : (c : ℕ) < 2 ^ n
  · rw [dite_eq_left hc, dite_eq_left hc, add_zero]
    rfl
  · rw [dite_eq_right hc, dite_eq_right hc, zero_add]
    show x c = x ⟨2 ^ n + ((c : ℕ) - 2 ^ n), _⟩
    congr 1
    exact Fin.ext (by simp only; omega)

/-- An element `ι(u) + ι(v) i_{n+1}` of `ℂ_{n+1}(R)` is `0` only when `u = 0` and `v = 0`. -/
theorem inclusion_add_eq_zero {n : ℕ} {R : Type*} [CommRing R] {u v : MulticomplexNumbers n R}
    (h : inclusion (Nat.le_succ n) R u + inclusion (Nat.le_succ n) R v * imagUnit n R = 0) :
    u = 0 ∧ v = 0 := by
  constructor
  · refine StructAlg.ext fun a => ?_
    have := congrArg (fun z : MulticomplexNumbers (n + 1) R =>
      z ⟨a, by have := a.2; rw [pow_succ]; omega⟩) h
    simp only [StructAlg.add_apply, inclusion_apply, inclusion_mul_imagUnit_apply,
      dite_eq_left a.2, add_zero, StructAlg.zero_apply] at this
    exact this
  · refine StructAlg.ext fun a => ?_
    have := congrArg (fun z : MulticomplexNumbers (n + 1) R =>
      z ⟨2 ^ n + a, by have := a.2; rw [pow_succ]; omega⟩) h
    have hc : ¬(2 ^ n + (a : ℕ) < 2 ^ n) := by omega
    simp only [StructAlg.add_apply, inclusion_apply, inclusion_mul_imagUnit_apply,
      dite_eq_right hc, zero_add, StructAlg.zero_apply] at this
    rw [StructAlg.zero_apply, ← this]
    congr 1
    exact Fin.ext (by simp only; omega)

/-- Over a field `K` in which `2 ≠ 0`, only `0` squares to `0` in `ℂ_n(K)`. -/
theorem eq_zero_of_mul_self_eq_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    ∀ (n : ℕ) (x : MulticomplexNumbers n K), x * x = 0 → x = 0
  | 0, x, hx => by
    have hone : ∀ k : Fin (2 ^ 0), k = ⟨0, Nat.two_pow_pos 0⟩ :=
      fun k => Fin.ext (by have := k.2; simp only [pow_zero] at this; simp only; omega)
    have h0 := congrArg (fun z : MulticomplexNumbers 0 K => z ⟨0, Nat.two_pow_pos 0⟩) hx
    simp only [StructAlg.mul_apply, StructAlg.zero_apply] at h0
    rw [Fintype.sum_eq_single ⟨0, Nat.two_pow_pos 0⟩ (fun a ha => absurd (hone a) ha),
      Fintype.sum_eq_single ⟨0, Nat.two_pow_pos 0⟩ (fun a ha => absurd (hone a) ha)] at h0
    have hT :
        tensor 0 K ⟨0, Nat.two_pow_pos 0⟩ ⟨0, Nat.two_pow_pos 0⟩ ⟨0, Nat.two_pow_pos 0⟩ = 1 := by
      simp [tensor, sign]
    rw [hT, one_mul, mul_self_eq_zero] at h0
    refine StructAlg.ext fun k => ?_
    rw [hone k, h0, StructAlg.zero_apply]
  | n + 1, x, hx => by
    have hdec := eq_inclusion_add x
    set u := lowerHalf x
    set v := upperHalf x
    set ι := inclusion (Nat.le_succ n) K
    have hsq : x * x = ι (u * u - v * v) + ι (2 * (u * v)) * imagUnit n K := by
      rw [hdec, map_sub, map_mul, map_mul, map_mul, map_mul, map_ofNat]
      linear_combination (ι v * ι v) * imagUnit_mul_self n K
    rw [hsq] at hx
    obtain ⟨h1, h2'⟩ := inclusion_add_eq_zero hx
    have huv : u * v = 0 := by
      have h' : (2 : K) • (u * v) = 0 := by rw [two_smul, ← two_mul, h2']
      exact (smul_eq_zero.1 h').resolve_left h2
    have huu : u * u = v * v := sub_eq_zero.1 h1
    have hu4 : u * u * (u * u) = 0 := by
      calc u * u * (u * u) = u * u * (v * v) := by rw [← huu]
        _ = u * v * (u * v) := by ring
        _ = 0 := by rw [huv, zero_mul]
    have hu : u = 0 := eq_zero_of_mul_self_eq_zero h2 n u (eq_zero_of_mul_self_eq_zero h2 n _ hu4)
    have hv : v = 0 := eq_zero_of_mul_self_eq_zero h2 n v (by rw [← huu, hu, zero_mul])
    rw [hdec, hu, hv, map_zero, zero_mul, add_zero]

/-! ### The properties -/

/-- `ℂ_n(R)` is unital, with identity `e_∅ = 1`, over every commutative ring. -/
theorem isUnital (n : ℕ) (R : Type*) [CommRing R] :
    Properties.IsUnital (MulticomplexNumbers n R) :=
  ⟨⟨1, fun x => ⟨one_mul x, mul_one x⟩⟩⟩

/-- `ℂ_n(R)` is associative over every commutative ring. -/
theorem isAssociative (n : ℕ) (R : Type*) [CommRing R] :
    Properties.IsAssociative (MulticomplexNumbers n R) :=
  isAssociative_iff.2 mul_assoc

/-- `ℂ_n(R)` is commutative over every commutative ring. -/
theorem isCommutative (n : ℕ) (R : Type*) [CommRing R] :
    Properties.IsCommutative (MulticomplexNumbers n R) :=
  isCommutative_iff.2 mul_comm

/-- For `n ≤ 1` the structure constants of `ℂ_n(R)` are those of the Cayley-Dickson algebra
`A_n`. -/
theorem tensor_eq_cayleyDickson {n : ℕ} (hn : n ≤ 1) (R : Type*) [CommRing R] :
    tensor n R = Tensor.cayleyDickson R n := by
  interval_cases n
  · funext a b c
    fin_cases a; fin_cases b; fin_cases c
    simp [tensor, sign, Tensor.cayleyDickson, cdSign]
  · funext a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [tensor, sign_eq_prod, Tensor.cayleyDickson, cdSign]

/-- `ℂ_n` is a division algebra for `n ≤ 1` over every formally real field, such as the real
numbers. -/
theorem isDivisionAlgebra {n : ℕ} (hn : n ≤ 1) (F : Type*) [Field F] [IsFormallyReal F] :
    Properties.IsDivisionAlgebra (MulticomplexNumbers n F) :=
  (isDivisionAlgebra_congr (StructAlg.ringEquivOfEq (tensor_eq_cayleyDickson hn F)).toMulEquiv).2
    (CayleyDicksonAlgebras.isDivisionAlgebra (by omega) F)

/-- A basis element `e_S` with sign `(-1)^|S| = -1` squares to `-1`. -/
theorem basis_mul_self_of_sign {n : ℕ} (R : Type*) [CommRing R] {a : ℕ} (han : a < 2 ^ n)
    (hs : sign n R a a = -1) : basis n R ⟨a, han⟩ * basis n R ⟨a, han⟩ = -1 := by
  refine StructAlg.ext fun k => ?_
  rw [basis, StructAlg.basis_mul_basis_apply, StructAlg.neg_apply, one_apply, tensor, Nat.xor_self]
  by_cases hk : (k : ℕ) = 0
  · rw [ite_eq_left hk.symm, ite_eq_left (Fin.ext hk.symm), hs]
  · rw [ite_eq_right (Ne.symm hk), ite_eq_right (fun h => hk (congrArg Fin.val h).symm), neg_zero]

/-- In `ℂ_n(R)` with `n ≥ 1`, the unit `i_1`, the basis element with index `1`, squares to
`-1`. -/
theorem basis_one_mul_self {n : ℕ} (hn : 1 ≤ n) (R : Type*) [CommRing R]
    (h1 : 1 < 2 ^ n) : basis n R ⟨1, h1⟩ * basis n R ⟨1, h1⟩ = -1 :=
  basis_mul_self_of_sign R h1 (by
    rw [sign_of_le hn R (by norm_num : 1 < 2 ^ 1)]
    simp [sign_eq_prod])

/-- In `ℂ_n(R)` with `n ≥ 2`, the unit `i_2`, the basis element with index `2`, squares to
`-1`. -/
theorem basis_two_mul_self {n : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R]
    (h2 : 2 < 2 ^ n) : basis n R ⟨2, h2⟩ * basis n R ⟨2, h2⟩ = -1 :=
  basis_mul_self_of_sign R h2 (by
    rw [sign_of_le hn R (by norm_num : 2 < 2 ^ 2)]
    simp [sign_eq_prod, Finset.prod_range_succ, show Nat.testBit 2 1 = true by decide])

/-- In `ℂ_n(R)` with `n ≥ 2`, `(i_1 + i_2)(i_1 - i_2) = 0`. -/
theorem zero_divisors {n : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R] (h1 : 1 < 2 ^ n)
    (h2 : 2 < 2 ^ n) :
    (basis n R ⟨1, h1⟩ + basis n R ⟨2, h2⟩) * (basis n R ⟨1, h1⟩ - basis n R ⟨2, h2⟩) = 0 := by
  rw [show (basis n R ⟨1, h1⟩ + basis n R ⟨2, h2⟩) * (basis n R ⟨1, h1⟩ - basis n R ⟨2, h2⟩) =
      basis n R ⟨1, h1⟩ * basis n R ⟨1, h1⟩ - basis n R ⟨2, h2⟩ * basis n R ⟨2, h2⟩ by ring,
    basis_one_mul_self (by omega) R h1, basis_two_mul_self hn R h2, sub_self]

/-- `ℂ_n(R)` is not a division algebra for `n ≥ 2`, over any commutative ring, in particular over
the real numbers. -/
theorem not_isDivisionAlgebra {n : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R] :
    ¬Properties.IsDivisionAlgebra (MulticomplexNumbers n R) := by
  intro h
  have : Nontrivial (MulticomplexNumbers n R) := h.1
  have : Nontrivial R := Module.nontrivial R (MulticomplexNumbers n R)
  have h4 : 4 ≤ 2 ^ n :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  refine not_isDivisionAlgebra_of_mul_eq_zero (fun h0 => ?_) (fun h0 => ?_)
    (zero_divisors hn R (by omega) (by omega)) h
  · have := congrArg (fun z : MulticomplexNumbers n R => z ⟨1, by omega⟩) h0
    simp [basis, StructAlg.basis_apply] at this
  · have := congrArg (fun z : MulticomplexNumbers n R => z ⟨1, by omega⟩) h0
    simp [basis, StructAlg.basis_apply] at this

/-- Over a field `K` in which `2 ≠ 0`, `ℂ_n(K)` is semisimple for every `n`. -/
theorem isSemisimple (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Properties.IsSemisimple (MulticomplexNumbers n K) :=
  isSemisimple_of_mul_self_eq_zero K (eq_zero_of_mul_self_eq_zero h2 n)

/-- Over a field `K` in which `2 = 0`, `ℂ_n(K)` is not semisimple for `n ≥ 1`:
`(1 + i_1)^2 = 2 i_1 = 0`. -/
theorem not_isSemisimple {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Field K] (h2 : (2 : K) = 0) :
    ¬Properties.IsSemisimple (MulticomplexNumbers n K) := by
  have h1 : 1 < 2 ^ n :=
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  refine not_isSemisimple_of_mul_self_eq_zero (x := 1 + basis n K ⟨1, h1⟩) (fun h0 => ?_) ?_
  · have := congrArg (fun z : MulticomplexNumbers n K => z ⟨1, h1⟩) h0
    simp [basis, StructAlg.basis_apply, one_apply] at this
  · have h2' : (2 : MulticomplexNumbers n K) = 0 := by
      rw [show (2 : MulticomplexNumbers n K) = (2 : K) • 1 by rw [two_smul, one_add_one_eq_two],
        h2, zero_smul]
    rw [show (1 + basis n K ⟨1, h1⟩) * (1 + basis n K ⟨1, h1⟩) =
        1 + 2 * basis n K ⟨1, h1⟩ + basis n K ⟨1, h1⟩ * basis n K ⟨1, h1⟩ by ring,
      basis_one_mul_self hn K h1, h2', zero_mul, add_zero, add_neg_cancel]

end MulticomplexNumbers

end Catalogue
