import Catalogue.Properties.Transfer
import Catalogue.Support.CliffordLie

/-! Helpers for the properties of the Clifford-type algebras of the catalogue: the exterior
algebras, the Clifford algebras, their degenerate and even versions, and the geometric algebras
built from them.

All of them have structure constants `Blade.tensor ε` or `Blade.evenTensor ε` in a basis of
blades `e_S`, where the generator `e_{s+1}` squares to `ε s`, so the lemmas here are stated for
these two tensors and an arbitrary `ε`. A lemma about the properties of an algebra takes its
structure constants `T` with a proof of `T = Blade.tensor ε`, so that it applies to every record
whose structure constants are equal to these, and a lemma that needs the ring structure takes the
proofs from which `StructAlg.ring` builds it.

* Rings: a ring with a nonzero `z` such that `zxz = 0` for every `x` is neither simple nor
  semisimple (`CliffordGeometric.not_isSimple_of_mul_mul_eq_zero`,
  `CliffordGeometric.not_isSemisimple_of_mul_mul_eq_zero`), and an algebra with zero divisors is
  not a division algebra (`CliffordGeometric.not_isDivisionAlgebra_of_mul_eq_zero`).
* Signs: `N(S, T) + N(T, S) + |S ∩ T| = |S| |T|` (`Blade.swaps_add_swaps`), so that
  `e_S e_T = (-1)^(|S| |T| + |S ∩ T|) e_T e_S` (`Blade.sign_comm`, `Blade.tensor_comm`).
* The properties of the algebra of `Blade.tensor ε`: it is unital and associative
  (`Blade.isUnital`, `Blade.isAssociative`), commutative when `2 = 0` or when there is at most
  one generator (`Blade.isCommutative_of_two_eq_zero`, `Blade.isCommutative_of_le_one`), and not
  commutative when it has two generators and `2 ≠ 0` (`Blade.not_isCommutative`). Over a field it
  is Frobenius (`Blade.isFrobenius`). A generator that squares to `0` makes it neither simple nor
  semisimple nor a division algebra (`Blade.not_isSimple`, `Blade.not_isSemisimple`,
  `Blade.not_isDivisionAlgebra_of_square_zero`), and a generator that squares to `1` makes it not
  a division algebra (`Blade.not_isDivisionAlgebra_of_square_one`).
* Simplicity: over a field, conjugation by a generator `e_i` multiplies each blade `e_S` by
  `ε_i (-1)^(|S| + [i ∈ S])` (`Blade.basis_vector_mul_mul_basis_vector_apply`), so a set closed
  under subtraction and under multiplication on either side that contains a nonzero element
  contains one whose blades are all multiplied by the same sign by each conjugation
  (`Blade.exists_mem_conjSign_eq`), and these blades are one blade or a blade and its complement
  (`Blade.eq_or_eq_xor_of_conjSign_eq`). When no generator squares to `0` and `2 ≠ 0`, the algebra
  is therefore simple for an even number of generators (`Blade.isSimple_of_even`), and for an odd
  number it is semisimple (`Blade.isSemisimple_of_odd`), and simple when the square of the
  pseudoscalar is not a square (`Blade.isSimple_of_odd`).
* Locality: a unital associative `StructAlg F T` whose basis carries weights that the product
  does not lower, vanishing only at the identity, is local (`Blade.isLocal_of_weight`); the grade
  `|S|` is such a weight for the exterior algebra (`Blade.grade_add_le_of_tensor_ne_zero`).
* The properties of the algebra of `Blade.evenTensor ε`: it is unital and associative
  (`Blade.isUnital_even`, `Blade.isAssociative_even`), commutative when `2 = 0` or when every
  generator squares to `0` (`Blade.isCommutative_even_of_two_eq_zero`,
  `Blade.isCommutative_evenExterior`), and not commutative when it has three generators, one of
  which squares to `±1`, and `2 ≠ 0` (`Blade.not_isCommutative_even`). A blade of even grade
  containing a generator that squares to `0` makes it neither simple nor semisimple nor a
  division algebra (`Blade.not_isSimple_even`, `Blade.not_isSemisimple_even`,
  `Blade.not_isDivisionAlgebra_even`). -/

namespace Catalogue

open OpenTanuki Finset Properties

namespace CliffordGeometric

variable {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}

/-- The coordinates of a product with a basis element on the left:
`(e_i x)_k = ∑ j, T i j k x_j`. -/
theorem basis_mul_apply (i : Fin d) (x : StructAlg R T) (k : Fin d) :
    (StructAlg.basis i * x : StructAlg R T) k = ∑ j, T i j k * x j := by
  rw [StructAlg.mul_apply, sum_eq_single i
    (fun a _ ha => by simp [StructAlg.basis_apply, Ne.symm ha]) (by simp)]
  simp [StructAlg.basis_apply]

/-- The coordinates of a product with a basis element on the right:
`(x e_j)_k = ∑ i, T i j k x_i`. -/
theorem mul_basis_apply (x : StructAlg R T) (j k : Fin d) :
    (x * StructAlg.basis j : StructAlg R T) k = ∑ i, T i j k * x i := by
  rw [StructAlg.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single j (fun b _ hb => by simp [StructAlg.basis_apply, Ne.symm hb]) (by simp)]
  simp [StructAlg.basis_apply]

/-- `(-1)^n = (-1)^k` in a commutative ring in which `2 ≠ 0` forces `n` and `k` to have the same
parity. -/
theorem neg_one_pow_mod_two_eq {n k : ℕ} (h2 : (2 : R) ≠ 0) (h : (-1 : R) ^ n = (-1) ^ k) :
    n % 2 = k % 2 := by
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := k)] at h
  have hn := Nat.mod_two_eq_zero_or_one n
  have hk := Nat.mod_two_eq_zero_or_one k
  rcases hn with hn | hn <;> rcases hk with hk | hk <;> rw [hn, hk] at h ⊢
  · exact (h2 (by linear_combination h)).elim
  · exact (h2 (by linear_combination -h)).elim

/-- `-1 = 1` in a commutative ring in which `2 = 0`. -/
theorem neg_one_eq_one_of_two_eq_zero (h2 : (2 : R) = 0) : (-1 : R) = 1 := by
  linear_combination -h2

/-! ### Rings with a nonzero element `z` such that `zxz = 0` for every `x` -/

section Rings

variable {A : Type*}

/-- An associative ring with a right identity `e` and a nonzero element `z` such that `zxz = 0`
for every `x` is not simple: the elements `y` with `zxy = 0` for every `x` form a two-sided
ideal that contains `z` but not `e`. -/
theorem not_isSimple_of_mul_mul_eq_zero [NonUnitalNonAssocRing A] (e : A)
    (he : ∀ x : A, x * e = x) (hassoc : ∀ x y z : A, x * y * z = x * (y * z)) (z : A)
    (hz : z ≠ 0) (h : ∀ x : A, z * x * z = 0) : ¬IsSimple A := by
  intro hA
  let J : TwoSidedIdeal A := TwoSidedIdeal.mk' {y | ∀ x, z * x * y = 0}
    (fun x => mul_zero _) (fun {a b} ha hb x => by rw [mul_add, ha x, hb x, add_zero])
    (fun {a} ha x => by rw [mul_neg, ha x, neg_zero])
    (fun {a y} hy x => by rw [← hassoc, hassoc z x a, hy])
    (fun {y a} hy x => by rw [← hassoc, hy x, zero_mul])
  have hzJ : z ∈ J := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ z).2 h
  have hA' : IsSimpleRing A := hA
  rcases hA'.simple.eq_bot_or_eq_top J with hJ | hJ
  · rw [hJ] at hzJ
    exact hz ((TwoSidedIdeal.mem_bot _).1 hzJ)
  · have heJ : e ∈ J := by rw [hJ]; trivial
    have := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ e).1 heJ e
    rw [he, he] at this
    exact hz this

/-- A ring with a nonzero element `z` such that `zxz = 0` for every `x` is not semisimple: `z` lies
in the Jacobson radical, since `1 - yz` is a left inverse of `yz + 1`, and the Jacobson radical
of a semisimple ring is zero. -/
theorem not_isSemisimple_of_mul_mul_eq_zero [Ring A] (z : A) (hz : z ≠ 0)
    (h : ∀ x : A, z * x * z = 0) : ¬IsSemisimple A := by
  intro hA
  have hA' : IsSemisimpleRing A := hA
  have hJ : Ring.jacobson A = ⊥ := IsSemisimpleRing.jacobson_eq_bot A
  have hzJ : z ∈ Ring.jacobson A := by
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    refine ⟨1 - y * z, ?_⟩
    have hyz : y * z * (y * z) = 0 := by
      rw [show y * z * (y * z) = y * (z * y * z) by noncomm_ring, h y, mul_zero]
    rw [Submodule.mem_bot]
    calc (1 - y * z) * y * z + (1 - y * z) - 1 = -(y * z * (y * z)) := by noncomm_ring
      _ = 0 := by rw [hyz, neg_zero]
  rw [hJ] at hzJ
  exact hz ((Submodule.mem_bot A).1 hzJ)

/-- An algebra with zero divisors `x ≠ 0` and `y ≠ 0`, `xy = 0`, is not a division algebra. -/
theorem not_isDivisionAlgebra_of_mul_eq_zero [MulZeroClass A] {x y : A} (hx : x ≠ 0)
    (hy : y ≠ 0) (h : x * y = 0) : ¬IsDivisionAlgebra A := fun hA =>
  (hA.eq_zero_or_eq_zero_of_mul_eq_zero h).elim hx hy

end Rings

end CliffordGeometric

namespace Blade

variable {R : Type*} [CommRing R] {m : ℕ}

/-! ### Counting the signs -/

/-- `N(S, T) + N(T, S) + |S ∩ T| = |S| |T|`: a pair `(s, t) ∈ S × T` has `s > t`, `s < t`, or
`s = t`. -/
theorem swaps_add_swaps (m a b : ℕ) :
    swaps m a b + swaps m b a + grade m (a &&& b) = grade m a * grade m b := by
  classical
  have h1 : swaps m a b = ∑ s : Fin m, ∑ t : Fin m,
      if t < s ∧ a.testBit s ∧ b.testBit t then 1 else 0 := by
    rw [swaps, card_filter, ← univ_product_univ, sum_product]
  have h2 : swaps m b a = ∑ s : Fin m, ∑ t : Fin m,
      if s < t ∧ a.testBit s ∧ b.testBit t then 1 else 0 := by
    rw [swaps, card_filter, ← univ_product_univ, sum_product, sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    simp only [and_comm (a := b.testBit _ = true)]
  have h3 : grade m (a &&& b) = ∑ s : Fin m, ∑ t : Fin m,
      if s = t ∧ a.testBit s ∧ b.testBit t then 1 else 0 := by
    rw [grade, card_filter]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single s (fun t _ ht => ite_eq_right fun h => ht h.1.symm) (by simp)]
    simp [Nat.testBit_and]
  have h4 : grade m a * grade m b = ∑ s : Fin m, ∑ t : Fin m,
      if a.testBit s ∧ b.testBit t then 1 else 0 := by
    rw [grade, grade, card_filter, card_filter, sum_mul_sum]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    by_cases ha : a.testBit s <;> by_cases hb : b.testBit t <;> simp [ha, hb]
  rw [h1, h2, h3, h4, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rcases lt_trichotomy s t with h | rfl | h
  · simp [h, h.ne, not_lt_of_gt h]
  · simp
  · simp [h, h.ne', not_lt_of_gt h]

/-- The product of the squares over `S ∩ T` is symmetric in `S` and `T`. -/
theorem prod_square_comm (ε : Fin m → R) (a b : ℕ) :
    (∏ s : Fin m, if a.testBit s ∧ b.testBit s then ε s else 1) =
      ∏ s : Fin m, if b.testBit s ∧ a.testBit s then ε s else 1 :=
  prod_congr rfl fun s _ => by
    by_cases ha : a.testBit s <;> by_cases hb : b.testBit s <;> simp [ha, hb]

/-- The blades `e_S` and `e_T` commute up to the sign `(-1)^(|S| |T| + |S ∩ T|)`:
`sign ε S T = (-1)^(|S| |T| + |S ∩ T|) sign ε T S`. -/
theorem sign_comm (ε : Fin m → R) (a b : ℕ) :
    sign ε a b = (-1) ^ (grade m a * grade m b + grade m (a &&& b)) * sign ε b a := by
  rw [sign, sign, prod_square_comm ε a b, ← swaps_add_swaps m a b, ← mul_assoc, ← pow_add]
  congr 1
  rw [show swaps m a b + swaps m b a + grade m (a &&& b) + grade m (a &&& b) + swaps m b a =
      swaps m a b + 2 * (swaps m b a + grade m (a &&& b)) by ring, pow_add, pow_mul, neg_one_sq,
    one_pow, mul_one]

/-- The structure constants commute up to the sign `(-1)^(|S| |T| + |S ∩ T|)`. -/
theorem tensor_comm (ε : Fin m → R) (a b c : Fin (2 ^ m)) :
    tensor ε a b c =
      (-1) ^ (grade m a * grade m b + grade m ((a : ℕ) &&& (b : ℕ))) * tensor ε b a c := by
  simp only [tensor, Nat.xor_comm (b : ℕ) (a : ℕ), mul_ite, mul_zero]
  split_ifs
  · exact sign_comm ε a b
  · rfl

/-- The sign of a product is `0` when a generator in `S ∩ T` squares to `0`. -/
theorem sign_eq_zero (ε : Fin m → R) {a b : ℕ} {i : Fin m} (ha : a.testBit i) (hb : b.testBit i)
    (hi : ε i = 0) : sign ε a b = 0 := by
  rw [sign, prod_eq_zero (mem_univ i) (by rw [ite_eq_left ⟨ha, hb⟩, hi]), mul_zero]

/-- The sign of a product squares to `1` when every generator in `S ∩ T` squares to `±1`. -/
theorem sign_sq (ε : Fin m → R) {a b : ℕ} (h : ∀ i : Fin m, a.testBit i → b.testBit i → ε i ^ 2 = 1) :
    sign ε a b ^ 2 = 1 := by
  rw [sign, mul_pow, ← pow_mul, mul_comm (swaps m a b), pow_mul, neg_one_sq, one_pow, one_mul,
    ← prod_pow]
  refine prod_eq_one fun s _ => ?_
  split_ifs with hs
  · exact h s hs.1 hs.2
  · exact one_pow 2

/-- The sign of a product is nonzero over a field when no generator in `S ∩ T` squares to `0`. -/
theorem sign_ne_zero {F : Type*} [Field F] (ε : Fin m → F) (hε : ∀ i, ε i ≠ 0) (a b : ℕ) :
    sign ε a b ≠ 0 := by
  rw [sign]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (prod_ne_zero_iff.2 fun s _ => ?_)
  split_ifs
  · exact hε s
  · exact one_ne_zero

/-! ### Generators -/

/-- The grade of a generator `e_{i+1}`, whose index is `2^i`, is `1`. -/
theorem grade_two_pow (i : Fin m) : grade m (2 ^ (i : ℕ)) = 1 := by
  rw [grade, card_eq_one]
  refine ⟨i, Finset.ext fun s => ?_⟩
  simp only [mem_filter, mem_univ, true_and, mem_singleton, Nat.testBit_two_pow,
    decide_eq_true_eq, Fin.ext_iff]
  exact eq_comm

/-- `|{i} ∩ S|` is `1` if `i ∈ S` and `0` otherwise. -/
theorem grade_two_pow_and (i : Fin m) (c : ℕ) :
    grade m (2 ^ (i : ℕ) &&& c) = if c.testBit i then 1 else 0 := by
  split_ifs with hc
  · rw [grade, card_eq_one]
    refine ⟨i, Finset.ext fun s => ?_⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Nat.testBit_and,
      Nat.testBit_two_pow, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h, -⟩
      exact Fin.ext h.symm
    · rintro rfl
      exact ⟨rfl, hc⟩
  · rw [grade, card_eq_zero, filter_eq_empty_iff]
    intro s _ hs
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨h, h'⟩ := hs
    rw [← h] at h'
    exact hc h'

/-- The generator `e_{i+1}` squares to `ε i`. -/
theorem sign_two_pow_self (ε : Fin m → R) (i : Fin m) :
    sign ε (2 ^ (i : ℕ)) (2 ^ (i : ℕ)) = ε i := by
  have hswaps : swaps m (2 ^ (i : ℕ)) (2 ^ (i : ℕ)) = 0 := by
    rw [swaps, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨s, t⟩ _ ⟨hts, hs, ht⟩
    simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hs ht
    have : (t : ℕ) < s := hts
    omega
  rw [sign, hswaps, pow_zero, one_mul, prod_eq_single i]
  · simp
  · intro s _ hs
    simp only [Nat.testBit_two_pow, decide_eq_true_eq, and_self]
    exact ite_eq_right fun h => hs (Fin.ext h.symm)
  · simp

/-- The product of two blades: `e_S e_T = sign ε S T e_{S △ T}`. -/
theorem basis_mul_basis (ε : Fin m → R) (a b : Fin (2 ^ m)) :
    (StructAlg.basis a * StructAlg.basis b : StructAlg R (tensor ε)) =
      sign ε a b • StructAlg.basis ⟨(a : ℕ) ^^^ (b : ℕ), Nat.xor_lt_two_pow a.2 b.2⟩ := by
  refine StructAlg.ext fun k => ?_
  rw [StructAlg.basis_mul_basis_apply, StructAlg.smul_apply, StructAlg.basis_apply]
  simp only [tensor, Fin.ext_iff]
  split_ifs <;> simp

/-! ### Identity and pseudoscalar -/

/-- The index `0` of the blade `e_∅`, the identity. -/
def unitIndex (m : ℕ) : Fin (2 ^ m) :=
  ⟨0, Nat.two_pow_pos m⟩

/-- The index `2^m - 1` of the pseudoscalar `e_{1, …, m}`, the blade of all generators. -/
def topIndex (m : ℕ) : Fin (2 ^ m) :=
  ⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m) one_pos⟩

/-- The blade `e_∅` is a left identity. -/
theorem basis_unit_mul (ε : Fin m → R) (x : StructAlg R (tensor ε)) :
    StructAlg.basis (unitIndex m) * x = x :=
  StructAlg.basis_mul_of_tensor (tensor_zero_left ε) x

/-- The blade `e_∅` is a right identity. -/
theorem mul_basis_unit (ε : Fin m → R) (x : StructAlg R (tensor ε)) :
    x * StructAlg.basis (unitIndex m) = x :=
  StructAlg.mul_basis_of_tensor (tensor_zero_right ε) x

/-- The blade `e_∅` is not zero over a nonzero ring. -/
theorem basis_ne_zero [Nontrivial R] {d : ℕ} {T : Tensor d d d R} (i : Fin d) :
    (StructAlg.basis i : StructAlg R T) ≠ 0 := fun h => by
  have h0 := congrFun h i
  rw [StructAlg.basis_apply, ite_eq_left rfl] at h0
  exact one_ne_zero h0

/-- The pseudoscalar squares to `sign ε (2^m - 1) (2^m - 1)` times the identity. -/
theorem basis_top_mul_basis_top (ε : Fin m → R) :
    (StructAlg.basis (topIndex m) * StructAlg.basis (topIndex m) : StructAlg R (tensor ε)) =
      sign ε (2 ^ m - 1) (2 ^ m - 1) • StructAlg.basis (unitIndex m) := by
  rw [basis_mul_basis]
  congr 2
  exact Fin.ext (Nat.xor_self _)

/-! ### Conjugation by a generator -/

/-- `κ_i(S) := (-1)^(|S| + [i ∈ S])`: conjugation by the generator `e_{i+1}` multiplies the blade
`e_S` by `ε_i κ_i(S)`. -/
def conjSign (R : Type*) [CommRing R] (m : ℕ) (i : Fin m) (c : ℕ) : R :=
  (-1) ^ (grade m c + if c.testBit i then 1 else 0)

/-- Conjugation by a generator: `(e_i x e_i)_S = ε_i κ_i(S) x_S`, since `e_i e_S = κ_i(S) e_S e_i`
and `e_i e_i = ε_i`. -/
theorem basis_vector_mul_mul_basis_vector_apply (ε : Fin m → R) (i : Fin m)
    (x : StructAlg R (tensor ε)) (c : Fin (2 ^ m)) :
    (StructAlg.basis (vector m i) * x * StructAlg.basis (vector m i) : StructAlg R (tensor ε)) c =
      ε i * conjSign R m i c * x c := by
  have hv : ((vector m i : Fin (2 ^ m)) : ℕ) = 2 ^ (i : ℕ) := rfl
  let k₀ : Fin (2 ^ m) := ⟨(c : ℕ) ^^^ 2 ^ (i : ℕ), Nat.xor_lt_two_pow c.2 (vector m i).2⟩
  rw [CliffordGeometric.mul_basis_apply, sum_eq_single k₀]
  · rw [CliffordGeometric.basis_mul_apply, sum_eq_single c]
    · have hk : (k₀ : ℕ) ^^^ 2 ^ (i : ℕ) = c := by
        simp only [k₀, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hk' : 2 ^ (i : ℕ) ^^^ (c : ℕ) = k₀ := Nat.xor_comm _ _
      simp only [tensor, hv, hk, hk', ↓reduceIte]
      have hcomm := sign_comm ε (2 ^ (i : ℕ)) c
      rw [grade_two_pow, one_mul, grade_two_pow_and] at hcomm
      have hcoc := sign_cocycle ε c (2 ^ (i : ℕ)) (2 ^ (i : ℕ))
      rw [Nat.xor_self, sign_zero_right, mul_one, sign_two_pow_self] at hcoc
      rw [hcomm, conjSign, ← hcoc]
      ring
    · intro j _ hj
      simp only [tensor, hv]
      rw [ite_eq_right, zero_mul]
      intro h
      apply hj
      apply Fin.ext
      have := congrArg (fun t => t ^^^ 2 ^ (i : ℕ)) h
      simp only [k₀, Nat.xor_comm (2 ^ (i : ℕ)) (j : ℕ), Nat.xor_assoc, Nat.xor_self,
        Nat.xor_zero] at this
      exact this
    · simp
  · intro k _ hk
    simp only [tensor, hv]
    rw [ite_eq_right, zero_mul]
    intro h
    apply hk
    apply Fin.ext
    simp only [k₀, ← h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · simp

/-! ### Reduction of the support -/

section Field

variable {F : Type*} [Field F]

/-- A set closed under subtraction and under multiplication on either side that contains a
nonzero element `x` contains a nonzero element `y` whose blades are all multiplied by the same
sign `κ_i` by each conjugation by a generator: if two blades `e_S` and `e_T` of `x` have
`κ_i(S) ≠ κ_i(T)`, then `ε_i κ_i(S) x - e_i x e_i` lies in the set, is nonzero at `e_T`, and has
fewer blades than `x`. -/
theorem exists_mem_conjSign_eq (ε : Fin m → F) (hε : ∀ i, ε i ≠ 0)
    (S : Set (StructAlg F (tensor ε))) (hsub : ∀ x y, x ∈ S → y ∈ S → x - y ∈ S)
    (hl : ∀ a x, x ∈ S → a * x ∈ S) (hr : ∀ x a, x ∈ S → x * a ∈ S)
    {x : StructAlg F (tensor ε)} (hx : x ∈ S) (hx0 : x ≠ 0) :
    ∃ y ∈ S, ∃ b, y b ≠ 0 ∧ ∀ c, y c ≠ 0 → ∀ i, conjSign F m i c = conjSign F m i b := by
  classical
  have hsmul : ∀ (r : F) x, x ∈ S → r • x ∈ S := fun r x hx => by
    have := hl (r • StructAlg.basis (unitIndex m)) x hx
    rwa [smul_mul_assoc, basis_unit_mul] at this
  induction hn : (univ.filter fun c => x c ≠ 0).card using Nat.strong_induction_on generalizing x
    with
  | _ n ih =>
  obtain ⟨b, hb⟩ : ∃ b, x b ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (StructAlg.ext fun k => by rw [h k, StructAlg.zero_apply])
  by_cases hall : ∀ c, x c ≠ 0 → ∀ i, conjSign F m i c = conjSign F m i b
  · exact ⟨x, hx, b, hb, hall⟩
  push Not at hall
  obtain ⟨c, hc, i, hi⟩ := hall
  let y := (ε i * conjSign F m i b) • x -
    StructAlg.basis (vector m i) * x * StructAlg.basis (vector m i)
  have hy : ∀ d, y d = ε i * (conjSign F m i b - conjSign F m i d) * x d := fun d => by
    simp only [y, StructAlg.sub_apply, StructAlg.smul_apply,
      basis_vector_mul_mul_basis_vector_apply]
    ring
  have hyS : y ∈ S := hsub _ _ (hsmul _ _ hx) (hr _ _ (hl _ _ hx))
  have hyc : y c ≠ 0 := by
    rw [hy]
    exact mul_ne_zero (mul_ne_zero (hε i) (sub_ne_zero.2 (Ne.symm hi))) hc
  have hsupp : (univ.filter fun d => y d ≠ 0) ⊂ (univ.filter fun d => x d ≠ 0) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨b, by simp [hb], ?_⟩
      simp [hy]
    · intro d
      simp only [mem_filter, mem_univ, true_and]
      rw [hy]
      exact fun h hx' => h (by rw [hx', mul_zero])
  exact ih _ (hn ▸ card_lt_card hsupp) hyS (fun h => hyc (by rw [h, StructAlg.zero_apply])) rfl

/-- Two blades `e_S` and `e_T` with `κ_i(S) = κ_i(T)` for every generator, over a field in which
`2 ≠ 0`, are equal or complementary, and they can be complementary only when the number `m` of
generators is odd. -/
theorem eq_or_eq_xor_of_conjSign_eq (h2 : (2 : F) ≠ 0) {b c : ℕ} (hb : b < 2 ^ m)
    (hc : c < 2 ^ m) (h : ∀ i : Fin m, conjSign F m i c = conjSign F m i b) :
    c = b ∨ (c = b ^^^ (2 ^ m - 1) ∧ Odd m) := by
  have hpar : ∀ i : Fin m, (grade m c + if c.testBit i then 1 else 0) % 2 =
      (grade m b + if b.testBit i then 1 else 0) % 2 :=
    fun i => CliffordGeometric.neg_one_pow_mod_two_eq h2 (h i)
  have hhigh : ∀ {x : ℕ} (j : ℕ), x < 2 ^ m → ¬j < m → x.testBit j = false := fun j hx hj =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right two_pos (not_lt.1 hj)))
  by_cases hg : grade m c % 2 = grade m b % 2
  · left
    refine Nat.eq_of_testBit_eq fun j => ?_
    by_cases hj : j < m
    · have := hpar ⟨j, hj⟩
      simp only at this
      cases hcj : c.testBit j <;> cases hbj : b.testBit j <;>
        simp only [hcj, hbj, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, add_zero]
          at this ⊢ <;> omega
    · rw [hhigh j hc hj, hhigh j hb hj]
  · right
    have hne : ∀ i : Fin m, c.testBit i = !b.testBit i := by
      intro i
      have := hpar i
      cases hci : c.testBit i <;> cases hbi : b.testBit i <;>
        simp only [hci, hbi, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, add_zero,
          Bool.not_false, Bool.not_true] at this ⊢ <;> omega
    refine ⟨Nat.eq_of_testBit_eq fun j => ?_, ?_⟩
    · rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
      by_cases hj : j < m
      · rw [hne ⟨j, hj⟩]
        simp [hj]
      · rw [hhigh j hc hj, hhigh j hb hj]
        simp [hj]
    · have hsum : grade m c + grade m b = m := by
        have hbc : grade m b = (univ.filter fun s : Fin m => ¬c.testBit s).card := by
          rw [grade]
          congr 1
          refine Finset.filter_congr fun s _ => ?_
          rw [hne s]
          cases b.testBit s <;> simp
        rw [hbc, grade, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
      rw [Nat.odd_iff]
      omega

/-- The coordinates of a product with a blade on the right:
`(y e_T)_V = sign ε (V △ T) T y_{V △ T}`. -/
theorem mul_basis_apply (ε : Fin m → F) (y : StructAlg F (tensor ε)) (b d : Fin (2 ^ m)) :
    (y * StructAlg.basis b : StructAlg F (tensor ε)) d =
      sign ε ((d : ℕ) ^^^ (b : ℕ)) b * y ⟨(d : ℕ) ^^^ (b : ℕ), Nat.xor_lt_two_pow d.2 b.2⟩ := by
  rw [CliffordGeometric.mul_basis_apply, sum_eq_single ⟨(d : ℕ) ^^^ (b : ℕ),
    Nat.xor_lt_two_pow d.2 b.2⟩]
  · simp [tensor, Nat.xor_assoc]
  · intro k _ hk
    simp only [tensor]
    rw [ite_eq_right, zero_mul]
    intro h
    apply hk
    apply Fin.ext
    simp only [← h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · simp

/-- For an even number of generators that do not square to `0`, over a field in which `2 ≠ 0`, a
set closed under subtraction and under multiplication on either side that contains a nonzero
element contains a nonzero multiple of the identity `e_∅`. -/
theorem exists_smul_unit_mem_of_even (ε : Fin m → F) (hε : ∀ i, ε i ≠ 0) (hm : Even m)
    (h2 : (2 : F) ≠ 0) (S : Set (StructAlg F (tensor ε)))
    (hsub : ∀ x y, x ∈ S → y ∈ S → x - y ∈ S) (hl : ∀ a x, x ∈ S → a * x ∈ S)
    (hr : ∀ x a, x ∈ S → x * a ∈ S) {x : StructAlg F (tensor ε)} (hx : x ∈ S) (hx0 : x ≠ 0) :
    ∃ α : F, α ≠ 0 ∧ α • StructAlg.basis (unitIndex m) ∈ S := by
  obtain ⟨y, hyS, b, hb, hy⟩ := exists_mem_conjSign_eq ε hε S hsub hl hr hx hx0
  have hyb : ∀ c, y c ≠ 0 → c = b := fun c hc => by
    rcases eq_or_eq_xor_of_conjSign_eq h2 b.2 c.2 (hy c hc) with h | ⟨-, h⟩
    · exact Fin.ext h
    · exact absurd hm (Nat.not_even_iff_odd.2 h)
  refine ⟨sign ε b b * y b, mul_ne_zero (sign_ne_zero ε hε b b) hb, ?_⟩
  convert hr y (StructAlg.basis b) hyS using 1
  refine StructAlg.ext fun d => ?_
  rw [mul_basis_apply, StructAlg.smul_apply, StructAlg.basis_apply]
  by_cases hd : (d : ℕ) = 0
  · have hd' : unitIndex m = d := Fin.ext hd.symm
    simp only [hd', ↓reduceIte, mul_one, hd, Nat.zero_xor]
  · have hd' : unitIndex m ≠ d := fun h => hd (by rw [← h]; rfl)
    rw [ite_eq_right hd', mul_zero]
    have hne : (⟨(d : ℕ) ^^^ (b : ℕ), Nat.xor_lt_two_pow d.2 b.2⟩ : Fin (2 ^ m)) ≠ b := by
      intro h
      apply hd
      have := congrArg (fun t : Fin (2 ^ m) => (t : ℕ) ^^^ (b : ℕ)) h
      simpa [Nat.xor_assoc] using this
    by_cases h0 : y ⟨(d : ℕ) ^^^ (b : ℕ), Nat.xor_lt_two_pow d.2 b.2⟩ = 0
    · rw [h0, mul_zero]
    · exact absurd (hyb _ h0) hne

/-- For an odd number of generators that do not square to `0`, over a field in which `2 ≠ 0`, a
set closed under subtraction and under multiplication on either side that contains a nonzero
element contains `α e_∅ + β ω` for some `α ≠ 0`, where `ω` is the pseudoscalar. -/
theorem exists_smul_unit_add_mem_of_odd (ε : Fin m → F) (hε : ∀ i, ε i ≠ 0) (hm : Odd m)
    (h2 : (2 : F) ≠ 0) (S : Set (StructAlg F (tensor ε)))
    (hsub : ∀ x y, x ∈ S → y ∈ S → x - y ∈ S) (hl : ∀ a x, x ∈ S → a * x ∈ S)
    (hr : ∀ x a, x ∈ S → x * a ∈ S) {x : StructAlg F (tensor ε)} (hx : x ∈ S) (hx0 : x ≠ 0) :
    ∃ α β : F, α ≠ 0 ∧
      α • StructAlg.basis (unitIndex m) + β • StructAlg.basis (topIndex m) ∈ S := by
  obtain ⟨y, hyS, b, hb, hy⟩ := exists_mem_conjSign_eq ε hε S hsub hl hr hx hx0
  have htop0 : (2 : ℕ) ^ m - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hm.pos
    omega
  have hyb : ∀ c : Fin (2 ^ m), y c ≠ 0 → (c : ℕ) = b ∨ (c : ℕ) = b ^^^ (2 ^ m - 1) := fun c hc =>
    (eq_or_eq_xor_of_conjSign_eq h2 b.2 c.2 (hy c hc)).imp id And.left
  let b' : Fin (2 ^ m) := ⟨(topIndex m : ℕ) ^^^ (b : ℕ), Nat.xor_lt_two_pow (topIndex m).2 b.2⟩
  refine ⟨sign ε b b * y b, sign ε b' b * y b', mul_ne_zero (sign_ne_zero ε hε b b) hb, ?_⟩
  convert hr y (StructAlg.basis b) hyS using 1
  refine StructAlg.ext fun d => ?_
  rw [mul_basis_apply, StructAlg.add_apply, StructAlg.smul_apply, StructAlg.smul_apply,
    StructAlg.basis_apply, StructAlg.basis_apply]
  by_cases hd : (d : ℕ) = 0
  · have hd' : unitIndex m = d := Fin.ext hd.symm
    have hd'' : topIndex m ≠ d := fun h => htop0 (by rw [← hd, ← h]; rfl)
    simp only [hd', hd'', ↓reduceIte, mul_one, mul_zero, add_zero, hd, Nat.zero_xor]
  · by_cases hdt : (d : ℕ) = 2 ^ m - 1
    · have hd' : unitIndex m ≠ d := fun h => hd (by rw [← h]; rfl)
      have hdd : d = topIndex m := Fin.ext hdt
      subst hdd
      simp only [hd', ↓reduceIte, mul_one, mul_zero, zero_add]
      rfl
    · have hd' : unitIndex m ≠ d := fun h => hd (by rw [← h]; rfl)
      have hd'' : topIndex m ≠ d := fun h => hdt (by rw [← h]; rfl)
      rw [ite_eq_right hd', ite_eq_right hd'', mul_zero, mul_zero, add_zero]
      by_cases h0 : y ⟨(d : ℕ) ^^^ (b : ℕ), Nat.xor_lt_two_pow d.2 b.2⟩ = 0
      · rw [h0, mul_zero]
      · rcases hyb _ h0 with h | h
        · exact absurd (by simpa [Nat.xor_assoc] using congrArg (· ^^^ (b : ℕ)) h) hd
        · refine absurd ?_ hdt
          have := congrArg (· ^^^ (b : ℕ)) h
          simpa [Nat.xor_assoc, Nat.xor_comm (b : ℕ)] using this

end Field

/-! ### The properties of the algebra of `Blade.tensor ε` -/

/-- The sign of a product of blades without a common generator is `(-1)^N(S, T)`. -/
theorem sign_of_disjoint (ε : Fin m → R) {a b : ℕ} (h : ∀ s : Fin m, ¬(a.testBit s ∧ b.testBit s)) :
    sign ε a b = (-1) ^ swaps m a b := by
  rw [sign, prod_eq_one fun s _ => ite_eq_right (h s), mul_one]

/-- The blade `e_S` and its complement `e_{S^c}` have no common generator. -/
theorem testBit_xor_top_and (a : ℕ) (s : Fin m) :
    ¬(a.testBit s ∧ ((2 ^ m - 1) ^^^ a).testBit s) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  cases a.testBit s <;> simp [s.2]

/-- The algebra of `Blade.tensor ε` is unital, with identity `e_∅`. -/
theorem isUnital (ε : Fin m → R) {T : Tensor (2 ^ m) (2 ^ m) (2 ^ m) R} (hT : T = tensor ε) :
    Properties.IsUnital (StructAlg R T) := by
  subst hT
  exact StructAlg.isUnital_of_tensor (unitIndex m) (tensor_zero_left ε) (tensor_zero_right ε)

/-- The algebra of `Blade.tensor ε` is associative. -/
theorem isAssociative (ε : Fin m → R) {T : Tensor (2 ^ m) (2 ^ m) (2 ^ m) R} (hT : T = tensor ε) :
    IsAssociative (StructAlg R T) := by
  subst hT
  exact StructAlg.isAssociative_iff_tensor.2 (tensor_assoc ε)

/-- The algebra of `Blade.tensor ε` is commutative over a ring in which `2 = 0`, where every sign
is `1`. -/
theorem isCommutative_of_two_eq_zero (ε : Fin m → R) {T : Tensor (2 ^ m) (2 ^ m) (2 ^ m) R}
    (hT : T = tensor ε) (h2 : (2 : R) = 0) : IsCommutative (StructAlg R T) := by
  subst hT
  refine StructAlg.isCommutative_iff_tensor.2 fun i j k => ?_
  rw [tensor_comm, CliffordGeometric.neg_one_eq_one_of_two_eq_zero h2, one_pow, one_mul]

/-- The algebra of `Blade.tensor ε` is commutative when there is at most one generator. -/
theorem isCommutative_of_le_one (ε : Fin m → R) (hm : m ≤ 1) {T : Tensor (2 ^ m) (2 ^ m) (2 ^ m) R}
    (hT : T = tensor ε) : IsCommutative (StructAlg R T) := by
  subst hT
  have hswaps : ∀ a b, swaps m a b = 0 := fun a b => by
    rw [swaps, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨s, t⟩ _ ⟨hts, -, -⟩
    have h1 : (t : ℕ) < s := hts
    omega
  refine StructAlg.isCommutative_iff_tensor.2 fun i j k => ?_
  simp only [tensor, sign, hswaps, pow_zero, one_mul, prod_square_comm ε (i : ℕ) (j : ℕ),
    Nat.xor_comm (i : ℕ) (j : ℕ)]

/-- Two blades `e_S` and `e_T` with `|S| |T| + |S ∩ T|` odd, whose common generators square to
`±1`, anticommute, so that the algebra of `Blade.tensor ε` is not commutative over a ring in which
`2 ≠ 0`. -/
theorem not_isCommutative_of_blades (ε : Fin m → R) {T : Tensor (2 ^ m) (2 ^ m) (2 ^ m) R}
    (hT : T = tensor ε) (h2 : (2 : R) ≠ 0) (a b : Fin (2 ^ m))
    (hab : Odd (grade m a * grade m b + grade m ((a : ℕ) &&& (b : ℕ))))
    (hsq : ∀ i : Fin m, (a : ℕ).testBit i → (b : ℕ).testBit i → ε i ^ 2 = 1) :
    ¬IsCommutative (StructAlg R T) := by
  subst hT
  intro h
  have hc := StructAlg.isCommutative_iff_tensor.1 h a b ⟨(a : ℕ) ^^^ (b : ℕ),
    Nat.xor_lt_two_pow a.2 b.2⟩
  rw [tensor_comm, hab.neg_one_pow] at hc
  have hT' : tensor ε b a ⟨(a : ℕ) ^^^ (b : ℕ), Nat.xor_lt_two_pow a.2 b.2⟩ = sign ε b a := by
    simp [tensor, Nat.xor_comm]
  rw [hT', sign_comm ε b a, Nat.and_comm, mul_comm (grade m b), hab.neg_one_pow] at hc
  have hs := sign_sq ε hsq
  apply h2
  linear_combination (sign ε a b) * hc - 2 * hs

/-- The algebra of `Blade.tensor ε` with at least two generators is not commutative over a ring in
which `2 ≠ 0`: `e_1 e_2 = -e_2 e_1`. -/
theorem not_isCommutative (ε : Fin m → R) (hm : 2 ≤ m) {T : Tensor (2 ^ m) (2 ^ m) (2 ^ m) R}
    (hT : T = tensor ε) (h2 : (2 : R) ≠ 0) : ¬IsCommutative (StructAlg R T) := by
  have g0 : grade m ((vector m ⟨0, by omega⟩ : Fin (2 ^ m)) : ℕ) = 1 := grade_two_pow _
  have g1 : grade m ((vector m ⟨1, by omega⟩ : Fin (2 ^ m)) : ℕ) = 1 := grade_two_pow _
  have gand : grade m (((vector m ⟨0, by omega⟩ : Fin (2 ^ m)) : ℕ) &&&
      ((vector m ⟨1, by omega⟩ : Fin (2 ^ m)) : ℕ)) = 0 := by
    have : ((vector m ⟨0, by omega⟩ : Fin (2 ^ m)) : ℕ) &&&
        ((vector m ⟨1, by omega⟩ : Fin (2 ^ m)) : ℕ) = 0 := by
      simp [vector]
    rw [this]
    simp [grade]
  refine not_isCommutative_of_blades ε hT h2 (vector m ⟨0, by omega⟩) (vector m ⟨1, by omega⟩)
    ?_ fun i hi hj => ?_
  · rw [g0, g1, gand]
    decide
  · simp only [vector, Nat.testBit_two_pow, decide_eq_true_eq] at hi hj
    omega

/-- A blade `e_S` containing a generator that squares to `0` satisfies `e_S x e_S = 0` for every
`x`. -/
theorem basis_mul_mul_basis_eq_zero (ε : Fin m → R) {i₀ : Fin m} (hi : ε i₀ = 0) (a : Fin (2 ^ m))
    (ha : (a : ℕ).testBit i₀) (x : StructAlg R (tensor ε)) :
    StructAlg.basis a * x * StructAlg.basis a = 0 := by
  refine StructAlg.ext fun c => ?_
  rw [CliffordGeometric.mul_basis_apply, StructAlg.zero_apply]
  refine sum_eq_zero fun k _ => ?_
  rw [CliffordGeometric.basis_mul_apply, mul_sum]
  refine sum_eq_zero fun j _ => ?_
  by_cases hk : (k : ℕ).testBit i₀
  · simp only [tensor]
    rw [sign_eq_zero ε hk ha hi]
    simp
  · have h0 : tensor ε a j k = 0 := by
      simp only [tensor]
      split_ifs with h
      · have hj : (j : ℕ).testBit i₀ := by
          rw [← h, Nat.testBit_xor, ha] at hk
          simpa using hk
        exact sign_eq_zero ε ha hj hi
      · rfl
    rw [h0]
    ring

/-- The algebra of `Blade.tensor ε` with a generator that squares to `0` is not simple, over every
nonzero commutative ring. -/
theorem not_isSimple (ε : Fin m → R) [Nontrivial R] {i₀ : Fin m} (hi : ε i₀ = 0)
    {T : Tensor (2 ^ m) (2 ^ m) (2 ^ m) R} (hT : T = tensor ε) : ¬IsSimple (StructAlg R T) := by
  subst hT
  exact CliffordGeometric.not_isSimple_of_mul_mul_eq_zero _ (mul_basis_unit ε)
    (StructAlg.mul_assoc_of_tensor (tensor_assoc ε)) _ (basis_ne_zero (vector m i₀))
    (basis_mul_mul_basis_eq_zero ε hi (vector m i₀) (by simp [vector]))

/-- The algebra of `Blade.tensor ε` with a generator that squares to `0` is not semisimple, over
every nonzero commutative ring. -/
theorem not_isSemisimple (ε : Fin m → R) [Nontrivial R] {i₀ : Fin m} (hi : ε i₀ = 0)
    {T : Tensor (2 ^ m) (2 ^ m) (2 ^ m) R} (hT : T = tensor ε)
    (hone : ∀ x : StructAlg R T, StructAlg.basis (unitIndex m) * x = x)
    (hone' : ∀ x : StructAlg R T, x * StructAlg.basis (unitIndex m) = x)
    (hassoc : ∀ x y z : StructAlg R T, x * y * z = x * (y * z)) :
    ¬@IsSemisimple (StructAlg R T) (StructAlg.ring _ hone hone' hassoc) := by
  subst hT
  let _ := StructAlg.ring _ hone hone' hassoc
  exact CliffordGeometric.not_isSemisimple_of_mul_mul_eq_zero _ (basis_ne_zero (vector m i₀))
    (basis_mul_mul_basis_eq_zero ε hi (vector m i₀) (by simp [vector]))

/-- The algebra of `Blade.tensor ε` with a generator `e_i` that squares to `1` is not a division
algebra over a nonzero commutative ring: `(1 + e_i)(1 - e_i) = 1 - e_i^2 = 0`. -/
theorem not_isDivisionAlgebra_of_square_one (ε : Fin m → R) [Nontrivial R] {i : Fin m}
    (hi : ε i = 1) {T : Tensor (2 ^ m) (2 ^ m) (2 ^ m) R} (hT : T = tensor ε) :
    ¬IsDivisionAlgebra (StructAlg R T) := by
  subst hT
  have hvv : (StructAlg.basis (vector m i) * StructAlg.basis (vector m i) :
      StructAlg R (tensor ε)) = StructAlg.basis (unitIndex m) := by
    rw [basis_mul_basis]
    simp only [vector, sign_two_pow_self, hi, one_smul]
    congr 1
    exact Fin.ext (Nat.xor_self _)
  have hne : vector m i ≠ unitIndex m := fun h => by
    have := congrArg Fin.val h
    simp only [vector, unitIndex] at this
    exact absurd this (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos _))
  have hcoord : ∀ (s : R), (StructAlg.basis (unitIndex m) + s • StructAlg.basis (vector m i) :
      StructAlg R (tensor ε)) (unitIndex m) = 1 := fun s => by
    rw [StructAlg.add_apply, StructAlg.smul_apply, StructAlg.basis_apply, StructAlg.basis_apply,
      ite_eq_left rfl, ite_eq_right hne, mul_zero, add_zero]
  refine CliffordGeometric.not_isDivisionAlgebra_of_mul_eq_zero
    (x := StructAlg.basis (unitIndex m) + (1 : R) • StructAlg.basis (vector m i))
    (y := StructAlg.basis (unitIndex m) + (-1 : R) • StructAlg.basis (vector m i))
    (fun h => one_ne_zero ((hcoord 1).symm.trans (by rw [h, StructAlg.zero_apply])))
    (fun h => one_ne_zero ((hcoord (-1)).symm.trans (by rw [h, StructAlg.zero_apply]))) ?_
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, basis_unit_mul, mul_basis_unit, hvv]
  module

/-- The algebra of `Blade.tensor ε` with a generator `e_i` that squares to `0` is not a division
algebra over a nonzero commutative ring, since `e_i e_i = 0`. -/
theorem not_isDivisionAlgebra_of_square_zero (ε : Fin m → R) [Nontrivial R] {i : Fin m}
    (hi : ε i = 0) {T : Tensor (2 ^ m) (2 ^ m) (2 ^ m) R} (hT : T = tensor ε) :
    ¬IsDivisionAlgebra (StructAlg R T) := by
  subst hT
  have h := basis_mul_mul_basis_eq_zero ε hi (vector m i) (by simp [vector])
    (StructAlg.basis (unitIndex m))
  rw [mul_basis_unit] at h
  exact CliffordGeometric.not_isDivisionAlgebra_of_mul_eq_zero (basis_ne_zero _) (basis_ne_zero _) h

section Field

variable {F : Type*} [Field F]

/-- The algebra of `Blade.tensor ε` is Frobenius over every field: the coefficient `φ(x)` of the
pseudoscalar `e_{1, …, m}` pairs each blade `e_S` with its complement to `±1`, so that `φ(xy) = 0`
for every `y` forces `x = 0`. -/
theorem isFrobenius (ε : Fin m → F) {T : Tensor (2 ^ m) (2 ^ m) (2 ^ m) F} (hT : T = tensor ε) :
    IsFrobenius F (StructAlg F T) := by
  subst hT
  let φ : StructAlg F (tensor ε) →ₗ[F] F :=
    (LinearMap.proj (topIndex m)).comp StructAlg.equivFun.toLinearMap
  have hφ : ∀ x, φ x = x (topIndex m) := fun x => rfl
  refine isFrobenius_of_left φ fun a ha => StructAlg.ext fun k => ?_
  let kc : Fin (2 ^ m) := ⟨(2 ^ m - 1) ^^^ (k : ℕ), Nat.xor_lt_two_pow (topIndex m).2 k.2⟩
  have h := ha (StructAlg.basis kc)
  rw [hφ, mul_basis_apply] at h
  have hk : (⟨(topIndex m : ℕ) ^^^ (kc : ℕ), Nat.xor_lt_two_pow (topIndex m).2 kc.2⟩ :
      Fin (2 ^ m)) = k := Fin.ext (by simp [kc, topIndex, ← Nat.xor_assoc])
  rw [hk] at h
  have hs : sign ε (k : ℕ) (kc : ℕ) ≠ 0 := by
    rw [sign_of_disjoint ε (testBit_xor_top_and (k : ℕ))]
    exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  have hkk : ((topIndex m : ℕ) ^^^ (kc : ℕ)) = k := congrArg Fin.val hk
  rw [hkk] at h
  rw [StructAlg.zero_apply]
  exact (mul_eq_zero.1 h).resolve_left hs

/-- For an even number of generators, none of which squares to `0`, the algebra of
`Blade.tensor ε` is simple over every field in which `2 ≠ 0`. -/
theorem isSimple_of_even (ε : Fin m → F) (hε : ∀ i, ε i ≠ 0) (hm : Even m) (h2 : (2 : F) ≠ 0)
    {T : Tensor (2 ^ m) (2 ^ m) (2 ^ m) F} (hT : T = tensor ε) : IsSimple (StructAlg F T) := by
  subst hT
  have : Nontrivial (StructAlg F (tensor ε)) := ⟨⟨_, 0, basis_ne_zero (unitIndex m)⟩⟩
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_cases hI : ∀ x ∈ I, x = 0
  · left
    exact TwoSidedIdeal.ext fun x => ⟨fun hx => (TwoSidedIdeal.mem_bot _).2 (hI x hx),
      fun hx => by rw [(TwoSidedIdeal.mem_bot _).1 hx]; exact I.zero_mem⟩
  · right
    push Not at hI
    obtain ⟨x, hx, hx0⟩ := hI
    obtain ⟨α, hα, hαI⟩ := exists_smul_unit_mem_of_even ε hε hm h2 (I : Set _)
      (fun _ _ hx hy => I.sub_mem hx hy) (fun a _ hx => I.mul_mem_left a _ hx)
      (fun _ a hx => I.mul_mem_right _ a hx) hx hx0
    have he : StructAlg.basis (unitIndex m) ∈ I := by
      have := I.mul_mem_left (α⁻¹ • StructAlg.basis (unitIndex m)) _ hαI
      rwa [smul_mul_assoc, basis_unit_mul, smul_smul, inv_mul_cancel₀ hα, one_smul] at this
    refine eq_top_iff.2 fun z _ => ?_
    have := I.mul_mem_left z _ he
    rwa [mul_basis_unit] at this

/-- `(α e_∅ + β ω)(α e_∅ - β ω) = (α^2 - β^2 u) e_∅` for the pseudoscalar `ω`, where
`ω^2 = u e_∅`. -/
theorem unit_add_top_mul_unit_sub_top (ε : Fin m → F) (α β : F) :
    (α • StructAlg.basis (unitIndex m) + β • StructAlg.basis (topIndex m)) *
        (α • StructAlg.basis (unitIndex m) - β • StructAlg.basis (topIndex m)) =
      (α ^ 2 - β ^ 2 * sign ε (2 ^ m - 1) (2 ^ m - 1)) •
        (StructAlg.basis (unitIndex m) : StructAlg F (tensor ε)) := by
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, basis_unit_mul, mul_basis_unit,
    basis_top_mul_basis_top, smul_smul]
  module

/-- `(α e_∅ + β ω)^2 = (α^2 + β^2 u) e_∅ + 2αβ ω` for the pseudoscalar `ω`, where
`ω^2 = u e_∅`. -/
theorem unit_add_top_mul_self (ε : Fin m → F) (α β : F) :
    (α • StructAlg.basis (unitIndex m) + β • StructAlg.basis (topIndex m)) *
        (α • StructAlg.basis (unitIndex m) + β • StructAlg.basis (topIndex m)) =
      (α ^ 2 + β ^ 2 * sign ε (2 ^ m - 1) (2 ^ m - 1)) •
        (StructAlg.basis (unitIndex m) : StructAlg F (tensor ε)) +
        (2 * α * β) • StructAlg.basis (topIndex m) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, basis_unit_mul, mul_basis_unit,
    basis_top_mul_basis_top, smul_smul]
  module

/-- For an odd number of generators, none of which squares to `0`, the algebra of
`Blade.tensor ε` is simple over every field in which `2 ≠ 0` and the square `u` of the pseudoscalar
is not a square. -/
theorem isSimple_of_odd (ε : Fin m → F) (hε : ∀ i, ε i ≠ 0) (hm : Odd m) (h2 : (2 : F) ≠ 0)
    (hu : ∀ a : F, a ^ 2 ≠ sign ε (2 ^ m - 1) (2 ^ m - 1)) {T : Tensor (2 ^ m) (2 ^ m) (2 ^ m) F}
    (hT : T = tensor ε) : IsSimple (StructAlg F T) := by
  subst hT
  have : Nontrivial (StructAlg F (tensor ε)) := ⟨⟨_, 0, basis_ne_zero (unitIndex m)⟩⟩
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_cases hI : ∀ x ∈ I, x = 0
  · left
    exact TwoSidedIdeal.ext fun x => ⟨fun hx => (TwoSidedIdeal.mem_bot _).2 (hI x hx),
      fun hx => by rw [(TwoSidedIdeal.mem_bot _).1 hx]; exact I.zero_mem⟩
  · right
    push Not at hI
    obtain ⟨x, hx, hx0⟩ := hI
    obtain ⟨α, β, hα, hαI⟩ := exists_smul_unit_add_mem_of_odd ε hε hm h2 (I : Set _)
      (fun _ _ hx hy => I.sub_mem hx hy) (fun a _ hx => I.mul_mem_left a _ hx)
      (fun _ a hx => I.mul_mem_right _ a hx) hx hx0
    have hN : α ^ 2 - β ^ 2 * sign ε (2 ^ m - 1) (2 ^ m - 1) ≠ 0 := by
      intro hN
      by_cases hβ : β = 0
      · rw [hβ] at hN
        exact hα (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination hN))
      · exact hu (α / β) (by field_simp; linear_combination hN)
    have hNI := I.mul_mem_right _ (α • StructAlg.basis (unitIndex m) -
      β • StructAlg.basis (topIndex m)) hαI
    rw [unit_add_top_mul_unit_sub_top] at hNI
    have he : StructAlg.basis (unitIndex m) ∈ I := by
      have := I.mul_mem_left ((α ^ 2 - β ^ 2 * sign ε (2 ^ m - 1) (2 ^ m - 1))⁻¹ •
        StructAlg.basis (unitIndex m)) _ hNI
      rwa [smul_mul_assoc, basis_unit_mul, smul_smul, inv_mul_cancel₀ hN, one_smul] at this
    refine eq_top_iff.2 fun z _ => ?_
    have := I.mul_mem_left z _ he
    rwa [mul_basis_unit] at this

/-- For an odd number of generators, none of which squares to `0`, the algebra of
`Blade.tensor ε` is semisimple over every field in which `2 ≠ 0`. Its Jacobson radical `J` is
zero: a nonzero `J` would contain `z := α e_∅ + β ω` with `α ≠ 0`, and then either
`z(α e_∅ - β ω)` would be a nonzero multiple of the identity, or `z^2 = 2αz` and
`1 - (2α)^{-1} z` would be an idempotent other than `1` with a left inverse. -/
theorem isSemisimple_of_odd (ε : Fin m → F) (hε : ∀ i, ε i ≠ 0) (hm : Odd m) (h2 : (2 : F) ≠ 0)
    {T : Tensor (2 ^ m) (2 ^ m) (2 ^ m) F} (hT : T = tensor ε)
    (hone : ∀ x : StructAlg F T, StructAlg.basis (unitIndex m) * x = x)
    (hone' : ∀ x : StructAlg F T, x * StructAlg.basis (unitIndex m) = x)
    (hassoc : ∀ x y z : StructAlg F T, x * y * z = x * (y * z)) :
    @IsSemisimple (StructAlg F T) (StructAlg.ring _ hone hone' hassoc) := by
  subst hT
  let _ := StructAlg.ring _ hone hone' hassoc
  have : Nontrivial (StructAlg F (tensor ε)) := ⟨⟨_, 0, basis_ne_zero (unitIndex m)⟩⟩
  have : IsArtinianRing (StructAlg F (tensor ε)) := IsArtinianRing.of_finite F _
  have h1 : (1 : StructAlg F (tensor ε)) = StructAlg.basis (unitIndex m) := rfl
  rw [IsSemisimple, IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  by_contra hx0
  set J := Ring.jacobson (StructAlg F (tensor ε))
  obtain ⟨α, β, hα, hzJ⟩ := exists_smul_unit_add_mem_of_odd ε hε hm h2 (J : Set _)
    (fun _ _ hx hy => J.sub_mem hx hy) (fun a _ hx => J.mul_mem_left a hx)
    (fun _ a hx => J.mul_mem_right a hx) hx hx0
  set u := sign ε (2 ^ m - 1) (2 ^ m - 1)
  set z : StructAlg F (tensor ε) :=
    α • StructAlg.basis (unitIndex m) + β • StructAlg.basis (topIndex m) with hzdef
  have htop : unitIndex m ≠ topIndex m := fun h => by
    have := congrArg Fin.val h
    simp only [unitIndex, topIndex] at this
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hm.pos
    omega
  have hz0 : z (unitIndex m) = α := by
    rw [hzdef, StructAlg.add_apply, StructAlg.smul_apply, StructAlg.smul_apply,
      StructAlg.basis_apply, StructAlg.basis_apply, ite_eq_left rfl, ite_eq_right (Ne.symm htop),
      mul_one, mul_zero, add_zero]
  by_cases hN : α ^ 2 - β ^ 2 * u = 0
  · -- `z^2 = 2αz`, and `f := 1 - (2α)⁻¹ z` is an idempotent with a left inverse
    have hzz : z * z = (2 * α) • z := by
      change (α • StructAlg.basis (unitIndex m) + β • StructAlg.basis (topIndex m)) *
        (α • StructAlg.basis (unitIndex m) + β • StructAlg.basis (topIndex m)) = _
      rw [unit_add_top_mul_self]
      have hu' : β ^ 2 * u = α ^ 2 := by linear_combination -hN
      rw [hu']
      simp only [z, smul_add, smul_smul]
      congr 2
      ring
    have h2α : 2 * α ≠ 0 := mul_ne_zero h2 hα
    set f := 1 - (2 * α)⁻¹ • z with hfdef
    have hcz : ((2 * α)⁻¹ • z) * ((2 * α)⁻¹ • z) = (2 * α)⁻¹ • z := by
      rw [smul_mul_assoc, mul_smul_comm, hzz, smul_smul, smul_smul]
      congr 1
      field_simp
    have hff : f * f = f := by
      rw [hfdef, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hcz]
      abel
    have hzJ' : z ∈ (⊥ : Ideal (StructAlg F (tensor ε))).jacobson := by
      rw [Ideal.jacobson_bot]
      exact hzJ
    obtain ⟨w, hw⟩ := Ideal.mem_jacobson_iff.1 hzJ' (-(2 * α)⁻¹ • 1)
    rw [Submodule.mem_bot] at hw
    have hwf : w * f = 1 := by
      have : w * f = w * (-(2 * α)⁻¹ • 1) * z + w := by
        rw [hfdef, mul_sub, mul_one, mul_smul_comm, neg_smul, mul_neg, mul_smul_comm, mul_one,
          neg_mul, smul_mul_assoc]
        abel
      rw [this]
      exact sub_eq_zero.1 hw
    have hf1 : f = 1 := by
      calc f = w * f * f := by rw [hwf, one_mul]
        _ = w * (f * f) := _root_.mul_assoc _ _ _
        _ = 1 := by rw [hff, hwf]
    have hz : (2 * α)⁻¹ • z = 0 := sub_eq_self.1 hf1
    have := congrArg (fun v : StructAlg F (tensor ε) => v (unitIndex m)) hz
    simp only [StructAlg.smul_apply, StructAlg.zero_apply, hz0] at this
    exact h2α ((mul_eq_zero.1 this).resolve_right hα |> inv_eq_zero.1)
  · -- `z(α e_∅ - β ω)` is a nonzero multiple of the identity
    have hNJ := J.mul_mem_right (α • StructAlg.basis (unitIndex m) -
      β • StructAlg.basis (topIndex m)) hzJ
    have hNJ' : (α ^ 2 - β ^ 2 * u) • StructAlg.basis (unitIndex m) ∈ J := by
      have := unit_add_top_mul_unit_sub_top ε α β
      exact this ▸ hNJ
    have h1J : (1 : StructAlg F (tensor ε)) ∈ J := by
      have := J.mul_mem_left ((α ^ 2 - β ^ 2 * u)⁻¹ • StructAlg.basis (unitIndex m)) hNJ'
      rwa [smul_mul_assoc, basis_unit_mul, smul_smul, inv_mul_cancel₀ hN, one_smul] at this
    exact (Ring.jacobson_lt_top (R := StructAlg F (tensor ε))).ne ((Ideal.eq_top_iff_one _).2 h1J)

end Field

/-! ### Local algebras -/

/-- The coordinates of a product vanish below the sum of the weights below which the coordinates
of the factors vanish, when the product does not lower weights. -/
theorem mul_apply_eq_zero_of_weight {d : ℕ} {T : Tensor d d d R} (w : Fin d → ℕ)
    (hT : ∀ i j k, T i j k ≠ 0 → w i + w j ≤ w k) {y z : StructAlg R T} {a b : ℕ}
    (hy : ∀ k, w k < a → y k = 0) (hz : ∀ k, w k < b → z k = 0) (k : Fin d) (hk : w k < a + b) :
    (y * z) k = 0 := by
  rw [StructAlg.mul_apply]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hij : T i j k = 0
  · rw [hij, zero_mul, zero_mul]
  · have hle := hT i j k hij
    by_cases hi : w i < a
    · rw [hy i hi, mul_zero, zero_mul]
    · rw [hz j (by omega), mul_zero]

/-- A unital associative algebra `StructAlg F T` over a field is local when its basis carries
weights that the product does not lower and that vanish only at the identity `e_{i₀}`: an
element without `e_{i₀}` is nilpotent, so an element whose coordinate at `e_{i₀}` is nonzero is a
unit, and of `a` and `1 - a` one has a nonzero coordinate at `e_{i₀}`. -/
theorem isLocal_of_weight {F : Type*} [Field F] {d : ℕ} {T : Tensor d d d F} (i₀ : Fin d)
    (hone : ∀ x : StructAlg F T, StructAlg.basis i₀ * x = x)
    (hone' : ∀ x : StructAlg F T, x * StructAlg.basis i₀ = x)
    (hassoc : ∀ x y z : StructAlg F T, x * y * z = x * (y * z)) (w : Fin d → ℕ)
    (hw : ∀ k, w k = 0 → k = i₀) (hT : ∀ i j k, T i j k ≠ 0 → w i + w j ≤ w k) :
    @IsLocal (StructAlg F T) (StructAlg.ring _ hone hone' hassoc).toSemiring := by
  let _ := StructAlg.ring _ hone hone' hassoc
  have : Nontrivial (StructAlg F T) := ⟨⟨_, 0, basis_ne_zero i₀⟩⟩
  have h1 : ∀ k, (1 : StructAlg F T) k = if i₀ = k then 1 else 0 := StructAlg.basis_apply i₀
  have hpow : ∀ n : StructAlg F T, n i₀ = 0 → ∀ j k, w k < j + 1 → (n ^ (j + 1)) k = 0 := by
    intro n hn j
    induction j with
    | zero =>
      intro k hk
      rw [zero_add, pow_one, hw k (by omega)]
      exact hn
    | succ j ih =>
      intro k hk
      rw [pow_succ]
      exact mul_apply_eq_zero_of_weight w hT ih
        (fun k hk' => by rw [hw k (by omega)]; exact hn) k hk
  have hnil : ∀ n : StructAlg F T, n i₀ = 0 → IsNilpotent n := fun n hn =>
    ⟨∑ k, w k + 1, StructAlg.ext fun k => by
      rw [hpow n hn _ k (Nat.lt_succ_of_le (single_le_sum (fun _ _ => Nat.zero_le _)
        (mem_univ k))), StructAlg.zero_apply]⟩
  have hunit : ∀ x : StructAlg F T, x i₀ ≠ 0 → IsUnit x := by
    intro x hx
    have hn : ((x i₀)⁻¹ • x - 1 : StructAlg F T) i₀ = 0 := by
      change (x i₀)⁻¹ * x i₀ - (1 : StructAlg F T) i₀ = 0
      rw [h1, ite_eq_left rfl, inv_mul_cancel₀ hx, sub_self]
    have hu := (hnil _ hn).isUnit_one_add
    rw [add_sub_cancel] at hu
    have hc : IsUnit (x i₀ • (1 : StructAlg F T)) :=
      ⟨⟨x i₀ • 1, (x i₀)⁻¹ • 1, by rw [smul_mul_smul_comm, one_mul, mul_inv_cancel₀ hx, one_smul],
        by rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hx, one_smul]⟩, rfl⟩
    have hx' : x = (x i₀ • 1) * ((x i₀)⁻¹ • x) := by
      rw [smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ hx, one_smul]
    rw [hx']
    exact hc.mul hu
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases ha : a i₀ = 0
  · right
    apply hunit
    change (1 : StructAlg F T) i₀ - a i₀ ≠ 0
    rw [h1, ite_eq_left rfl, ha, sub_zero]
    exact one_ne_zero
  · left
    exact hunit a ha

/-- The grade of the union of two blades without a common generator is the sum of their
grades. -/
theorem grade_xor_of_disjoint {a b : ℕ} (h : ∀ s : Fin m, ¬(a.testBit s ∧ b.testBit s)) :
    grade m (a ^^^ b) = grade m a + grade m b := by
  simp only [grade, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  have := h s
  rw [Nat.testBit_xor]
  cases ha : a.testBit s <;> cases hb : b.testBit s <;> simp_all

/-- The only blade of grade `0` is `e_∅`. -/
theorem eq_zero_of_grade_eq_zero {k : ℕ} (hk : k < 2 ^ m) (h : grade m k = 0) : k = 0 := by
  rw [grade, card_eq_zero, filter_eq_empty_iff] at h
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.zero_testBit]
  by_cases hj : j < m
  · simpa using h (mem_univ ⟨j, hj⟩)
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hk (Nat.pow_le_pow_right two_pos (not_lt.1 hj)))

/-- In the exterior algebra, whose generators square to `0`, the product does not lower the
grade: a nonzero structure constant `e_S e_T = ± e_U` has `|S| + |T| = |U|`. -/
theorem grade_add_le_of_tensor_ne_zero (i j k : Fin (2 ^ m))
    (h : tensor (fun _ : Fin m => (0 : R)) i j k ≠ 0) : grade m i + grade m j ≤ grade m k := by
  simp only [tensor] at h
  by_cases hk : (i : ℕ) ^^^ (j : ℕ) = k
  · rw [ite_eq_left hk] at h
    rw [← hk, grade_xor_of_disjoint]
    rintro s ⟨hi, hj⟩
    exact h (sign_eq_zero _ hi hj rfl)
  · exact absurd (ite_eq_right hk) h

/-- The parity of the digits of `a` is its grade modulo `2`. -/
theorem parity_eq_grade (m a : ℕ) : parity m a = (grade m a : ZMod 2) := by
  rw [parity, sum_boole, grade]

/-! ### The properties of the algebra of `Blade.evenTensor ε` -/

/-- The structure constants of the even subalgebra are those of the whole algebra at the blades
of even grade. -/
theorem evenTensor_eq (ε : Fin m → R) (a b c : Fin (2 ^ (m - 1))) :
    evenTensor ε a b c = tensor ε (evenIndex m a) (evenIndex m b) (evenIndex m c) :=
  rfl

/-- The index `0` of the blade `e_∅` among the blades of even grade. -/
def evenUnitIndex (m : ℕ) : Fin (2 ^ (m - 1)) :=
  ⟨0, Nat.two_pow_pos _⟩

/-- The index among the blades of even grade of a blade `e_S` of even grade with index `a`. -/
def evenOf {m a : ℕ} (ha : a < 2 ^ m) : Fin (2 ^ (m - 1)) :=
  ⟨a / 2, div_two_lt ha⟩

/-- The blade with index `evenOf ha` among the blades of even grade is `e_S` when `|S|` is
even. -/
theorem even_evenOf {m a : ℕ} (ha : a < 2 ^ m) (hp : parity m a = 0) :
    even m (evenOf ha : ℕ) = a :=
  even_div_two_of_parity ha hp

/-- The blade `e_∅` is a left identity of the even subalgebra. -/
theorem basis_evenUnit_mul (ε : Fin m → R) (x : StructAlg R (evenTensor ε)) :
    StructAlg.basis (evenUnitIndex m) * x = x :=
  StructAlg.basis_mul_of_tensor (evenTensor_zero_left ε) x

/-- The blade `e_∅` is a right identity of the even subalgebra. -/
theorem mul_basis_evenUnit (ε : Fin m → R) (x : StructAlg R (evenTensor ε)) :
    x * StructAlg.basis (evenUnitIndex m) = x :=
  StructAlg.mul_basis_of_tensor (evenTensor_zero_right ε) x

/-- The even subalgebra is unital, with identity `e_∅`. -/
theorem isUnital_even (ε : Fin m → R) {T : Tensor (2 ^ (m - 1)) (2 ^ (m - 1)) (2 ^ (m - 1)) R}
    (hT : T = evenTensor ε) : Properties.IsUnital (StructAlg R T) := by
  subst hT
  exact StructAlg.isUnital_of_tensor (evenUnitIndex m) (evenTensor_zero_left ε)
    (evenTensor_zero_right ε)

/-- The even subalgebra is associative. -/
theorem isAssociative_even (ε : Fin m → R)
    {T : Tensor (2 ^ (m - 1)) (2 ^ (m - 1)) (2 ^ (m - 1)) R} (hT : T = evenTensor ε) :
    IsAssociative (StructAlg R T) := by
  subst hT
  exact StructAlg.isAssociative_iff_tensor.2 (evenTensor_assoc ε)

/-- The even subalgebra is commutative over a ring in which `2 = 0`. -/
theorem isCommutative_even_of_two_eq_zero (ε : Fin m → R)
    {T : Tensor (2 ^ (m - 1)) (2 ^ (m - 1)) (2 ^ (m - 1)) R} (hT : T = evenTensor ε)
    (h2 : (2 : R) = 0) : IsCommutative (StructAlg R T) := by
  subst hT
  refine StructAlg.isCommutative_iff_tensor.2 fun i j k => ?_
  rw [evenTensor_eq, evenTensor_eq, tensor_comm, CliffordGeometric.neg_one_eq_one_of_two_eq_zero h2,
    one_pow, one_mul]

/-- The even subalgebra of the exterior algebra, whose generators square to `0`, is commutative:
blades of even grade without a common generator commute, since `N(S, T) + N(T, S) = |S| |T|` is
even, and the product of two blades with a common generator is `0`. -/
theorem isCommutative_evenExterior {T : Tensor (2 ^ (m - 1)) (2 ^ (m - 1)) (2 ^ (m - 1)) R}
    (hT : T = evenTensor fun _ : Fin m => (0 : R)) : IsCommutative (StructAlg R T) := by
  subst hT
  refine StructAlg.isCommutative_iff_tensor.2 fun i j k => ?_
  by_cases hd : ∃ s : Fin m, (even m i).testBit s ∧ (even m j).testBit s
  · obtain ⟨s, hi, hj⟩ := hd
    simp only [evenTensor]
    rw [sign_eq_zero _ hi hj rfl, sign_eq_zero _ hj hi rfl, ite_self, ite_self]
  · push Not at hd
    have hand : grade m (even m i &&& even m j) = 0 := by
      rw [grade, card_eq_zero, filter_eq_empty_iff]
      intro s _ hs
      rw [Nat.testBit_and, Bool.and_eq_true] at hs
      exact hd s hs.1 hs.2
    have hev : ∀ k : Fin (2 ^ (m - 1)), Even (grade m (even m k)) := fun k =>
      (ZMod.natCast_eq_zero_iff_even).1 (by rw [← parity_eq_grade]; exact parity_even k.2)
    have hval : ∀ k : Fin (2 ^ (m - 1)), ((evenIndex m k : Fin (2 ^ m)) : ℕ) = even m k :=
      fun k => rfl
    rw [evenTensor_eq, evenTensor_eq, tensor_comm, hval, hval, hand, add_zero,
      ((hev i).mul_right _).neg_one_pow, one_mul]

/-- Two blades `e_S` and `e_T` with `|S| |T| + |S ∩ T|` odd, whose common generators square to
`±1`, anticommute over a ring in which `2 ≠ 0`: the structure constants of `e_S e_T` and `e_T e_S`
at `e_{S △ T}` differ. -/
theorem tensor_ne_tensor (ε : Fin m → R) (h2 : (2 : R) ≠ 0) (a b c : Fin (2 ^ m))
    (hc : (c : ℕ) = (a : ℕ) ^^^ (b : ℕ))
    (hab : Odd (grade m a * grade m b + grade m ((a : ℕ) &&& (b : ℕ))))
    (hsq : ∀ i : Fin m, (a : ℕ).testBit i → (b : ℕ).testBit i → ε i ^ 2 = 1) :
    tensor ε a b c ≠ tensor ε b a c := by
  intro hc'
  rw [tensor_comm, hab.neg_one_pow] at hc'
  have hT' : tensor ε b a c = sign ε b a := by
    simp [tensor, hc, Nat.xor_comm]
  rw [hT', sign_comm ε b a, Nat.and_comm, mul_comm (grade m b), hab.neg_one_pow] at hc'
  have hs := sign_sq ε hsq
  apply h2
  linear_combination (sign ε a b) * hc' - 2 * hs

/-- The grade of `e_{i,k}` is `2` for distinct generators. -/
theorem grade_pair {i k : Fin m} (hik : i ≠ k) : grade m (2 ^ (i : ℕ) ||| 2 ^ (k : ℕ)) = 2 := by
  rw [grade, card_eq_two]
  refine ⟨i, k, hik, Finset.ext fun s => ?_⟩
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Nat.testBit_or,
    Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
  constructor <;> rintro (h | h) <;> omega

/-- The common generators of `e_{i,k}` and `e_{j,k}` for distinct `i` and `j`: their
intersection is `e_k`. -/
theorem pair_and_pair {i j : Fin m} (k : Fin m) (hij : i ≠ j) :
    (2 ^ (i : ℕ) ||| 2 ^ (k : ℕ)) &&& (2 ^ (j : ℕ) ||| 2 ^ (k : ℕ)) = 2 ^ (k : ℕ) := by
  refine Nat.eq_of_testBit_eq fun t => ?_
  have hij' : (i : ℕ) ≠ j := Fin.val_ne_of_ne hij
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hit : (i : ℕ) = t <;> by_cases hjt : (j : ℕ) = t <;> by_cases hkt : (k : ℕ) = t <;>
    simp [hit, hjt, hkt]
  omega

/-- For three distinct generators `e_i`, `e_j`, `e_k`, where `e_k` squares to `±1`, the even
subalgebra is not commutative over a ring in which `2 ≠ 0`: `e_{i,k}` and `e_{j,k}`
anticommute. -/
theorem not_isCommutative_even (ε : Fin m → R)
    {T : Tensor (2 ^ (m - 1)) (2 ^ (m - 1)) (2 ^ (m - 1)) R} (hT : T = evenTensor ε)
    (h2 : (2 : R) ≠ 0) {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hk : ε k ^ 2 = 1) : ¬IsCommutative (StructAlg R T) := by
  subst hT
  have hlt : ∀ i k : Fin m, 2 ^ (i : ℕ) ||| 2 ^ (k : ℕ) < 2 ^ m := fun i k =>
    Nat.or_lt_two_pow (Nat.pow_lt_pow_right one_lt_two i.2) (Nat.pow_lt_pow_right one_lt_two k.2)
  have hpar : ∀ {i k : Fin m}, i ≠ k → parity m (2 ^ (i : ℕ) ||| 2 ^ (k : ℕ)) = 0 := fun h => by
    rw [parity_eq_grade, grade_pair h]
    rfl
  let a := evenOf (hlt i k)
  let b := evenOf (hlt j k)
  obtain ⟨c, hc⟩ := exists_even_eq_xor a b
  have ha : even m a = 2 ^ (i : ℕ) ||| 2 ^ (k : ℕ) := even_evenOf _ (hpar hik)
  have hb : even m b = 2 ^ (j : ℕ) ||| 2 ^ (k : ℕ) := even_evenOf _ (hpar hjk)
  intro h
  have hcomm := StructAlg.isCommutative_iff_tensor.1 h a b c
  rw [evenTensor_eq, evenTensor_eq] at hcomm
  have hval : ∀ k : Fin (2 ^ (m - 1)), ((evenIndex m k : Fin (2 ^ m)) : ℕ) = even m k :=
    fun k => rfl
  refine tensor_ne_tensor ε h2 (evenIndex m a) (evenIndex m b) (evenIndex m c) hc ?_ ?_ hcomm
  · rw [hval, hval, ha, hb, grade_pair hik, grade_pair hjk, pair_and_pair k hij, grade_two_pow]
    decide
  · intro s hs hs'
    rw [hval, ha] at hs
    rw [hval, hb] at hs'
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hs hs'
    have : s = k := by
      rcases hs with hs | hs <;> rcases hs' with hs' | hs'
      · exact absurd (hs.trans hs'.symm) (Fin.val_ne_of_ne hij)
      · exact Fin.ext hs'.symm
      · exact Fin.ext hs.symm
      · exact Fin.ext hs.symm
    rw [this]
    exact hk

/-- A blade `e_S` of even grade containing a generator that squares to `0` satisfies
`e_S x e_S = 0` for every `x` of the even subalgebra. -/
theorem basis_mul_mul_basis_eq_zero_even (ε : Fin m → R) {i₀ : Fin m} (hi : ε i₀ = 0)
    (a : Fin (2 ^ (m - 1))) (ha : (even m a).testBit i₀) (x : StructAlg R (evenTensor ε)) :
    StructAlg.basis a * x * StructAlg.basis a = 0 := by
  refine StructAlg.ext fun c => ?_
  rw [CliffordGeometric.mul_basis_apply, StructAlg.zero_apply]
  refine sum_eq_zero fun k _ => ?_
  rw [CliffordGeometric.basis_mul_apply, mul_sum]
  refine sum_eq_zero fun j _ => ?_
  by_cases hk : (even m k).testBit i₀
  · simp only [evenTensor]
    rw [sign_eq_zero ε hk ha hi]
    simp
  · have h0 : evenTensor ε a j k = 0 := by
      simp only [evenTensor]
      split_ifs with h
      · have hj : (even m j).testBit i₀ := by
          rw [← h, Nat.testBit_xor, ha] at hk
          simpa using hk
        exact sign_eq_zero ε ha hj hi
      · rfl
    rw [h0]
    ring

/-- The even subalgebra with a blade of even grade containing a generator that squares to `0` is
not simple, over every nonzero commutative ring. -/
theorem not_isSimple_even (ε : Fin m → R) [Nontrivial R] {i₀ : Fin m} (hi : ε i₀ = 0)
    (a : Fin (2 ^ (m - 1))) (ha : (even m a).testBit i₀)
    {T : Tensor (2 ^ (m - 1)) (2 ^ (m - 1)) (2 ^ (m - 1)) R} (hT : T = evenTensor ε) :
    ¬IsSimple (StructAlg R T) := by
  subst hT
  exact CliffordGeometric.not_isSimple_of_mul_mul_eq_zero _ (mul_basis_evenUnit ε)
    (StructAlg.mul_assoc_of_tensor (evenTensor_assoc ε)) _ (basis_ne_zero a)
    (basis_mul_mul_basis_eq_zero_even ε hi a ha)

/-- The even subalgebra with a blade of even grade containing a generator that squares to `0` is
not semisimple, over every nonzero commutative ring. -/
theorem not_isSemisimple_even (ε : Fin m → R) [Nontrivial R] {i₀ : Fin m} (hi : ε i₀ = 0)
    (a : Fin (2 ^ (m - 1))) (ha : (even m a).testBit i₀)
    {T : Tensor (2 ^ (m - 1)) (2 ^ (m - 1)) (2 ^ (m - 1)) R} (hT : T = evenTensor ε)
    (hone : ∀ x : StructAlg R T, StructAlg.basis (evenUnitIndex m) * x = x)
    (hone' : ∀ x : StructAlg R T, x * StructAlg.basis (evenUnitIndex m) = x)
    (hassoc : ∀ x y z : StructAlg R T, x * y * z = x * (y * z)) :
    ¬@IsSemisimple (StructAlg R T) (StructAlg.ring _ hone hone' hassoc) := by
  subst hT
  let _ := StructAlg.ring _ hone hone' hassoc
  exact CliffordGeometric.not_isSemisimple_of_mul_mul_eq_zero _ (basis_ne_zero a)
    (basis_mul_mul_basis_eq_zero_even ε hi a ha)

/-- The even subalgebra with a blade `e_S` of even grade containing a generator that squares to
`0` is not a division algebra over a nonzero commutative ring, since `e_S e_S = 0`. -/
theorem not_isDivisionAlgebra_even (ε : Fin m → R) [Nontrivial R] {i₀ : Fin m} (hi : ε i₀ = 0)
    (a : Fin (2 ^ (m - 1))) (ha : (even m a).testBit i₀)
    {T : Tensor (2 ^ (m - 1)) (2 ^ (m - 1)) (2 ^ (m - 1)) R} (hT : T = evenTensor ε) :
    ¬IsDivisionAlgebra (StructAlg R T) := by
  subst hT
  have h := basis_mul_mul_basis_eq_zero_even ε hi a ha (StructAlg.basis (evenUnitIndex m))
  rw [mul_basis_evenUnit] at h
  exact CliffordGeometric.not_isDivisionAlgebra_of_mul_eq_zero (basis_ne_zero _) (basis_ne_zero _) h

/-- In the even subalgebra of the exterior algebra the product does not lower the grade. -/
theorem grade_add_le_of_evenTensor_ne_zero (i j k : Fin (2 ^ (m - 1)))
    (h : evenTensor (fun _ : Fin m => (0 : R)) i j k ≠ 0) :
    grade m (even m i) + grade m (even m j) ≤ grade m (even m k) :=
  grade_add_le_of_tensor_ne_zero (evenIndex m i) (evenIndex m j) (evenIndex m k) h

/-- The only blade of even grade with grade `0` is `e_∅`. -/
theorem eq_evenUnitIndex_of_grade_eq_zero (k : Fin (2 ^ (m - 1))) (h : grade m (even m k) = 0) :
    k = evenUnitIndex m := by
  have h0 := eq_zero_of_grade_eq_zero (even_lt k.2) h
  apply Fin.ext
  rw [evenUnitIndex]
  exact even_injective (h0.trans even_zero.symm)

end Blade

end Catalogue
