import Catalogue.CayleyDicksonAlgebras

/-! The Cayley-Dickson loops: O000007 (Cayley-Dickson loops).

The loop `Q_n` consists of the `2^(n+1)` signed basis elements `ε e_i` of the Cayley-Dickson
algebra `A_n` over the integers, with `ε ∈ {1, -1}` and `i < 2^n`, under the multiplication of
`A_n`. An element is the pair of its sign `ε`, a unit of `ℤ`, and its index `i`. Since
`e_i e_j = s_n(i, j) e_{i ⊕ j}`, the product is `(ε e_i)(δ e_j) = ε δ s_n(i, j) e_{i ⊕ j}`, and
`toCayleyDickson_mul` says that this is the product of `A_n`. The identity is `e_0`, and
multiplication by a fixed element on either side is a bijection (`bijective_mul_left`,
`bijective_mul_right`), so that `Q_n` is a loop. The elements are numbered
`e_0, …, e_{2^n - 1}, -e_0, …, -e_{2^n - 1}` by `indexEquiv`, the order of the basis of the loop
algebra `Catalogue.CayleyDicksonLoopAlgebras`. -/

namespace Catalogue

open OpenTanuki

/-- The sign `s_n(i, j) ∈ {1, -1}` of the product `e_i e_j = s_n(i, j) e_{i ⊕ j}` in `A_n`, as a
unit of the integers. -/
def cdSignUnit (n i j : ℕ) : ℤˣ :=
  if cdSign n i j = 1 then 1 else -1

/-- The signs `s_n(i, j)` are `1` or `-1`. -/
theorem cdSign_eq_one_or : ∀ n i j : ℕ, cdSign n i j = 1 ∨ cdSign n i j = -1
  | 0, _, _ => Or.inl rfl
  | n + 1, i, j => by
    simp only [cdSign]
    split_ifs
    · exact cdSign_eq_one_or n i j
    · exact cdSign_eq_one_or n (j - 2 ^ n) i
    · rcases cdSign_eq_one_or n (i - 2 ^ n) j with h | h <;> simp [h]
    · rcases cdSign_eq_one_or n (i - 2 ^ n) j with h | h <;> simp [h]
    · rcases cdSign_eq_one_or n (j - 2 ^ n) (i - 2 ^ n) with h | h <;> simp [h]
    · rcases cdSign_eq_one_or n (j - 2 ^ n) (i - 2 ^ n) with h | h <;> simp [h]

/-- The unit `cdSignUnit n i j` is the sign `s_n(i, j)`. -/
theorem coe_cdSignUnit (n i j : ℕ) : (cdSignUnit n i j : ℤ) = cdSign n i j := by
  rcases cdSign_eq_one_or n i j with h | h <;> simp [cdSignUnit, h]

/-- The Cayley-Dickson loop `Q_n`: the signed basis elements `ε e_i` of the Cayley-Dickson
algebra `A_n` over the integers, with a sign `ε ∈ {1, -1}` and an index `i < 2^n`. -/
@[ext] structure CayleyDicksonLoops (n : ℕ) where
  /-- The sign `ε`. -/
  sign : ℤˣ
  /-- The index `i` of the basis element `e_i`. -/
  index : Fin (2 ^ n)
  deriving DecidableEq

namespace CayleyDicksonLoops

variable {n : ℕ}

/-- The product `(ε e_i)(δ e_j) := ε δ s_n(i, j) e_{i ⊕ j}` of signed basis elements of `A_n`. -/
instance (n : ℕ) : Mul (CayleyDicksonLoops n) :=
  ⟨fun p q => ⟨p.sign * q.sign * cdSignUnit n p.index q.index,
    ⟨(p.index : ℕ) ^^^ q.index, Nat.xor_lt_two_pow p.index.2 q.index.2⟩⟩⟩

/-- The identity `e_0` of `Q_n`. -/
instance (n : ℕ) : One (CayleyDicksonLoops n) :=
  ⟨⟨1, ⟨0, Nat.two_pow_pos n⟩⟩⟩

/-- The sign of a product. -/
@[simp] theorem sign_mul (p q : CayleyDicksonLoops n) :
    (p * q).sign = p.sign * q.sign * cdSignUnit n p.index q.index := rfl

/-- The index of a product is the exclusive or of the indices. -/
@[simp] theorem index_mul (p q : CayleyDicksonLoops n) :
    ((p * q).index : ℕ) = (p.index : ℕ) ^^^ q.index := rfl

/-- The sign of the identity. -/
@[simp] theorem sign_one : (1 : CayleyDicksonLoops n).sign = 1 := rfl

/-- The index of the identity. -/
@[simp] theorem index_one : ((1 : CayleyDicksonLoops n).index : ℕ) = 0 := rfl

/-- The element `e_0` is a two-sided identity. -/
instance (n : ℕ) : MulOneClass (CayleyDicksonLoops n) where
  one_mul q := by
    ext
    · simp [cdSignUnit, (cdSign_zero n).1]
    · simp
  mul_one q := by
    ext
    · simp [cdSignUnit, (cdSign_zero n).2]
    · simp

/-- The element `ε e_i` of the Cayley-Dickson algebra `A_n` over the integers, whose coordinate at
`i` is `ε` and whose other coordinates are `0`. -/
def toCayleyDickson (q : CayleyDicksonLoops n) : CayleyDicksonAlgebras n ℤ :=
  Pi.single q.index (q.sign : ℤ)

/-- The product of `Q_n` is the product of `A_n` over the integers. -/
theorem toCayleyDickson_mul (p q : CayleyDicksonLoops n) :
    toCayleyDickson (p * q) = toCayleyDickson p * toCayleyDickson q := by
  refine StructAlg.ext fun k => ?_
  show (Pi.single (p * q).index ((p * q).sign : ℤ) : Fin (2 ^ n) → ℤ) k =
    ∑ i, ∑ j, Tensor.cayleyDickson ℤ n i j k * (Pi.single p.index (p.sign : ℤ) : Fin (2 ^ n) → ℤ) i *
      (Pi.single q.index (q.sign : ℤ) : Fin (2 ^ n) → ℤ) j
  rw [Finset.sum_eq_single p.index (fun i _ hi => by simp [Pi.single_apply, hi]) (by simp),
    Finset.sum_eq_single q.index (fun j _ hj => by simp [hj]) (by simp)]
  simp only [Pi.single_apply, ite_true, Tensor.cayleyDickson, sign_mul, Units.val_mul,
    coe_cdSignUnit, Fin.ext_iff, index_mul]
  by_cases hk : (k : ℕ) = (p.index : ℕ) ^^^ q.index
  · rw [ite_eq_left hk, ite_eq_left hk.symm, Int.cast_id]
    ring
  · rw [ite_eq_right hk, ite_eq_right (Ne.symm hk), zero_mul, zero_mul]

/-- Distinct elements of `Q_n` are distinct elements of `A_n`. -/
theorem toCayleyDickson_injective : Function.Injective (toCayleyDickson (n := n)) := by
  intro p q h
  have hp : (Pi.single p.index (p.sign : ℤ) : Fin (2 ^ n) → ℤ) p.index =
      (Pi.single q.index (q.sign : ℤ) : Fin (2 ^ n) → ℤ) p.index :=
    congrArg (fun x : CayleyDicksonAlgebras n ℤ => x p.index) h
  rw [Pi.single_eq_same] at hp
  by_cases hi : q.index = p.index
  · rw [hi, Pi.single_eq_same] at hp
    exact CayleyDicksonLoops.ext (Units.ext hp) hi.symm
  · rw [Pi.single_eq_of_ne (Ne.symm hi)] at hp
    exact absurd hp p.sign.ne_zero

/-- The number of an element in the order `e_0, …, e_{2^n - 1}, -e_0, …, -e_{2^n - 1}`: `i` for
`e_i` and `2^n + i` for `-e_i`. -/
def toIndex (q : CayleyDicksonLoops n) : Fin (2 ^ (n + 1)) :=
  ⟨(if q.sign = 1 then 0 else 2 ^ n) + q.index, by
    have := q.index.2
    have h2 : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    split_ifs <;> omega⟩

/-- The element with number `a`: `e_a` for `a < 2^n` and `-e_{a - 2^n}` otherwise. -/
def ofIndex (a : Fin (2 ^ (n + 1))) : CayleyDicksonLoops n :=
  if h : (a : ℕ) < 2 ^ n then ⟨1, ⟨a, h⟩⟩
  else ⟨-1, ⟨a - 2 ^ n, by have := a.2; have h2 : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n; omega⟩⟩

theorem ofIndex_toIndex (q : CayleyDicksonLoops n) : ofIndex (toIndex q) = q := by
  have := q.index.2
  rcases Int.units_eq_one_or q.sign with h | h
  · simp only [ofIndex, toIndex, h, ite_true, zero_add, Fin.is_lt, dite_true]
    exact CayleyDicksonLoops.ext h.symm rfl
  · have hne : q.sign ≠ 1 := by rw [h]; decide
    simp only [ofIndex, toIndex, hne, ite_false]
    rw [dite_eq_right (by omega)]
    exact CayleyDicksonLoops.ext h.symm (Fin.ext (by simp))

theorem toIndex_ofIndex (a : Fin (2 ^ (n + 1))) : toIndex (ofIndex a) = a := by
  apply Fin.ext
  by_cases h : (a : ℕ) < 2 ^ n
  · simp [ofIndex, toIndex, h]
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [ofIndex, toIndex, h, dite_false, hne, ite_false]
    omega

/-- The numbering `e_0, …, e_{2^n - 1}, -e_0, …, -e_{2^n - 1}` of the elements of `Q_n`. -/
def indexEquiv (n : ℕ) : CayleyDicksonLoops n ≃ Fin (2 ^ (n + 1)) :=
  ⟨toIndex, ofIndex, ofIndex_toIndex, toIndex_ofIndex⟩

/-- `Q_n` has `2^(n+1)` elements. -/
instance (n : ℕ) : Fintype (CayleyDicksonLoops n) :=
  Fintype.ofEquiv _ (indexEquiv n).symm

/-- Multiplication on the left by a fixed element is a bijection. -/
theorem bijective_mul_left (p : CayleyDicksonLoops n) : Function.Bijective (p * ·) := by
  refine Finite.injective_iff_bijective.mp fun q q' h => ?_
  have hi : q.index = q'.index := by
    have h' := congrArg (fun r : CayleyDicksonLoops n => (p.index : ℕ) ^^^ (r.index : ℕ)) h
    simp only [index_mul, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h'
    exact Fin.ext h'
  have hs := congrArg CayleyDicksonLoops.sign h
  simp only [sign_mul, hi] at hs
  exact CayleyDicksonLoops.ext (mul_left_cancel (mul_right_cancel hs)) hi

/-- Multiplication on the right by a fixed element is a bijection. -/
theorem bijective_mul_right (p : CayleyDicksonLoops n) : Function.Bijective (· * p) := by
  refine Finite.injective_iff_bijective.mp fun q q' h => ?_
  have hi : q.index = q'.index := by
    have h' := congrArg (fun r : CayleyDicksonLoops n => (r.index : ℕ) ^^^ (p.index : ℕ)) h
    simp only [index_mul, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h'
    exact Fin.ext h'
  have hs := congrArg CayleyDicksonLoops.sign h
  simp only [sign_mul, hi] at hs
  exact CayleyDicksonLoops.ext (mul_right_cancel (mul_right_cancel hs)) hi

end CayleyDicksonLoops

end Catalogue
