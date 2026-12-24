import Catalogue.CayleyDicksonLoops
import Catalogue.Properties.Families.CayleyDicksonAlgebras

/-! The properties of the Cayley-Dickson loops `Q_n` that the record O000007 asserts, for the
loop product, and the property `unital`, which the record does not yet state.

* `Q_n` is unital, with identity `e_0` (`isUnital`).
* The map `Q_n → A_n` to the Cayley-Dickson algebra over the integers is injective and
  multiplicative, so `Q_n` is commutative for `n ≤ 1` and associative for `n ≤ 2`, as `A_n` is
  (`isCommutative`, `isAssociative`).
* In `Q_n` with `n ≥ 2`, `e_1 e_2 = e_3` and `e_2 e_1 = -e_3` (`comm_witness`), and with `n ≥ 3`,
  `(e_1 e_2) e_4 = e_7` and `e_1 (e_2 e_4) = -e_7` (`assoc_witness`), because the signs of these
  products in `A_n` are those in `A_2` and `A_3`; so `Q_n` is not commutative for `n ≥ 2` and not
  associative for `n ≥ 3` (`not_isCommutative`, `not_isAssociative`). -/

namespace Catalogue

open OpenTanuki Properties

namespace CayleyDicksonLoops

/-- The element `ε e_i` of `Q_n` with sign `ε` and index `i < 2^n`. -/
def elem (n : ℕ) (ε : ℤˣ) (i : ℕ) (hi : i < 2 ^ n) : CayleyDicksonLoops n :=
  ⟨ε, ⟨i, hi⟩⟩

/-- The sign unit `cdSignUnit n i j` equals `cdSignUnit m i j` for `m ≤ n` and `i, j < 2^m`. -/
theorem cdSignUnit_of_le {m n i j : ℕ} (hmn : m ≤ n) (hi : i < 2 ^ m) (hj : j < 2 ^ m) :
    cdSignUnit n i j = cdSignUnit m i j := by
  simp only [cdSignUnit, CayleyDicksonAlgebras.cdSign_of_le hmn hi hj]

/-- The loop `Q_n` is unital, with identity `e_0`. -/
theorem isUnital (n : ℕ) : Properties.IsUnital (CayleyDicksonLoops n) :=
  ⟨⟨1, fun x => ⟨one_mul x, mul_one x⟩⟩⟩

/-- The loop `Q_n` is commutative for `n ≤ 1`. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 1) : Properties.IsCommutative (CayleyDicksonLoops n) :=
  (CayleyDicksonAlgebras.isCommutative hn ℤ).of_injective toCayleyDickson_injective
    toCayleyDickson_mul

/-- The loop `Q_n` is associative for `n ≤ 2`. -/
theorem isAssociative {n : ℕ} (hn : n ≤ 2) : Properties.IsAssociative (CayleyDicksonLoops n) :=
  (CayleyDicksonAlgebras.isAssociative hn ℤ).of_injective toCayleyDickson_injective
    toCayleyDickson_mul

/-- In `Q_n` with `n ≥ 2`, `e_1 e_2 = e_3` and `e_2 e_1 = -e_3`. -/
theorem comm_witness {n : ℕ} (hn : 2 ≤ n) (h1 : 1 < 2 ^ n) (h2 : 2 < 2 ^ n) (h3 : 3 < 2 ^ n) :
    elem n 1 1 h1 * elem n 1 2 h2 = elem n 1 3 h3 ∧
      elem n 1 2 h2 * elem n 1 1 h1 = elem n (-1) 3 h3 := by
  have h12 : cdSignUnit n 1 2 = 1 := by
    rw [cdSignUnit_of_le hn (by norm_num) (by norm_num)]
    decide
  have h21 : cdSignUnit n 2 1 = -1 := by
    rw [cdSignUnit_of_le hn (by norm_num) (by norm_num)]
    decide
  constructor
  · refine CayleyDicksonLoops.ext ?_ (Fin.ext ?_)
    · simp only [elem, sign_mul, h12, mul_one]
    · simp only [elem, index_mul]
      decide
  · refine CayleyDicksonLoops.ext ?_ (Fin.ext ?_)
    · simp only [elem, sign_mul, h21, one_mul]
    · simp only [elem, index_mul]
      decide

/-- In `Q_n` with `n ≥ 3`, `(e_1 e_2) e_4 = e_7` and `e_1 (e_2 e_4) = -e_7`. -/
theorem assoc_witness {n : ℕ} (hn : 3 ≤ n) (h1 : 1 < 2 ^ n) (h2 : 2 < 2 ^ n) (h4 : 4 < 2 ^ n)
    (h7 : 7 < 2 ^ n) :
    elem n 1 1 h1 * elem n 1 2 h2 * elem n 1 4 h4 = elem n 1 7 h7 ∧
      elem n 1 1 h1 * (elem n 1 2 h2 * elem n 1 4 h4) = elem n (-1) 7 h7 := by
  have h12 : cdSignUnit n 1 2 = 1 := by
    rw [cdSignUnit_of_le hn (by norm_num) (by norm_num)]
    decide
  have h34 : cdSignUnit n 3 4 = 1 := by
    rw [cdSignUnit_of_le hn (by norm_num) (by norm_num)]
    decide
  have h24 : cdSignUnit n 2 4 = 1 := by
    rw [cdSignUnit_of_le hn (by norm_num) (by norm_num)]
    decide
  have h16 : cdSignUnit n 1 6 = -1 := by
    rw [cdSignUnit_of_le hn (by norm_num) (by norm_num)]
    decide
  constructor
  · refine CayleyDicksonLoops.ext ?_ (Fin.ext ?_)
    · simp only [elem, sign_mul, index_mul, Nat.reduceXor, h12, h34, mul_one]
    · simp only [elem, index_mul]
      decide
  · refine CayleyDicksonLoops.ext ?_ (Fin.ext ?_)
    · simp only [elem, sign_mul, index_mul, Nat.reduceXor, h24, h16, mul_one, one_mul]
    · simp only [elem, index_mul]
      decide

/-- The loop `Q_n` is not commutative for `n ≥ 2`. -/
theorem not_isCommutative {n : ℕ} (hn : 2 ≤ n) :
    ¬Properties.IsCommutative (CayleyDicksonLoops n) := by
  intro h
  have h4 : 4 ≤ 2 ^ n :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  obtain ⟨h12, h21⟩ := comm_witness hn (by omega) (by omega) (by omega)
  have hc := (h12.symm.trans (isCommutative_iff.1 h _ _)).trans h21
  have hs : (1 : ℤˣ) = -1 := congrArg CayleyDicksonLoops.sign hc
  exact absurd hs (by decide)

/-- The loop `Q_n` is not associative for `n ≥ 3`. -/
theorem not_isAssociative {n : ℕ} (hn : 3 ≤ n) :
    ¬Properties.IsAssociative (CayleyDicksonLoops n) := by
  intro h
  have h8 : 8 ≤ 2 ^ n :=
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  obtain ⟨hl, hr⟩ := assoc_witness hn (by omega) (by omega) (by omega) (by omega)
  have hc := (hl.symm.trans (isAssociative_iff.1 h _ _ _)).trans hr
  have hs : (1 : ℤˣ) = -1 := congrArg CayleyDicksonLoops.sign hc
  exact absurd hs (by decide)

end CayleyDicksonLoops

end Catalogue
