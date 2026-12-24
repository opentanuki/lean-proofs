import OpenTanuki.Structures.CodeLoop
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-! A factor set of a doubly even binary code given by a basis.

For a `k × n` matrix `B` over `𝔽₂`, the code is the span of the rows `b_1, …, b_k` of `B`. When the
first `k` columns of `B` form the identity matrix, the coordinates of a codeword in the rows are its
first `k` entries. `basisFactor B` is the factor set of the record of code loops,
`θ(x, y) = Σ_i (|b_i|/4) x_i y_i + Σ_{i<j} (|b_i ∩ b_j|/2) x_i y_j + Σ_{i<j} Σ_l |b_i ∩ b_j ∩ b_l| x_i x_j y_l`,
read modulo two. `codeFactorSetOfBasis` proves the commutator and associator conditions of the
framework's `CodeFactorSet` for every such matrix, from conditions that are checked by computation
for a given code: every row meets every row in an even number of coordinates, every codeword has
weight divisible by four, and `θ(x, x) = |x|/4`. -/

namespace Catalogue

open OpenTanuki Structures Finset

variable {n k : ℕ}

/-- The codeword `Σ_i y_i b_i` with coordinates `y` in the rows `b_i` of `B`. -/
def codeEncode (B : Fin k → Fin n → ZMod 2) : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun y c := ∑ i, y i * B i c
  map_add' y z := by funext c; simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' r y := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc, RingHom.id_apply]

/-- The code spanned by the rows of `B`. -/
def codeOfBasis (B : Fin k → Fin n → ZMod 2) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.range (codeEncode B)

/-- The number of coordinates at which three words are all `1`, modulo two: `Σ_c u(c) v(c) w(c)`. -/
def tripleForm (u v w : Fin n → ZMod 2) : ZMod 2 := ∑ c, u c * v c * w c

/-- The weight part `Σ_i (|b_i|/4) x_i y_i` of the factor set of the rows of `B`. -/
def basisFactorWeights (B : Fin k → Fin n → ZMod 2) (x y : Fin k → ZMod 2) : ZMod 2 :=
  ∑ i, (((binarySupport (B i)).card / 4 : ℕ) : ZMod 2) * x i * y i

/-- The pair part `Σ_{i<j} (|b_i ∩ b_j|/2) x_i y_j` of the factor set of the rows of `B`. -/
def basisFactorPairs (B : Fin k → Fin n → ZMod 2) (x y : Fin k → ZMod 2) : ZMod 2 :=
  ∑ i, ∑ j, if i < j then
    (((binarySupport (B i) ∩ binarySupport (B j)).card / 2 : ℕ) : ZMod 2) * x i * y j else 0

/-- The cubic part `Σ_{i<j} Σ_l |b_i ∩ b_j ∩ b_l| x_i x_j y_l` of the factor set of the rows of `B`. -/
def basisFactorTriples (B : Fin k → Fin n → ZMod 2) (x y : Fin k → ZMod 2) : ZMod 2 :=
  ∑ i, ∑ j, ∑ l, if i < j then tripleForm (B i) (B j) (B l) * x i * x j * y l else 0

/-- The factor set of the rows of `B` in coordinates:
`θ(x, y) = Σ_i (|b_i|/4) x_i y_i + Σ_{i<j} (|b_i ∩ b_j|/2) x_i y_j + Σ_{i<j} Σ_l |b_i ∩ b_j ∩ b_l| x_i x_j y_l`. -/
def basisFactor (B : Fin k → Fin n → ZMod 2) (x y : Fin k → ZMod 2) : ZMod 2 :=
  basisFactorWeights B x y + basisFactorPairs B x y + basisFactorTriples B x y

section Weights

variable {m : ℕ}

private theorem card_eq_sum (u : Fin m → ZMod 2) : (binarySupport u).card = ∑ c, (u c).val := by
  rw [binarySupport, card_filter]
  refine sum_congr rfl fun c _ => ?_
  have h : ∀ a : ZMod 2, (if a = 1 then 1 else 0) = a.val := by decide
  exact h (u c)

private theorem card_inter_eq_sum (u v : Fin m → ZMod 2) :
    (binarySupport u ∩ binarySupport v).card = ∑ c, (u c * v c).val := by
  have he : binarySupport u ∩ binarySupport v = univ.filter fun c => u c * v c = 1 := by
    ext c
    simp only [binarySupport, mem_inter, mem_filter, mem_univ, true_and]
    have h : ∀ a b : ZMod 2, (a = 1 ∧ b = 1) ↔ a * b = 1 := by decide
    exact h (u c) (v c)
  rw [he, card_filter]
  refine sum_congr rfl fun c _ => ?_
  have h : ∀ a : ZMod 2, (if a = 1 then 1 else 0) = a.val := by decide
  exact h (u c * v c)

/-- The weight of a sum of binary words: `|u + v| + 2 |u ∩ v| = |u| + |v|`. -/
theorem card_add_add_two_mul (u v : Fin m → ZMod 2) :
    (binarySupport (u + v)).card + 2 * (binarySupport u ∩ binarySupport v).card =
      (binarySupport u).card + (binarySupport v).card := by
  rw [card_eq_sum, card_eq_sum, card_eq_sum, card_inter_eq_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  have h : ∀ a b : ZMod 2, (a + b).val + 2 * (a * b).val = a.val + b.val := by decide
  exact h (u c) (v c)

/-- The number of common `1`s of three words, cast to `𝔽₂`, is their triple form. -/
theorem card_inter_inter_cast (u v w : Fin m → ZMod 2) :
    (((binarySupport u ∩ binarySupport v ∩ binarySupport w).card : ℕ) : ZMod 2) =
      tripleForm u v w := by
  have he : binarySupport u ∩ binarySupport v ∩ binarySupport w =
      univ.filter fun c => u c = 1 ∧ v c = 1 ∧ w c = 1 := by
    ext c
    simp only [binarySupport, mem_inter, mem_filter, mem_univ, true_and, and_assoc]
  rw [he, natCast_card_filter]
  refine sum_congr rfl fun c _ => ?_
  have h : ∀ a b d : ZMod 2, (if a = 1 ∧ b = 1 ∧ d = 1 then 1 else 0) = a * b * d := by decide
  exact h (u c) (v c) (w c)

end Weights

variable {B : Fin k → Fin n → ZMod 2}

/-- The triple form of three codewords in the coordinates of their rows. -/
theorem tripleForm_encode (x y z : Fin k → ZMod 2) :
    tripleForm (codeEncode B x) (codeEncode B y) (codeEncode B z) =
      ∑ i, ∑ j, ∑ l, tripleForm (B i) (B j) (B l) * x i * y j * z l := by
  have hc : ∀ c, (∑ i, x i * B i c) * (∑ j, y j * B j c) * (∑ l, z l * B l c) =
      ∑ i, ∑ j, ∑ l, B i c * B j c * B l c * x i * y j * z l := by
    intro c
    rw [sum_mul_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by ring
  simp only [tripleForm, codeEncode, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_congr rfl fun c _ => hc c]
  simp only [sum_mul]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_lhs => rw [sum_comm]

private theorem symm_tripleForm (u v w : Fin n → ZMod 2) : tripleForm u v w = tripleForm v u w := by
  simp only [tripleForm, mul_comm (u _) (v _)]

/-- The trilinear form of the rows over all ordered pairs `(i, j)` is its sum over the pairs `i < j`
of both orders, since the diagonal vanishes when every row meets every row evenly. -/
theorem sum_tripleForm_eq (hdiag : ∀ i l, tripleForm (B i) (B i) (B l) = 0) (x y z : Fin k → ZMod 2) :
    ∑ i, ∑ j, ∑ l, tripleForm (B i) (B j) (B l) * x i * y j * z l =
      ∑ i, ∑ j, ∑ l, (if i < j then tripleForm (B i) (B j) (B l) * (x i * y j + y i * x j) * z l
        else 0) := by
  have key : ∀ i j l, tripleForm (B i) (B j) (B l) * x i * y j * z l =
      (if i < j then tripleForm (B i) (B j) (B l) * x i * y j * z l else 0) +
        (if j < i then tripleForm (B j) (B i) (B l) * y j * x i * z l else 0) := by
    intro i j l
    rcases lt_trichotomy i j with h | rfl | h
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr h.le)),
        add_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl i)), ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl i)),
        add_zero, hdiag]
      ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr h.le)), ite_eq_left_of_eq_true _ _ (eq_true h), zero_add,
        symm_tripleForm (B j) (B i)]
      ring
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => key i j l]
  simp only [sum_add_distrib]
  rw [show (∑ i, ∑ j, ∑ l, if j < i then tripleForm (B j) (B i) (B l) * y j * x i * z l else 0) =
      ∑ j, ∑ i, ∑ l, if j < i then tripleForm (B j) (B i) (B l) * y j * x i * z l else 0 from sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

/-! ### The coboundary and the polarization of the factor set -/

private theorem weights_cobound (x y z : Fin k → ZMod 2) :
    basisFactorWeights B x y + basisFactorWeights B (x + y) z - basisFactorWeights B y z -
      basisFactorWeights B x (y + z) = 0 := by
  simp only [basisFactorWeights, Pi.add_apply, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_eq_zero fun i _ => by ring

private theorem pairs_cobound (x y z : Fin k → ZMod 2) :
    basisFactorPairs B x y + basisFactorPairs B (x + y) z - basisFactorPairs B y z -
      basisFactorPairs B x (y + z) = 0 := by
  simp only [basisFactorPairs, Pi.add_apply, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  split_ifs <;> ring

private theorem triples_cobound (x y z : Fin k → ZMod 2) :
    basisFactorTriples B x y + basisFactorTriples B (x + y) z - basisFactorTriples B y z -
      basisFactorTriples B x (y + z) =
      ∑ i, ∑ j, ∑ l, (if i < j then tripleForm (B i) (B j) (B l) * (x i * y j + y i * x j) * z l
        else 0) := by
  simp only [basisFactorTriples, Pi.add_apply, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

private theorem weights_polar (x y : Fin k → ZMod 2) :
    basisFactorWeights B (x + y) (x + y) - basisFactorWeights B x x - basisFactorWeights B y y =
      basisFactorWeights B x y + basisFactorWeights B y x := by
  simp only [basisFactorWeights, Pi.add_apply, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

private theorem pairs_polar (x y : Fin k → ZMod 2) :
    basisFactorPairs B (x + y) (x + y) - basisFactorPairs B x x - basisFactorPairs B y y =
      basisFactorPairs B x y + basisFactorPairs B y x := by
  simp only [basisFactorPairs, Pi.add_apply, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

private theorem triples_polar (x y : Fin k → ZMod 2) :
    basisFactorTriples B (x + y) (x + y) - basisFactorTriples B x x - basisFactorTriples B y y =
      basisFactorTriples B x y + basisFactorTriples B y x +
        ((∑ i, ∑ j, ∑ l, (if i < j then tripleForm (B i) (B j) (B l) * (x i * y j + y i * x j) * x l
          else 0)) +
        (∑ i, ∑ j, ∑ l, (if i < j then tripleForm (B i) (B j) (B l) * (x i * y j + y i * x j) * y l
          else 0))) := by
  simp only [basisFactorTriples, Pi.add_apply, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

private theorem neg_eq' (a : ZMod 2) : -a = a := by fin_cases a <;> rfl

private theorem add_self' (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

private theorem sub_eq_add' (a b : ZMod 2) : a - b = a + b := by
  rw [sub_eq_add_neg, neg_eq']

/-- The coboundary of the factor set is the triple form of the codewords. -/
theorem basisFactor_associator (hdiag : ∀ i l, tripleForm (B i) (B i) (B l) = 0)
    (x y z : Fin k → ZMod 2) :
    basisFactor B x y + basisFactor B (x + y) z + basisFactor B y z + basisFactor B x (y + z) =
      tripleForm (codeEncode B x) (codeEncode B y) (codeEncode B z) := by
  rw [tripleForm_encode, sum_tripleForm_eq hdiag, ← triples_cobound]
  have h1 := weights_cobound (B := B) x y z
  have h2 := pairs_cobound (B := B) x y z
  rw [show basisFactor B x y + basisFactor B (x + y) z + basisFactor B y z + basisFactor B x (y + z) =
      basisFactor B x y + basisFactor B (x + y) z - basisFactor B y z - basisFactor B x (y + z) by
    simp only [sub_eq_add']]
  unfold basisFactor
  linear_combination h1 + h2

/-- The polarization of the factor set: `θ(x, y) + θ(y, x) = θ(x + y, x + y) + θ(x, x) + θ(y, y)`. -/
theorem basisFactor_commutator (hdiag : ∀ i l, tripleForm (B i) (B i) (B l) = 0)
    (x y : Fin k → ZMod 2) :
    basisFactor B x y + basisFactor B y x =
      basisFactor B (x + y) (x + y) + basisFactor B x x + basisFactor B y y := by
  have h1 := weights_polar (B := B) x y
  have h2 := pairs_polar (B := B) x y
  have h3 := triples_polar (B := B) x y
  rw [← sum_tripleForm_eq hdiag, ← sum_tripleForm_eq hdiag, ← tripleForm_encode,
    ← tripleForm_encode] at h3
  have hxyx : tripleForm (codeEncode B x) (codeEncode B y) (codeEncode B x) =
      tripleForm (codeEncode B x) (codeEncode B y) (codeEncode B y) := by
    simp only [tripleForm]
    refine sum_congr rfl fun c _ => ?_
    have h : ∀ a b : ZMod 2, a * b * a = a * b * b := by decide
    exact h _ _
  rw [hxyx, add_self', add_zero] at h3
  rw [show basisFactor B (x + y) (x + y) + basisFactor B x x + basisFactor B y y =
      basisFactor B (x + y) (x + y) - basisFactor B x x - basisFactor B y y by simp only [sub_eq_add']]
  unfold basisFactor
  linear_combination -(h1 + h2 + h3)

/-! ### Weights of sums of words and the square condition -/

/-- The parity of the number of common `1`s of two words: `Σ_c u(c) v(c)`. -/
def pairForm (u v : Fin n → ZMod 2) : ZMod 2 := ∑ c, u c * v c

/-- The number of common `1`s of two words, cast to `𝔽₂`, is their pair form. -/
theorem card_inter_cast (u v : Fin n → ZMod 2) :
    (((binarySupport u ∩ binarySupport v).card : ℕ) : ZMod 2) = pairForm u v := by
  rw [card_inter_eq_sum, Nat.cast_sum]
  exact sum_congr rfl fun c _ => ZMod.natCast_zmod_val _

/-- The common `1`s of two words are the `1`s of their coordinatewise product. -/
theorem binarySupport_mul (u v : Fin n → ZMod 2) :
    binarySupport (u * v) = binarySupport u ∩ binarySupport v := by
  ext c
  simp only [binarySupport, mem_inter, mem_filter, mem_univ, true_and, Pi.mul_apply]
  have h : ∀ a b : ZMod 2, a * b = 1 ↔ (a = 1 ∧ b = 1) := by decide
  exact h (u c) (v c)

private theorem pairForm_sum (u : Fin n → ZMod 2) {ι : Type*} (S : Finset ι) (v : ι → Fin n → ZMod 2) :
    pairForm u (∑ i ∈ S, v i) = ∑ i ∈ S, pairForm u (v i) := by
  simp only [pairForm, Finset.sum_apply, mul_sum]
  exact sum_comm

private theorem pairForm_comm (u v : Fin n → ZMod 2) : pairForm u v = pairForm v u := by
  simp only [pairForm, mul_comm]

/-- The sum of `f i j` over the pairs `i < j` of elements of `S`. -/
def pairSum (S : Finset (Fin k)) (f : Fin k → Fin k → ZMod 2) : ZMod 2 :=
  ∑ i ∈ S, ∑ j ∈ S, if i < j then f i j else 0

private theorem pairSum_empty (f : Fin k → Fin k → ZMod 2) : pairSum ∅ f = 0 := by
  simp [pairSum]

private theorem pairSum_insert (f : Fin k → Fin k → ZMod 2) (hf : ∀ i j, f i j = f j i)
    {a : Fin k} {S : Finset (Fin k)} (ha : a ∉ S) :
    pairSum (insert a S) f = pairSum S f + ∑ i ∈ S, f i a := by
  simp only [pairSum, sum_insert ha, lt_irrefl, ite_false, zero_add, sum_add_distrib]
  have h1 : ∀ i ∈ S, (if i < a then f i a else 0) + (if a < i then f a i else 0) = f i a := by
    intro i hi
    have hne : i ≠ a := fun h => ha (h ▸ hi)
    rcases lt_or_gt_of_ne hne with h | h
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr h.le)),
        add_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr h.le)), ite_eq_left_of_eq_true _ _ (eq_true h),
        zero_add, hf]
  rw [← sum_congr rfl h1, sum_add_distrib]
  ring

/-- Inclusion and exclusion modulo four: for words of even weight, a sum of the words has even
weight, and half its weight is, modulo two, the sum of the halves of their weights and of the
parities of their pairwise intersections. -/
theorem card_sum_half (u : Fin k → Fin n → ZMod 2) (hu : ∀ i, 2 ∣ (binarySupport (u i)).card)
    (S : Finset (Fin k)) :
    2 ∣ (binarySupport (∑ i ∈ S, u i)).card ∧
      (((binarySupport (∑ i ∈ S, u i)).card / 2 : ℕ) : ZMod 2) =
        ∑ i ∈ S, (((binarySupport (u i)).card / 2 : ℕ) : ZMod 2) +
          pairSum S fun i j => pairForm (u i) (u j) := by
  induction S using Finset.induction_on with
  | empty => simp [binarySupport, pairSum_empty]
  | @insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha, pairSum_insert _ (fun i j => pairForm_comm _ _) ha]
    have key := card_add_add_two_mul (u a) (∑ i ∈ S, u i)
    have hpar := card_inter_cast (u a) (∑ i ∈ S, u i)
    rw [pairForm_sum] at hpar
    obtain ⟨p, hp⟩ := hu a
    obtain ⟨q, hq⟩ := ih.1
    set m := (binarySupport (u a) ∩ binarySupport (∑ i ∈ S, u i)).card
    have hr : (binarySupport (u a + ∑ i ∈ S, u i)).card = 2 * (p + q - m) := by omega
    refine ⟨⟨p + q - m, hr⟩, ?_⟩
    rw [hr, hp, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    have hle : m ≤ p + q := by omega
    have ih2 := ih.2
    rw [hq, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)] at ih2
    rw [Nat.cast_sub hle, Nat.cast_add, sub_eq_add', hpar, ih2]
    simp only [pairForm_comm (u a)]
    ring

/-- The indicator vector of a set of indices. -/
def indicator (S : Finset (Fin k)) : Fin k → ZMod 2 := fun i => if i ∈ S then 1 else 0

private theorem indicator_insert {a : Fin k} {S : Finset (Fin k)} (ha : a ∉ S) :
    indicator (insert a S) = indicator S + Pi.single a 1 := by
  funext i
  by_cases h : i = a
  · subst h; simp [indicator, ha]
  · simp [indicator, h]

private theorem indicator_support (y : Fin k → ZMod 2) : indicator (univ.filter fun i => y i = 1) = y := by
  funext i
  simp only [indicator, mem_filter, mem_univ, true_and]
  have h : ∀ a : ZMod 2, (if a = 1 then 1 else 0) = a := by decide
  exact h (y i)

private theorem encode_indicator (S : Finset (Fin k)) : codeEncode B (indicator S) = ∑ i ∈ S, B i := by
  funext c
  simp only [codeEncode, LinearMap.coe_mk, AddHom.coe_mk, indicator, ite_mul, one_mul, zero_mul,
    sum_ite_mem_eq, Finset.sum_apply]

private theorem encode_single (m : Fin k) : codeEncode B (Pi.single m 1) = B m := by
  funext c
  simp [codeEncode, Pi.single_apply]

private theorem basisFactor_single (m : Fin k) :
    basisFactor B (Pi.single m 1) (Pi.single m 1) = (((binarySupport (B m)).card / 4 : ℕ) : ZMod 2) := by
  have hp : basisFactorPairs B (Pi.single m 1) (Pi.single m 1) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases hij : i < j
    · have : i ≠ m ∨ j ≠ m := by
        by_cases hi : i = m
        · right; rintro rfl; rw [hi] at hij; exact lt_irrefl _ hij
        · exact Or.inl hi
      rcases this with h | h <;> simp [hij, Pi.single_apply, h]
    · simp [hij]
  have ht : basisFactorTriples B (Pi.single m 1) (Pi.single m 1) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun l _ => ?_
    by_cases hij : i < j
    · have : i ≠ m ∨ j ≠ m := by
        by_cases hi : i = m
        · right; rintro rfl; rw [hi] at hij; exact lt_irrefl _ hij
        · exact Or.inl hi
      rcases this with h | h <;> simp [hij, Pi.single_apply, h]
    · simp [hij]
  rw [basisFactor, hp, ht, add_zero, add_zero, basisFactorWeights]
  simp [Pi.single_apply]

private theorem single_apply' (m j : Fin k) : (Pi.single m 1 : Fin k → ZMod 2) j = if j = m then 1 else 0 := by
  simp [Pi.single_apply]

private theorem weights_single (y : Fin k → ZMod 2) (m : Fin k) :
    basisFactorWeights B y (Pi.single m 1) + basisFactorWeights B (Pi.single m 1) y = 0 := by
  simp only [basisFactorWeights, ← sum_add_distrib]
  refine sum_eq_zero fun i _ => ?_
  rw [show ∀ a b c : ZMod 2, a * b * c + a * c * b = 0 from by decide]

private theorem pairs_single_right (y : Fin k → ZMod 2) (m : Fin k) :
    basisFactorPairs B y (Pi.single m 1) = ∑ i, if i < m then
      (((binarySupport (B i) ∩ binarySupport (B m)).card / 2 : ℕ) : ZMod 2) * y i else 0 := by
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single m]
  · simp only [single_apply', ite_true, mul_one]
  · intro j _ hj
    simp [hj]
  · simp

private theorem pairs_single_left (y : Fin k → ZMod 2) (m : Fin k) :
    basisFactorPairs B (Pi.single m 1) y = ∑ j, if m < j then
      (((binarySupport (B m) ∩ binarySupport (B j)).card / 2 : ℕ) : ZMod 2) * y j else 0 := by
  rw [basisFactorPairs, Finset.sum_eq_single m]
  · refine sum_congr rfl fun j _ => ?_
    simp only [single_apply', ite_true, mul_one]
  · intro i _ hi
    refine sum_eq_zero fun j _ => ?_
    simp [hi]
  · simp

private theorem triples_single_right (y : Fin k → ZMod 2) (m : Fin k) :
    basisFactorTriples B y (Pi.single m 1) =
      ∑ i, ∑ j, if i < j then tripleForm (B i) (B j) (B m) * y i * y j else 0 := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single m]
  · simp only [single_apply', ite_true, mul_one]
  · intro l _ hl
    simp [hl]
  · simp

private theorem triples_single_left (y : Fin k → ZMod 2) (m : Fin k) :
    basisFactorTriples B (Pi.single m 1) y = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun l _ => ?_
  by_cases hij : i < j
  · have h : i ≠ m ∨ j ≠ m := by
      by_cases hi : i = m
      · right; rintro rfl; rw [hi] at hij; exact lt_irrefl _ hij
      · exact Or.inl hi
    rcases h with h | h <;> simp [hij, single_apply', h]
  · simp [hij]

private theorem comm_single {m : Fin k} {S : Finset (Fin k)} (hm : m ∉ S) :
    basisFactor B (indicator S) (Pi.single m 1) + basisFactor B (Pi.single m 1) (indicator S) =
      ∑ i ∈ S, (((binarySupport (B i) ∩ binarySupport (B m)).card / 2 : ℕ) : ZMod 2) +
        pairSum S fun i j => tripleForm (B i) (B j) (B m) := by
  have hw := weights_single (B := B) (indicator S) m
  have hp : basisFactorPairs B (indicator S) (Pi.single m 1) +
      basisFactorPairs B (Pi.single m 1) (indicator S) =
      ∑ i ∈ S, (((binarySupport (B i) ∩ binarySupport (B m)).card / 2 : ℕ) : ZMod 2) := by
    rw [pairs_single_right, pairs_single_left, ← sum_add_distrib]
    rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
    have hS : univ.filter (· ∈ S) = S := by ext; simp
    have hz : ∀ i ∈ univ.filter (· ∉ S), ((if i < m then
        (((binarySupport (B i) ∩ binarySupport (B m)).card / 2 : ℕ) : ZMod 2) * indicator S i else 0) +
        if m < i then (((binarySupport (B m) ∩ binarySupport (B i)).card / 2 : ℕ) : ZMod 2) *
          indicator S i else 0) = 0 := by
      intro i hi
      have : i ∉ S := by simpa using hi
      simp [indicator, this]
    rw [sum_eq_zero hz, add_zero, hS]
    refine sum_congr rfl fun i hi => ?_
    have hne : i ≠ m := fun h => hm (h ▸ hi)
    simp only [indicator, hi, ite_true, mul_one]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr h.le)),
        add_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr h.le)), ite_eq_left_of_eq_true _ _ (eq_true h),
        zero_add, inter_comm]
  have ht : basisFactorTriples B (indicator S) (Pi.single m 1) +
      basisFactorTriples B (Pi.single m 1) (indicator S) =
      pairSum S fun i j => tripleForm (B i) (B j) (B m) := by
    rw [triples_single_left, add_zero, triples_single_right, pairSum]
    simp only [indicator, mul_ite, mul_one, mul_zero]
    rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
    have hS : univ.filter (· ∈ S) = S := by ext; simp
    rw [hS]
    have hz : ∀ i ∈ univ.filter (· ∉ S), (∑ j, if i < j then (if j ∈ S then
        (if i ∈ S then tripleForm (B i) (B j) (B m) else 0) else 0) else 0) = 0 := by
      intro i hi
      have : i ∉ S := by simpa using hi
      exact sum_eq_zero fun j _ => by simp [this]
    rw [sum_eq_zero hz, add_zero]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_filter_add_sum_filter_not univ (· ∈ S), hS]
    have hz' : ∀ j ∈ univ.filter (· ∉ S), (if i < j then (if j ∈ S then
        (if i ∈ S then tripleForm (B i) (B j) (B m) else 0) else 0) else 0) = 0 := by
      intro j hj
      have : j ∉ S := by simpa using hj
      simp [this]
    rw [sum_eq_zero hz', add_zero]
    refine sum_congr rfl fun j hj => ?_
    simp [hi, hj]
  unfold basisFactor
  rw [show ∀ a b c d e f : ZMod 2, a + b + c + (d + e + f) = (a + d) + (b + e) + (c + f) from
    fun _ _ _ _ _ _ => by ring, hw, hp, ht, zero_add]

/-- For a matrix whose rows have weights divisible by four and meet one another evenly, every
codeword `Σ_i y_i b_i` has weight divisible by four, and `θ(y, y)` is a quarter of its weight
modulo two. -/
theorem basisFactor_square_of_rows (hrow : ∀ i, 4 ∣ (binarySupport (B i)).card)
    (hdiag : ∀ i l, tripleForm (B i) (B i) (B l) = 0) (y : Fin k → ZMod 2) :
    4 ∣ (binarySupport (codeEncode B y)).card ∧
      basisFactor B y y = (((binarySupport (codeEncode B y)).card / 4 : ℕ) : ZMod 2) := by
  rw [← indicator_support y]
  generalize univ.filter (fun i => y i = 1) = S
  induction S using Finset.induction_on with
  | empty =>
    have h0 : indicator (∅ : Finset (Fin k)) = 0 := by funext i; simp [indicator]
    simp [h0, binarySupport, basisFactor, basisFactorWeights, basisFactorPairs, basisFactorTriples]
  | @insert m S hm ih =>
    obtain ⟨ih4, ihsq⟩ := ih
    rw [indicator_insert hm, map_add, encode_single]
    set Y := codeEncode B (indicator S)
    have hu : ∀ i, 2 ∣ (binarySupport (B i * B m)).card := by
      intro i
      rw [binarySupport_mul, ← ZMod.natCast_eq_zero_iff, card_inter_cast]
      have h := hdiag i m
      simpa only [tripleForm, pairForm, show ∀ a b : ZMod 2, a * a * b = a * b from by decide] using h
    have hYm : Y * B m = ∑ i ∈ S, B i * B m := by
      rw [show Y = ∑ i ∈ S, B i from encode_indicator S, sum_mul]
    obtain ⟨heven, hhalf⟩ := card_sum_half (fun i => B i * B m) hu S
    rw [← hYm, binarySupport_mul] at heven hhalf
    have key := card_add_add_two_mul Y (B m)
    obtain ⟨a, ha⟩ := ih4
    obtain ⟨b, hb⟩ := hrow m
    obtain ⟨c, hc⟩ := heven
    have hr : (binarySupport (Y + B m)).card = 4 * (a + b - c) := by omega
    refine ⟨⟨a + b - c, hr⟩, ?_⟩
    have hcomm := basisFactor_commutator hdiag (B := B) (indicator S) (Pi.single m 1)
    rw [comm_single hm] at hcomm
    have hsq : basisFactor B (indicator S + Pi.single m 1) (indicator S + Pi.single m 1) =
        (∑ i ∈ S, (((binarySupport (B i) ∩ binarySupport (B m)).card / 2 : ℕ) : ZMod 2) +
          pairSum S fun i j => tripleForm (B i) (B j) (B m)) +
          basisFactor B (indicator S) (indicator S) +
          basisFactor B (Pi.single m 1) (Pi.single m 1) := by
      rw [hcomm]
      generalize basisFactor B (indicator S + Pi.single m 1) (indicator S + Pi.single m 1) = A
      generalize basisFactor B (indicator S) (indicator S) = C
      generalize basisFactor B (Pi.single m 1) (Pi.single m 1) = D
      rw [show A + C + D + C + D = A + (C + C) + (D + D) by ring, add_self', add_self', add_zero, add_zero]
    have hpf : ∀ i j : Fin k, pairForm (B i * B m) (B j * B m) = tripleForm (B i) (B j) (B m) := by
      intro i j
      simp only [pairForm, tripleForm, Pi.mul_apply]
      exact sum_congr rfl fun c _ => by
        rw [show ∀ a b d : ZMod 2, a * d * (b * d) = a * b * d from by decide]
    simp only [hpf, binarySupport_mul] at hhalf
    rw [hsq, ← hhalf, ihsq, basisFactor_single, hr, ha, hb, hc]
    simp only [Nat.mul_div_cancel_left _ (by norm_num : 0 < 4),
      Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    have hle : c ≤ a + b := by omega
    rw [Nat.cast_sub hle, Nat.cast_add, sub_eq_add']
    ring

/-! ### The code factor set -/

/-- The coordinates of a codeword: its first `k` entries. -/
def codeDecode (hk : k ≤ n) (v : Fin n → ZMod 2) : Fin k → ZMod 2 := fun i => v (Fin.castLE hk i)

/-- For a matrix whose first `k` columns form the identity, the first `k` entries of the codeword
`Σ_i y_i b_i` are its coordinates `y`. -/
theorem codeDecode_encode (hk : k ≤ n)
    (hsys : ∀ i j : Fin k, B j (Fin.castLE hk i) = if j = i then 1 else 0) (y : Fin k → ZMod 2) :
    codeDecode hk (codeEncode B y) = y := by
  funext i
  simp only [codeDecode, codeEncode, LinearMap.coe_mk, AddHom.coe_mk, hsys, mul_ite, mul_one,
    mul_zero, sum_ite_eq', mem_univ, ite_true]

/-- Every codeword is the encoding of its coordinates. -/
theorem encode_codeDecode (hk : k ≤ n)
    (hsys : ∀ i j : Fin k, B j (Fin.castLE hk i) = if j = i then 1 else 0) (X : codeOfBasis B) :
    codeEncode B (codeDecode hk X.val) = X.val := by
  obtain ⟨y, hy⟩ := X.prop
  rw [← hy, codeDecode_encode hk hsys]

/-- The code spanned by the rows is doubly even when the encoding of every coordinate vector has
weight divisible by four. -/
theorem isDoublyEven_codeOfBasis (h4 : ∀ y, 4 ∣ (binarySupport (codeEncode B y)).card) :
    IsDoublyEven (codeOfBasis B) := by
  rintro ⟨X, y, rfl⟩
  exact h4 y

/-- The factor set of the rows of a matrix `B` whose first `k` columns form the identity, as a code
factor set of the code spanned by the rows: every row meets every row evenly (`hdiag`), every
codeword has weight divisible by four (`h4`), and `θ(y, y) = |Σ_i y_i b_i| / 4` (`hsq`). -/
def codeFactorSetOfBasis (hk : k ≤ n)
    (hsys : ∀ i j : Fin k, B j (Fin.castLE hk i) = if j = i then 1 else 0)
    (hdiag : ∀ i l, tripleForm (B i) (B i) (B l) = 0)
    (h4 : ∀ y, 4 ∣ (binarySupport (codeEncode B y)).card)
    (hsq : ∀ y, basisFactor B y y = ((binarySupport (codeEncode B y)).card / 4 : ℕ)) :
    CodeFactorSet (codeOfBasis B) where
  value X Y := basisFactor B (codeDecode hk X.val) (codeDecode hk Y.val)
  zero_left Y := by
    simp [codeDecode, basisFactor, basisFactorWeights, basisFactorPairs, basisFactorTriples]
  zero_right X := by
    simp [codeDecode, basisFactor, basisFactorWeights, basisFactorPairs, basisFactorTriples]
  square X := by
    rw [hsq, encode_codeDecode hk hsys]
  commutator X Y := by
    have hadd : codeDecode hk X.val + codeDecode hk Y.val = codeDecode hk (X.val + Y.val) := rfl
    have hXYe : codeEncode B (codeDecode hk (X.val + Y.val)) = X.val + Y.val := by
      rw [← hadd, map_add, encode_codeDecode hk hsys, encode_codeDecode hk hsys]
    rw [basisFactor_commutator hdiag, hadd, hsq, hsq, hsq, hXYe, encode_codeDecode hk hsys,
      encode_codeDecode hk hsys]
    have hX : 4 ∣ (binarySupport X.val).card := by
      rw [← encode_codeDecode hk hsys X]; exact h4 _
    have hY : 4 ∣ (binarySupport Y.val).card := by
      rw [← encode_codeDecode hk hsys Y]; exact h4 _
    have hXY : 4 ∣ (binarySupport (X.val + Y.val)).card := by
      rw [← hXYe]; exact h4 _
    have key := card_add_add_two_mul X.val Y.val
    obtain ⟨a, ha⟩ := hX
    obtain ⟨b, hb⟩ := hY
    obtain ⟨c, hc⟩ := hXY
    have hi : (binarySupport X.val ∩ binarySupport Y.val).card = 2 * (a + b - c) := by omega
    rw [ha, hb, hc, hi]
    simp only [Nat.mul_div_cancel_left _ (by norm_num : 0 < 4),
      Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    have hle : c ≤ a + b := by omega
    rw [Nat.cast_sub hle, Nat.cast_add, sub_eq_add']
    ring
  associator X Y Z := by
    have hadd : ∀ U V : codeOfBasis B,
        codeDecode hk U.val + codeDecode hk V.val = codeDecode hk (U + V).val := fun _ _ => rfl
    rw [← hadd, ← hadd, basisFactor_associator hdiag, encode_codeDecode hk hsys,
      encode_codeDecode hk hsys, encode_codeDecode hk hsys, card_inter_inter_cast]

/-- The factor set of the rows of a matrix `B` whose first `k` columns form the identity, whose rows
have weights divisible by four (`hrow`), and whose rows meet one another evenly (`hdiag`), as a code
factor set of the code spanned by the rows. -/
def codeFactorSetOfRows (hk : k ≤ n)
    (hsys : ∀ i j : Fin k, B j (Fin.castLE hk i) = if j = i then 1 else 0)
    (hrow : ∀ i, 4 ∣ (binarySupport (B i)).card)
    (hdiag : ∀ i l, tripleForm (B i) (B i) (B l) = 0) :
    CodeFactorSet (codeOfBasis B) :=
  codeFactorSetOfBasis hk hsys hdiag (fun y => (basisFactor_square_of_rows hrow hdiag y).1)
    (fun y => (basisFactor_square_of_rows hrow hdiag y).2)

end Catalogue
