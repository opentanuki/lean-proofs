import Catalogue.Support.LeibnizNilpotent

/-! The even-dimensional graded filiform Lie algebras `𝔪_1(2k)` and their bracket: O000210
(Even-dimensional graded filiform Lie algebras m1(2k)) and M000460 (Bracket of the filiform Lie
algebras m1(2k)).

The Lie algebra `𝔪_1(2k)` is given by its structure constants in the basis `e_1, …, e_{2k}`,
where `e_i` has index `i - 1`, and its product is its bracket. With the degree `1` for `e_1` and
`i - 1` for `e_i` with `i ≥ 2`, the bracket is graded, which reduces the Jacobi identity to an
identity of the coefficients. The definitions make sense
for every `k`, and the record takes `k ≥ 3`. -/

namespace Catalogue

open OpenTanuki Module

namespace FiliformLieAlgebrasM1

/-- The listed brackets of `𝔪_1(2k)` before antisymmetry, with `e_i` at index `i - 1`:
`[e_1, e_i] := e_{i+1}` for `2 ≤ i ≤ 2k - 1` and `[e_j, e_{2k+1-j}] := (-1)^{j+1} e_{2k}` for
`2 ≤ j ≤ k`. -/
def listed (k : ℕ) (R : Type*) [CommRing R] (a b c : ℕ) : R :=
  (if a + 1 = 1 ∧ 2 ≤ b + 1 ∧ b + 1 ≤ 2 * k - 1 ∧ c + 1 = b + 1 + 1 then 1 else 0) +
    (if 2 ≤ a + 1 ∧ a + 1 ≤ k ∧ b + 1 = 2 * k + 1 - (a + 1) ∧ c + 1 = 2 * k then
      (-1) ^ (a + 1 + 1) else 0)

/-- The structure constants of `𝔪_1(2k)`: the listed brackets `[e_1, e_i] := e_{i+1}` for
`2 ≤ i ≤ 2k - 1` and `[e_j, e_{2k+1-j}] := (-1)^{j+1} e_{2k}` for `2 ≤ j ≤ k`, extended by
antisymmetry. -/
def tensor (k : ℕ) (R : Type*) [CommRing R] : Tensor (2 * k) (2 * k) (2 * k) R :=
  fun a b c => listed k R a b c - listed k R b a c

end FiliformLieAlgebrasM1

/-- The filiform Lie algebra `𝔪_1(2k)` over a field `F`: the Lie algebra with basis
`e_1, …, e_{2k}` whose nonzero brackets of basis elements are, up to antisymmetry,
`[e_1, e_i] := e_{i+1}` for `2 ≤ i ≤ 2k - 1` and `[e_j, e_{2k+1-j}] := (-1)^{j+1} e_{2k}` for
`2 ≤ j ≤ k`, the product of this type. -/
abbrev FiliformLieAlgebrasM1 (k : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (FiliformLieAlgebrasM1.tensor k F)

/-- The basis `e_1, …, e_{2k}` of `𝔪_1(2k)`. -/
noncomputable def FiliformLieAlgebrasM1.basis (k : ℕ) (F : Type*) [Field F] :
    Basis (Fin (2 * k)) F (FiliformLieAlgebrasM1 k F) :=
  StructAlg.basis

namespace FiliformLieAlgebrasM1

/-- The degree of the basis element at the index `a`: `1` for `e_1` and `i - 1` for `e_i` with
`i ≥ 2`, which is the index itself. -/
def degree (a : ℕ) : ℕ := if a = 0 then 1 else a

/-- The coefficient of the basis element at the index `degree a + degree b` in the listed bracket
of the basis elements at the indices `a` and `b`, without the upper bounds, which hold whenever
that basis element exists. -/
def listedWeight (k : ℕ) (R : Type*) [CommRing R] (a b : ℕ) : R :=
  (if a = 0 ∧ 1 ≤ b then 1 else 0) + (if 1 ≤ a ∧ a + 1 ≤ k ∧ a + b = 2 * k - 1 then (-1) ^ a else 0)

/-- The coefficient of the basis element at the index `degree a + degree b` in the bracket of the
basis elements at the indices `a` and `b`. -/
def weight (k : ℕ) (R : Type*) [CommRing R] (a b : ℕ) : R :=
  listedWeight k R a b - listedWeight k R b a

/-- The listed brackets in graded form: the bracket of the basis elements at the indices `a` and
`b` is a multiple of the basis element at the index `degree a + degree b`. -/
theorem listed_eq (k : ℕ) (R : Type*) [CommRing R] (a b c : ℕ) (hc : c < 2 * k) :
    listed k R a b c = if c = degree a + degree b then listedWeight k R a b else 0 := by
  have h1 : (if a + 1 = 1 ∧ 2 ≤ b + 1 ∧ b + 1 ≤ 2 * k - 1 ∧ c + 1 = b + 1 + 1 then (1 : R) else 0) =
      if c = degree a + degree b then (if a = 0 ∧ 1 ≤ b then 1 else 0) else 0 := by
    simp only [degree]
    split_ifs <;> first | rfl | (exfalso; omega)
  have h2 : (if 2 ≤ a + 1 ∧ a + 1 ≤ k ∧ b + 1 = 2 * k + 1 - (a + 1) ∧ c + 1 = 2 * k then
      ((-1) ^ (a + 1 + 1) : R) else 0) =
      if c = degree a + degree b then
        (if 1 ≤ a ∧ a + 1 ≤ k ∧ a + b = 2 * k - 1 then (-1) ^ a else 0) else 0 := by
    simp only [degree]
    split_ifs <;> first | rfl | (exfalso; omega) | ring
  rw [listed, h1, h2, listedWeight]
  split_ifs <;> simp

/-- The structure constants in graded form, with the weight `listedWeight a b - listedWeight b a`.
-/
theorem tensor_eq' (k : ℕ) (R : Type*) [CommRing R] (a b c : Fin (2 * k)) :
    tensor k R a b c = if (c : ℕ) = degree a + degree b then weight k R a b else 0 := by
  rw [tensor, listed_eq k R _ _ _ c.2, listed_eq k R _ _ _ c.2, add_comm (degree b), weight]
  split_ifs <;> simp

/-- `[e_1, e_i] = e_{i+1}`: the listed weight of `e_1` and a later basis element is `1`. -/
theorem listedWeight_zero_left (k : ℕ) (R : Type*) [CommRing R] (y : ℕ) (hy : 1 ≤ y) :
    listedWeight k R 0 y = 1 := by
  simp [listedWeight, hy]

/-- No listed bracket has `e_1` as second factor. -/
theorem listedWeight_zero_right (k : ℕ) (R : Type*) [CommRing R] (x : ℕ) :
    listedWeight k R x 0 = 0 := by
  unfold listedWeight
  split_ifs <;> first | (exfalso; omega) | simp

/-- The listed bracket of `e_{a+1}` and `e_{b+1}` with `a ≥ 1` vanishes unless `a + b = 2k - 1`. -/
theorem listedWeight_of_ne (k : ℕ) (R : Type*) [CommRing R] (x y : ℕ) (hx : 1 ≤ x)
    (h : x + y ≠ 2 * k - 1) : listedWeight k R x y = 0 := by
  unfold listedWeight
  split_ifs <;> first | (exfalso; omega) | simp

/-- Brackets of basis elements other than `e_1` vanish below the top degree. -/
theorem weight_of_lt (k : ℕ) (R : Type*) [CommRing R] (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : x + y < 2 * k - 1) : weight k R x y = 0 := by
  rw [weight, listedWeight_of_ne k R x y hx (by omega), listedWeight_of_ne k R y x hy (by omega),
    sub_zero]

/-- The identity `w(x + 1, y) + w(x, y + 1) = 0` behind the Jacobi identity with `e_1`. -/
theorem weight_succ (k : ℕ) (R : Type*) [CommRing R] (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : x + y + 2 ≤ 2 * k) : weight k R (x + 1) y + weight k R x (y + 1) = 0 := by
  rcases Nat.lt_or_ge (x + y + 2) (2 * k) with h' | h'
  · rw [weight_of_lt k R _ _ (by omega) hy (by omega),
      weight_of_lt k R _ _ hx (by omega) (by omega), add_zero]
  · have hs : x + y = 2 * k - 2 := by omega
    by_cases hxy : x = y
    · subst hxy
      simp only [weight, listedWeight]
      split_ifs <;> first | (exfalso; omega) | (exfalso; simp_all; done) | ring
    · simp only [weight, listedWeight]
      split_ifs <;> first | (exfalso; omega) | (exfalso; simp_all; done) | ring

/-- The weights are antisymmetric. -/
theorem weight_swap (k : ℕ) (R : Type*) [CommRing R] (x y : ℕ) :
    weight k R y x = -weight k R x y := by
  rw [weight, weight, neg_sub]

/-- The weight of a basis element with itself is zero. -/
theorem weight_self (k : ℕ) (R : Type*) [CommRing R] (x : ℕ) : weight k R x x = 0 := sub_self _

/-- The degree of `e_1` is `1`. -/
theorem degree_zero : degree 0 = 1 := rfl

/-- The degree of `e_{a+1}` for `a ≥ 1` is `a`. -/
theorem degree_of_pos {a : ℕ} (h : 0 < a) : degree a = a := by
  simp [degree, Nat.pos_iff_ne_zero.mp h]

/-- Every degree is positive. -/
theorem degree_pos (a : ℕ) : 0 < degree a := by
  unfold degree
  split_ifs <;> omega

/-- The weight of `e_1` and a later basis element is `1`. -/
theorem weight_zero_left (k : ℕ) (R : Type*) [CommRing R] (y : ℕ) (hy : 1 ≤ y) :
    weight k R 0 y = 1 := by
  rw [weight, listedWeight_zero_left k R y hy, listedWeight_zero_right, sub_zero]

/-- The weights satisfy the Jacobi identity in the graded form of `leibniz_of_degree`. -/
theorem weight_jacobi (k : ℕ) (R : Type*) [CommRing R] (i j l : ℕ)
    (h : degree i + degree j + degree l < 2 * k) :
    weight k R j l * weight k R i (degree j + degree l) =
      weight k R i j * weight k R (degree i + degree j) l +
        weight k R i l * weight k R j (degree i + degree l) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi <;> rcases Nat.eq_zero_or_pos j with rfl | hj <;>
    rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp only [weight_self, zero_mul, add_zero]
  · rw [weight_self, zero_mul, zero_add]
  · rw [weight_self, zero_mul, add_zero, degree_zero, degree_of_pos hj, weight_swap k R 0 j,
      add_comm 1 j, weight_swap k R 0 (j + 1)]
    ring
  · rw [degree_zero, degree_of_pos hj, degree_of_pos hl] at h ⊢
    rw [weight_of_lt k R j l hj hl (by omega), weight_zero_left k R j hj,
      weight_zero_left k R l hl, add_comm 1 j, add_comm 1 l, zero_mul, one_mul, one_mul,
      weight_succ k R j l hj hl (by omega)]
  · rw [weight_self, zero_mul, degree_zero, degree_of_pos hi, weight_swap k R 0 (i + 1)]
    ring
  · rw [degree_zero, degree_of_pos hi, degree_of_pos hl] at h ⊢
    rw [weight_of_lt k R i l hi hl (by omega), weight_zero_left k R l hl, weight_swap k R 0 i,
      weight_zero_left k R i hi, add_comm 1 l, zero_mul, add_zero, one_mul]
    linear_combination weight_succ k R i l hi hl (by omega)
  · rw [degree_zero, degree_of_pos hi, degree_of_pos hj] at h ⊢
    rw [weight_of_lt k R i j hi hj (by omega), weight_swap k R 0 j, weight_zero_left k R j hj,
      weight_swap k R 0 i, weight_zero_left k R i hi, weight_swap k R (i + 1) j, zero_mul, zero_add]
    linear_combination (-1 : R) * weight_succ k R i j hi hj (by omega)
  · rw [degree_of_pos hi, degree_of_pos hj, degree_of_pos hl] at h ⊢
    rw [weight_of_lt k R j l hj hl (by omega), weight_of_lt k R i j hi hj (by omega),
      weight_of_lt k R i l hi hl (by omega)]
    ring

/-- The bracket of `𝔪_1(2k)` is alternating. -/
theorem mul_self (k : ℕ) (F : Type*) [Field F] (x : FiliformLieAlgebrasM1 k F) : x * x = 0 :=
  StructAlg.mul_self_of_tensor (fun a b c => by simp only [tensor]; ring)
    (fun a c => by simp only [tensor, sub_self]) x

/-- The bracket of `𝔪_1(2k)` satisfies the Jacobi identity in Leibniz form. -/
theorem leibniz (k : ℕ) (F : Type*) [Field F] (x y z : FiliformLieAlgebrasM1 k F) :
    x * (y * z) = x * y * z + y * (x * z) :=
  StructAlg.leibniz_of_degree degree
    (fun a b => degree_of_pos (by have := degree_pos a; have := degree_pos b; omega))
    (weight k F) (tensor_eq' k F)
    (fun i j l _ _ _ h => weight_jacobi k F i j l h) x y z

end FiliformLieAlgebrasM1

/-- `𝔪_1(2k)` is a Lie ring whose bracket is its product. -/
instance FiliformLieAlgebrasM1.instLieRing (k : ℕ) (F : Type*) [Field F] :
    LieRing (FiliformLieAlgebrasM1 k F) :=
  StructAlg.lieRing (FiliformLieAlgebrasM1.mul_self k F) (FiliformLieAlgebrasM1.leibniz k F)

/-- `𝔪_1(2k)` is a Lie algebra over `F`. -/
instance FiliformLieAlgebrasM1.instLieAlgebra (k : ℕ) (F : Type*) [Field F] :
    LieAlgebra F (FiliformLieAlgebrasM1 k F) :=
  StructAlg.lieAlgebra (FiliformLieAlgebrasM1.mul_self k F) (FiliformLieAlgebrasM1.leibniz k F)

/-- The bracket of `𝔪_1(2k)`, the bilinear map `(x, y) ↦ [x, y]`. -/
noncomputable def filiformLieBracketM1 (k : ℕ) (F : Type*) [Field F] :
    FiliformLieAlgebrasM1 k F →ₗ[F] FiliformLieAlgebrasM1 k F →ₗ[F] FiliformLieAlgebrasM1 k F :=
  LinearMap.mul F (FiliformLieAlgebrasM1 k F)

/-- The bracket map of `𝔪_1(2k)` is the Lie bracket. -/
theorem filiformLieBracketM1_apply (k : ℕ) (F : Type*) [Field F] (x y : FiliformLieAlgebrasM1 k F) :
    filiformLieBracketM1 k F x y = ⁅x, y⁆ :=
  rfl

end Catalogue
