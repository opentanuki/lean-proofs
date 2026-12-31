import Catalogue.Maps.ToeplitzPlusHankelMatrixVectorProduct
import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.NaiveBounds
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the product of an `n × n` Toeplitz-plus-Hankel matrix, given by its
`4n - 4` values, and a vector has tensor rank `4n - 4`. The lower bound: the values determine the
matrix. The upper bound: the Toeplitz part `∑_j t_{i-j} v_j` is the sum over `2n - 1` interpolation
points `α` of `λ_α(t) (∑_j α^(n-1-j) v_j) α^i`, and the Hankel part `∑_j h_{i+j} v_j` is the sum of
`λ_α(h) (∑_j α^j v_j) α^i`, where `λ_α` are the rows of the inverse Vandermonde matrix. At `α = 1`
and `α = -1` the two vector forms agree up to the sign `(-1)^(n-1)`, so those Hankel products join
the Toeplitz ones, leaving `(2n - 1) + (2n - 3)` products. -/

namespace MatrixAlgebras.R000177
open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- The row of the entry of the matrix that witnesses the coordinate `a`: the first row or the
first column of a diagonal for a Toeplitz coordinate, and the middle of an antidiagonal for a Hankel
coordinate. -/
def witnessRow (n : ℕ) (a : Fin (4 * n - 4)) : Fin n :=
  if h1 : (a : ℕ) < 2 * n - 1 then
    (if h2 : n - 1 ≤ (a : ℕ) then ⟨a - (n - 1), by omega⟩ else ⟨0, by omega⟩)
  else ⟨((a : ℕ) - (2 * n - 3) + 1) / 2, by have := a.isLt; omega⟩

/-- The column of the entry of the matrix that witnesses the coordinate `a`. -/
def witnessCol (n : ℕ) (a : Fin (4 * n - 4)) : Fin n :=
  if h1 : (a : ℕ) < 2 * n - 1 then
    (if h2 : n - 1 ≤ (a : ℕ) then ⟨0, by omega⟩ else ⟨n - 1 - a, by omega⟩)
  else ⟨((a : ℕ) - (2 * n - 3)) / 2, by have := a.isLt; omega⟩

/-- The three cases of the witnessing entry: below the main diagonal, above it, and on an
antidiagonal. -/
theorem witness_cases (n : ℕ) (a : Fin (4 * n - 4)) :
    ((a : ℕ) < 2 * n - 1 ∧ n - 1 ≤ (a : ℕ) ∧ (witnessRow n a : ℕ) = a - (n - 1) ∧
      (witnessCol n a : ℕ) = 0) ∨
    ((a : ℕ) < 2 * n - 1 ∧ (a : ℕ) < n - 1 ∧ (witnessRow n a : ℕ) = 0 ∧
      (witnessCol n a : ℕ) = n - 1 - a) ∨
    (2 * n - 1 ≤ (a : ℕ) ∧ (witnessRow n a : ℕ) = ((a : ℕ) - (2 * n - 3) + 1) / 2 ∧
      (witnessCol n a : ℕ) = ((a : ℕ) - (2 * n - 3)) / 2) := by
  unfold witnessRow witnessCol
  split_ifs with h1 h2 <;> dsimp only <;> omega

/-- The coefficient of the coordinate `a` in the entry `(i, j)` of the matrix: `1` for the Toeplitz
value `t_{i-j}` and `1` for the Hankel value `h_{i+j+2}` when `i + j ≥ 2`. -/
theorem coefficient (n : ℕ) (hn : 2 ≤ n) (F : Type*) [Field F] (a : Fin (4 * n - 4)) (i j : Fin n) :
    toeplitzPlusHankelMatrixVectorProduct F n hn (Pi.single a 1) (Pi.single j 1) i =
      (if (a : ℕ) = i + (n - 1) - j then 1 else 0) +
        (if 2 ≤ (i : ℕ) + j ∧ (a : ℕ) = 2 * n - 3 + i + j then 1 else 0) := by
  simp only [toeplitzPlusHankelMatrixVectorProduct, LinearMap.mk₂_apply]
  rw [Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same, mul_one]
    congr 1
    · simp [Pi.single_apply, Fin.ext_iff, eq_comm]
    · by_cases h : 2 ≤ (i : ℕ) + j
      · simp [h, Pi.single_apply, Fin.ext_iff, eq_comm]
      · simp [h]
  · intro j' _ hj'
    simp [Pi.single_eq_of_ne hj']
  · simp

/-- The values determine the matrix, which bounds the rank from below. -/
theorem lower (n : ℕ) (hn : 2 ≤ n) (F : Type*) [Field F] :
    4 * n - 4 ≤ bilinearRank (toeplitzPlusHankelMatrixVectorProduct F n hn) := by
  let r : Fin (4 * n - 4) → ℕ := fun a =>
    if (a : ℕ) < 2 * n - 1 then (if n - 2 ≤ (a : ℕ) ∧ (a : ℕ) ≤ n then 0 else 2) else 1
  have h := card_le_bilinearRank_of_triangular (Pi.basisFun F (Fin (4 * n - 4)))
    (toeplitzPlusHankelMatrixVectorProduct F n hn) (fun a => Pi.single (witnessCol n a) 1)
    (fun a => LinearMap.proj (witnessRow n a)) r (fun a => ?_) (fun a a' hne hz => ?_)
  · rwa [Fintype.card_fin] at h
  · simp only [Pi.basisFun_apply, LinearMap.coe_proj, Function.eval, coefficient]
    have ha := a.isLt
    rcases witness_cases n a with h' | h' | h'
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      simp
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      simp
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp
  · simp only [Pi.basisFun_apply, LinearMap.coe_proj, Function.eval, coefficient] at hz
    have ha := a.isLt
    have ha' := a'.isLt
    have hne' : (a' : ℕ) ≠ a := fun h => hne (Fin.ext h)
    have hz' : (a' : ℕ) = (witnessRow n a : ℕ) + (n - 1) - witnessCol n a ∨
        (2 ≤ (witnessRow n a : ℕ) + witnessCol n a ∧
          (a' : ℕ) = 2 * n - 3 + witnessRow n a + witnessCol n a) := by
      by_cases h1 : (a' : ℕ) = (witnessRow n a : ℕ) + (n - 1) - witnessCol n a
      · exact Or.inl h1
      · by_cases h2 : 2 ≤ (witnessRow n a : ℕ) + witnessCol n a ∧
            (a' : ℕ) = 2 * n - 3 + witnessRow n a + witnessCol n a
        · exact Or.inr h2
        · rw [ite_eq_right h1, ite_eq_right h2] at hz
          simp at hz
    simp only [r]
    rcases hz' with h1 | h1 <;> rcases witness_cases n a with h' | h' | h' <;> split_ifs <;> omega


/-- The interpolation points `-(n-1), …, n-1`. -/
noncomputable def pts (n : ℕ) (k : Fin (2 * n - 1)) : ℂ := ((k : ℕ) : ℂ) - ((n : ℂ) - 1)

theorem pts_injective (n : ℕ) : Function.Injective (pts n) := by
  intro a b h
  simp only [pts, sub_left_inj, Nat.cast_inj] at h
  exact Fin.ext h

/-- The inverse of the Vandermonde matrix of the points. -/
noncomputable def W (n : ℕ) : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) ℂ :=
  (Matrix.vandermonde (pts n))⁻¹

theorem W_mul (n : ℕ) : W n * Matrix.vandermonde (pts n) = 1 :=
  Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr (pts_injective n)))

/-- Interpolation: a vector of values is recovered from the weighted powers of the points. -/
theorem interp (n : ℕ) (c : Fin (2 * n - 1) → ℂ) (x : ℕ) (hx : x < 2 * n - 1) :
    ∑ k, (∑ e, W n e k * c e) * pts n k ^ x = c ⟨x, hx⟩ := by
  calc ∑ k, (∑ e, W n e k * c e) * pts n k ^ x = ∑ e, c e * ∑ k, W n e k * pts n k ^ x := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ e, c e * (if e = ⟨x, hx⟩ then 1 else 0) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        have h := congrFun (congrFun (W_mul n) e) ⟨x, hx⟩
        rw [Matrix.mul_apply] at h
        simp only [Matrix.vandermonde_apply, Matrix.one_apply] at h
        rw [h]
    _ = c ⟨x, hx⟩ := by simp

/-- The Toeplitz values `t_{e-(n-1)}` for `0 ≤ e ≤ 2n - 2`. -/
def tpar (n : ℕ) (hn : 2 ≤ n) (M : Fin (4 * n - 4) → ℂ) (e : Fin (2 * n - 1)) : ℂ :=
  M ⟨e, by have := e.2; omega⟩

/-- The Hankel values `h_{e+2}` for `0 ≤ e ≤ 2n - 2`, with `h_2 = h_3 = 0`. -/
def gpar (n : ℕ) (hn : 2 ≤ n) (M : Fin (4 * n - 4) → ℂ) (e : Fin (2 * n - 1)) : ℂ :=
  if h : 2 ≤ (e : ℕ) then M ⟨2 * n - 3 + e, by have := e.2; omega⟩ else 0

theorem gpar_add (n : ℕ) (hn : 2 ≤ n) (M M' : Fin (4 * n - 4) → ℂ) (e : Fin (2 * n - 1)) :
    gpar n hn (M + M') e = gpar n hn M e + gpar n hn M' e := by
  unfold gpar
  split_ifs <;> simp

theorem gpar_smul (n : ℕ) (hn : 2 ≤ n) (c : ℂ) (M : Fin (4 * n - 4) → ℂ) (e : Fin (2 * n - 1)) :
    gpar n hn (c • M) e = c * gpar n hn M e := by
  unfold gpar
  split_ifs <;> simp

/-- The interpolation weight `k` of the Toeplitz values. -/
noncomputable def lamT (n : ℕ) (hn : 2 ≤ n) (k : Fin (2 * n - 1)) :
    (Fin (4 * n - 4) → ℂ) →ₗ[ℂ] ℂ where
  toFun M := ∑ e, W n e k * tpar n hn M e
  map_add' M M' := by
    simp only [tpar, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [tpar, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring

/-- The interpolation weight `k` of the Hankel values. -/
noncomputable def lamH (n : ℕ) (hn : 2 ≤ n) (k : Fin (2 * n - 1)) :
    (Fin (4 * n - 4) → ℂ) →ₗ[ℂ] ℂ where
  toFun M := ∑ e, W n e k * gpar n hn M e
  map_add' M M' := by
    simp only [gpar_add, mul_add, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [gpar_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring

/-- The vector form of the Toeplitz products at the point `k`. -/
noncomputable def bT (n : ℕ) (k : Fin (2 * n - 1)) : (Fin n → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ j : Fin n, pts n k ^ (n - 1 - (j : ℕ)) * v j
  map_add' v v' := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring

/-- The vector form of the Hankel products at the point `k`. -/
noncomputable def bH (n : ℕ) (k : Fin (2 * n - 1)) : (Fin n → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ j : Fin n, pts n k ^ (j : ℕ) * v j
  map_add' v v' := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring

/-- The output vector of the products at the point `k`, the powers of the point. -/
noncomputable def cv (n : ℕ) (k : Fin (2 * n - 1)) : Fin n → ℂ := fun i => pts n k ^ (i : ℕ)

theorem lamT_apply (n : ℕ) (hn : 2 ≤ n) (k : Fin (2 * n - 1)) (M : Fin (4 * n - 4) → ℂ) :
    lamT n hn k M = ∑ e, W n e k * tpar n hn M e := rfl

theorem lamH_apply (n : ℕ) (hn : 2 ≤ n) (k : Fin (2 * n - 1)) (M : Fin (4 * n - 4) → ℂ) :
    lamH n hn k M = ∑ e, W n e k * gpar n hn M e := rfl

theorem bT_apply (n : ℕ) (k : Fin (2 * n - 1)) (v : Fin n → ℂ) :
    bT n k v = ∑ j : Fin n, pts n k ^ (n - 1 - (j : ℕ)) * v j := rfl

theorem bH_apply (n : ℕ) (k : Fin (2 * n - 1)) (v : Fin n → ℂ) :
    bH n k v = ∑ j : Fin n, pts n k ^ (j : ℕ) * v j := rfl

/-- The Toeplitz part of the product, by interpolation at the `2n - 1` points. -/
theorem toeplitz_sum (n : ℕ) (hn : 2 ≤ n) (M : Fin (4 * n - 4) → ℂ) (v : Fin n → ℂ)
    (i : Fin n) :
    ∑ k, lamT n hn k M * bT n k v * cv n k i =
      ∑ j : Fin n, M ⟨i + (n - 1) - j, by omega⟩ * v j := by
  have h1 : ∀ k, lamT n hn k M * bT n k v * cv n k i =
      ∑ j : Fin n, ((∑ e, W n e k * tpar n hn M e) * pts n k ^ (n - 1 - (j : ℕ) + i)) * v j := by
    intro k
    rw [lamT_apply, bT_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [cv]; rw [pow_add]; ring
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, interp n _ _ (by omega)]
  congr 2
  simp only [tpar]
  congr 1
  ext
  simp only
  omega

/-- The Hankel part of the product, by interpolation at the `2n - 1` points. -/
theorem hankel_sum (n : ℕ) (hn : 2 ≤ n) (M : Fin (4 * n - 4) → ℂ) (v : Fin n → ℂ)
    (i : Fin n) :
    ∑ k, lamH n hn k M * bH n k v * cv n k i =
      ∑ j : Fin n, (if _h : 2 ≤ (i : ℕ) + j then M ⟨2 * n - 3 + i + j, by omega⟩ else 0) * v j := by
  have h1 : ∀ k, lamH n hn k M * bH n k v * cv n k i =
      ∑ j : Fin n, ((∑ e, W n e k * gpar n hn M e) * pts n k ^ ((j : ℕ) + i)) * v j := by
    intro k
    rw [lamH_apply, bH_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [cv]; rw [pow_add]; ring
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, interp n _ _ (by omega)]
  congr 1
  simp only [gpar]
  split_ifs with h1 h2 h2
  · congr 1
    ext
    simp only
    omega
  · exfalso
    omega
  · exfalso
    omega
  · rfl

/-- `(-1)^(n-1) (-1)^(n-1-j) = (-1)^j` for `j ≤ n - 1`. -/
theorem neg_one_pow_merge (n j : ℕ) (hj : j ≤ n - 1) :
    (-1 : ℂ) ^ (n - 1) * (-1) ^ (n - 1 - j) = (-1) ^ j := by
  rw [← pow_add, show n - 1 + (n - 1 - j) = j + 2 * (n - 1 - j) by omega, pow_add, pow_mul]
  simp

/-- The index of the point `1`. -/
def kp (n : ℕ) (hn : 2 ≤ n) : Fin (2 * n - 1) := ⟨n, by omega⟩

/-- The index of the point `-1`. -/
def km (n : ℕ) (hn : 2 ≤ n) : Fin (2 * n - 1) := ⟨n - 2, by omega⟩

theorem pts_kp (n : ℕ) (hn : 2 ≤ n) : pts n (kp n hn) = 1 := by
  simp only [pts, kp]
  ring

theorem pts_km (n : ℕ) (hn : 2 ≤ n) : pts n (km n hn) = -1 := by
  simp only [pts, km]
  rw [Nat.cast_sub hn]
  push_cast
  ring

theorem kp_ne_km (n : ℕ) (hn : 2 ≤ n) : kp n hn ≠ km n hn := by
  intro h
  have := congrArg Fin.val h
  simp only [kp, km] at this
  omega

/-- The weight with which the Hankel products at the points `1` and `-1` join the Toeplitz
products there. -/
noncomputable def mu (n : ℕ) (hn : 2 ≤ n) (k : Fin (2 * n - 1)) : ℂ :=
  if k = kp n hn then 1 else if k = km n hn then (-1) ^ (n - 1) else 0

/-- At the points `1` and `-1` the Hankel vector form is a multiple of the Toeplitz one. -/
theorem merge (n : ℕ) (hn : 2 ≤ n) (v : Fin n → ℂ) (k : Fin (2 * n - 1)) :
    mu n hn k * bT n k v = if k = kp n hn ∨ k = km n hn then bH n k v else 0 := by
  simp only [mu, bT_apply, bH_apply]
  by_cases h1 : k = kp n hn
  · subst h1
    simp [pts_kp]
  · by_cases h2 : k = km n hn
    · subst h2
      rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left (Or.inr rfl), pts_km, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, neg_one_pow_merge n j (by omega)]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by tauto), zero_mul]

/-- The products: the `2n - 1` Toeplitz products, joined at the points `1` and `-1` with the
Hankel products there, and the `2n - 3` other Hankel products. -/
theorem decomp (n : ℕ) (hn : 2 ≤ n) (M : Fin (4 * n - 4) → ℂ) (v : Fin n → ℂ) :
    toeplitzPlusHankelMatrixVectorProduct ℂ n hn M v =
      ∑ x ∈ (Finset.univ : Finset (Fin (2 * n - 1))).disjSum
          (Finset.univ.filter fun k => ¬ (k = kp n hn ∨ k = km n hn)),
        (Sum.elim (fun k => lamT n hn k + mu n hn k • lamH n hn k) (fun k => lamH n hn k) x M *
          Sum.elim (fun k => bT n k) (fun k => bH n k) x v) •
          Sum.elim (fun k => cv n k) (fun k => cv n k) x := by
  funext i
  rw [Finset.sum_disjSum, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, LinearMap.add_apply,
    LinearMap.smul_apply]
  have e1 : ∀ k, (lamT n hn k M + mu n hn k * lamH n hn k M) * bT n k v * cv n k i =
      lamT n hn k M * bT n k v * cv n k i +
        (if k = kp n hn ∨ k = km n hn then lamH n hn k M * bH n k v * cv n k i else 0) := by
    intro k
    have hm := merge n hn v k
    have hr : (lamT n hn k M + mu n hn k * lamH n hn k M) * bT n k v * cv n k i =
        lamT n hn k M * bT n k v * cv n k i +
          lamH n hn k M * (mu n hn k * bT n k v) * cv n k i := by ring
    rw [hr, hm]
    split_ifs <;> ring
  simp only [e1, Finset.sum_add_distrib, ← Finset.sum_filter]
  rw [add_assoc, Finset.sum_filter_add_sum_filter_not, toeplitz_sum, hankel_sum,
    ← Finset.sum_add_distrib]
  simp only [toeplitzPlusHankelMatrixVectorProduct, LinearMap.mk₂_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The number of products is `4n - 4`. -/
theorem card_index (n : ℕ) (hn : 2 ≤ n) :
    ((Finset.univ : Finset (Fin (2 * n - 1))).disjSum
      (Finset.univ.filter fun k => ¬ (k = kp n hn ∨ k = km n hn))).card = 4 * n - 4 := by
  rw [Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
  have h2 : (Finset.univ.filter fun k : Fin (2 * n - 1) => k = kp n hn ∨ k = km n hn).card = 2 := by
    rw [Finset.filter_or, Finset.filter_eq', Finset.filter_eq', ite_eq_left (Finset.mem_univ _),
      ite_eq_left (Finset.mem_univ _), Finset.card_union_of_disjoint
        (Finset.disjoint_singleton.mpr (kp_ne_km n hn))]
    simp
  have h3 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * n - 1)))) (fun k => k = kp n hn ∨ k = km n hn)
  rw [Finset.card_univ, Fintype.card_fin, h2] at h3
  omega

/-- The tensor rank is at most `4n - 4`. -/
theorem upper (n : ℕ) (hn : 2 ≤ n) :
    bilinearRank (toeplitzPlusHankelMatrixVectorProduct ℂ n hn) ≤ 4 * n - 4 := by
  exact (bilinearRank_le_card_of_eq_sum _ _ _ _ (decomp n hn)).trans (card_index n hn).le

theorem main (n : ℕ) (hn : 2 ≤ n) :
    OpenTanuki.bilinearRank (Catalogue.toeplitzPlusHankelMatrixVectorProduct ℂ n hn) = (4 * n - 4) := by
  exact le_antisymm (upper n hn) (lower n hn ℂ)

end MatrixAlgebras.R000177