import Catalogue.TruncatedPolynomialAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.StructuredMatMul

/-! Multiplication in `R[x]/(x^8)` has tensor rank at most `22` over every field of characteristic
`2`: twenty-two products of linear forms compute it modulo 2. -/

namespace TruncatedPolynomialAlgebras.R020362
open OpenTanuki Catalogue SparseDecomposition Module

theorem coefficient_append_int {ι : Type} [DecidableEq ι] (xs ys : List (ι × ℤ)) (i : ι) :
    coefficient (xs ++ ys) i = coefficient xs i + coefficient ys i := by
  simp only [coefficient, List.map_append, List.sum_append]

theorem coefficient_map_mul_int {ι : Type} [DecidableEq ι] (q : ℤ) (xs : List (ι × ℤ)) (i : ι) :
    coefficient (xs.map fun e => (e.1, q * e.2)) i = q * coefficient xs i := by
  induction xs with
  | nil => simp [coefficient]
  | cons x xs ih =>
    simp only [coefficient, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add]
    split_ifs <;> simp

/-- An integer decomposition of `D T + q E` bounds the tensor rank of `T` over every commutative
ring in which `q` vanishes and `D` is a unit. -/
theorem tensorRank_le_of_check_mod {m n k : ℕ} (T : Tensor m n k ℤ) (D q : ℤ)
    (err : Fin m → Slice n k ℤ) (terms : List (Term m n k ℤ))
    (h : check terms (fun i => StructuredMatMul.denseSlices (fun i j o => D * T i j o) i ++
      (err i).map fun e => (e.1, q * e.2)) = true)
    (S : Type) [CommRing S] (hq : (q : S) = 0) (hD : IsUnit (D : S)) :
    tensorRank (fun i j o => (T i j o : S)) ≤ terms.length := by
  have d := ((ofCheck terms _ h).map (Int.castRingHom S)).smul (hD.unit⁻¹ : Sˣ).val
  have hT : ((hD.unit⁻¹ : Sˣ).val • fun i j o => (Int.castRingHom S) (toTensor (fun i =>
      StructuredMatMul.denseSlices (fun i j o => D * T i j o) i ++
        (err i).map fun e => (e.1, q * e.2)) i j o)) = fun i j o => (T i j o : S) := by
    funext i j o
    have hd : coefficient (StructuredMatMul.denseSlices (fun i j o => D * T i j o) i) (j, o) =
        D * T i j o :=
      congrFun (congrFun (congrFun (StructuredMatMul.toTensor_denseSlices
        (fun i j o => D * T i j o)) i) j) o
    simp only [toTensor, coefficient_append_int, coefficient_map_mul_int, hd, Pi.smul_apply,
      smul_eq_mul, eq_intCast, Int.cast_add, Int.cast_mul, hq, zero_mul, add_zero, ← mul_assoc]
    rw [show ((hD.unit⁻¹ : Sˣ) : S) * (D : S) = 1 from hD.val_inv_mul, one_mul]
  exact tensorRank_le (hT ▸ d)

/-- The structure tensor of `R[x]/(x^8)` in the basis `1, x, …, x^7` as an integer table. -/
def Tz : Tensor 8 8 8 ℤ := fun i j k => if (i : ℕ) + j = k then 1 else 0

/-- In the basis `1, x, …, x^(n-1)` of `R[x]/(x^n)`, the product of `x^i` and `x^j` is `x^(i+j)`
when `i + j < n` and `0` otherwise. -/
theorem structureTensor_truncated (R : Type) [CommRing R] (n : ℕ) (i j k : Fin n) :
    structureTensor (TruncatedPolynomialAlgebras.basis n R) i j k =
      ((if (i : ℕ) + j = k then 1 else 0 : ℤ) : R) := by
  rw [structureTensor_apply]
  simp only [TruncatedPolynomialAlgebras.basis, monicQuotientBasis_apply, ← pow_add]
  by_cases h : (i : ℕ) + j < n
  · rw [show AdjoinRoot.root (Polynomial.X ^ n : Polynomial R) ^ ((i : ℕ) + j) =
        monicQuotientBasis (Polynomial.X ^ n) n (Polynomial.degree_X_pow_le n)
          (Polynomial.coeff_X_pow_self n) ⟨(i : ℕ) + j, h⟩ by
        rw [monicQuotientBasis_apply], Basis.repr_self, Finsupp.single_apply]
    by_cases hk : (i : ℕ) + j = k
    · simp [hk]
    · simp [hk, Fin.ext_iff]
  · have hz : AdjoinRoot.root (Polynomial.X ^ n : Polynomial R) ^ ((i : ℕ) + j) = 0 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      rw [hm, pow_add, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self, zero_mul]
    have hk : (i : ℕ) + j ≠ k := fun e => h (e ▸ k.isLt)
    simp [hz, hk]

def termsPart0 : List (Term 8 8 8 ℤ) := [
  ⟨[(0, 1)], [(0, 1)], [(0, 1), (3, 1), (6, 1), (7, 1)]⟩,
  ⟨[(0, 1), (2, 1)], [(0, 1), (2, 1)], [(2, 1), (3, 1), (4, 1), (6, 1), (7, 1)]⟩,
  ⟨[(1, 1), (3, 1)], [(1, 1), (3, 1)], [(2, 1), (3, 1), (6, 1), (7, 1)]⟩,
  ⟨[(0, 1), (2, 1), (3, 1)], [(0, 1), (2, 1), (3, 1)], [(2, 1), (5, 1), (7, 1)]⟩,
  ⟨[(4, 1)], [(4, 1)], [(2, 1), (3, 1), (5, 1), (6, 1), (7, 1)]⟩,
  ⟨[(0, 1), (3, 1), (4, 1)], [(0, 1), (3, 1), (4, 1)], [(2, 1), (3, 1), (5, 1), (7, 1)]⟩,
  ⟨[(5, 1)], [(5, 1)], [(1, 1), (2, 1), (4, 1), (5, 1)]⟩,
  ⟨[(0, 1), (5, 1)], [(0, 1), (5, 1)], [(1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1)]⟩,
  ⟨[(0, 1), (4, 1), (6, 1)], [(0, 1), (4, 1), (6, 1)], [(6, 1), (7, 1)]⟩,
  ⟨[(0, 1), (1, 1), (4, 1), (6, 1)], [(0, 1), (1, 1), (4, 1), (6, 1)], [(7, 1)]⟩,
  ⟨[(2, 1), (4, 1)], [(2, 1), (4, 1)], [(4, 1), (7, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (4, 1)], [(0, 1), (1, 1), (2, 1), (4, 1)], [(2, 1), (4, 1), (6, 1), (7, 1)]⟩,
  ⟨[(2, 1), (3, 1), (4, 1)], [(2, 1), (3, 1), (4, 1)], [(3, 1), (4, 1), (6, 1)]⟩,
  ⟨[(1, 1), (2, 1), (3, 1), (4, 1)], [(1, 1), (2, 1), (3, 1), (4, 1)], [(2, 1), (4, 1), (5, 1), (6, 1)]⟩,
  ⟨[(1, 1), (5, 1)], [(1, 1), (5, 1)], [(1, 1), (2, 1), (4, 1)]⟩,
  ⟨[(0, 1), (1, 1), (5, 1)], [(0, 1), (1, 1), (5, 1)], [(1, 1), (2, 1), (4, 1), (6, 1)]⟩,
  ⟨[(4, 1), (6, 1)], [(4, 1), (6, 1)], [(6, 1)]⟩,
  ⟨[(1, 1), (2, 1), (3, 1)], [(1, 1), (2, 1), (3, 1)], [(3, 1), (5, 1), (7, 1)]⟩,
  ⟨[(0, 1), (2, 1), (5, 1)], [(0, 1), (2, 1), (5, 1)], [(7, 1)]⟩,
  ⟨[(0, 1), (2, 1), (4, 1)], [(0, 1), (2, 1), (4, 1)], [(3, 1), (5, 1)]⟩,
  ⟨[(7, 1)], [(7, 1)], [(7, 1)]⟩,
  ⟨[(0, 1), (7, 1)], [(0, 1), (7, 1)], [(7, 1)]⟩
]

def terms : List (Term 8 8 8 ℤ) :=
  termsPart0

/-- An integer tensor `E` such that the terms sum to `1 T + 2 E`. -/
def err : Fin 8 → Slice 8 8 ℤ := ![
  [((0, 1), 1), ((0, 2), 3), ((0, 3), 2), ((0, 4), 2), ((0, 5), 2), ((0, 6), 3), ((0, 7), 5), ((1, 2), 1), ((1, 4), 1), ((1, 6), 1), ((1, 7), 1), ((2, 2), 1), ((2, 3), 1), ((2, 4), 1), ((2, 5), 1), ((2, 6), 1), ((2, 7), 2), ((3, 2), 1), ((3, 5), 1), ((3, 7), 1), ((4, 2), 1), ((4, 3), 1), ((4, 5), 1), ((4, 6), 1), ((4, 7), 2), ((5, 1), 1), ((5, 2), 1), ((5, 4), 1), ((5, 6), 1), ((5, 7), 1), ((6, 7), 1)],
  [((0, 2), 1), ((0, 4), 1), ((0, 6), 1), ((0, 7), 1), ((1, 1), 1), ((1, 2), 2), ((1, 3), 1), ((1, 4), 2), ((1, 5), 1), ((1, 6), 2), ((1, 7), 2), ((2, 2), 1), ((2, 4), 1), ((2, 5), 1), ((2, 6), 1), ((2, 7), 1), ((3, 2), 1), ((3, 3), 1), ((3, 5), 1), ((3, 6), 1), ((3, 7), 1), ((4, 2), 1), ((4, 4), 1), ((4, 6), 1), ((4, 7), 1), ((5, 1), 1), ((5, 2), 1), ((5, 4), 1)],
  [((0, 2), 1), ((0, 3), 1), ((0, 4), 1), ((0, 5), 1), ((0, 6), 1), ((0, 7), 2), ((1, 2), 1), ((1, 4), 1), ((1, 5), 1), ((1, 6), 1), ((1, 7), 1), ((2, 2), 2), ((2, 3), 2), ((2, 4), 2), ((2, 5), 2), ((2, 6), 2), ((2, 7), 3), ((3, 2), 1), ((3, 3), 1), ((3, 4), 1), ((3, 5), 1), ((3, 6), 1), ((3, 7), 1), ((4, 2), 1), ((4, 3), 1), ((4, 4), 2), ((4, 5), 1), ((4, 6), 1), ((4, 7), 1)],
  [((0, 2), 1), ((0, 5), 1), ((0, 7), 1), ((1, 2), 1), ((1, 3), 1), ((1, 5), 1), ((1, 6), 1), ((1, 7), 1), ((2, 2), 1), ((2, 3), 1), ((2, 4), 1), ((2, 5), 1), ((2, 6), 1), ((2, 7), 1), ((3, 2), 2), ((3, 3), 2), ((3, 4), 1), ((3, 5), 2), ((3, 6), 1), ((3, 7), 2), ((4, 2), 1), ((4, 3), 1), ((4, 4), 1), ((4, 5), 1), ((4, 6), 1)],
  [((0, 2), 1), ((0, 3), 1), ((0, 5), 1), ((0, 6), 1), ((0, 7), 2), ((1, 2), 1), ((1, 4), 1), ((1, 6), 1), ((1, 7), 1), ((2, 2), 1), ((2, 3), 1), ((2, 4), 2), ((2, 5), 1), ((2, 6), 1), ((2, 7), 1), ((3, 2), 1), ((3, 3), 1), ((3, 4), 1), ((3, 5), 1), ((3, 6), 1), ((4, 2), 2), ((4, 3), 2), ((4, 4), 2), ((4, 5), 2), ((4, 6), 3), ((4, 7), 3), ((6, 6), 1), ((6, 7), 1)],
  [((0, 1), 1), ((0, 2), 1), ((0, 4), 1), ((0, 6), 1), ((0, 7), 1), ((1, 1), 1), ((1, 2), 1), ((1, 4), 1), ((5, 1), 2), ((5, 2), 2), ((5, 4), 2), ((5, 5), 1), ((5, 6), 1), ((5, 7), 1)],
  [((0, 7), 1), ((4, 6), 1), ((4, 7), 1), ((6, 6), 1), ((6, 7), 1)],
  [((7, 7), 1)]
]

/-- `1` times the integer structure tensor plus `2` times `E`, slice by slice. -/
def target : Fin 8 → Slice 8 8 ℤ := fun i =>
  StructuredMatMul.denseSlices (fun i j o => 1 * Tz i j o) i ++
    (err i).map fun e => (e.1, 2 * e.2)

theorem slice0 : checkSlice terms 0 (target 0) = true := by
  decide +kernel

theorem slice1 : checkSlice terms 1 (target 1) = true := by
  decide +kernel

theorem slice2 : checkSlice terms 2 (target 2) = true := by
  decide +kernel

theorem slice3 : checkSlice terms 3 (target 3) = true := by
  decide +kernel

theorem slice4 : checkSlice terms 4 (target 4) = true := by
  decide +kernel

theorem slice5 : checkSlice terms 5 (target 5) = true := by
  decide +kernel

theorem slice6 : checkSlice terms 6 (target 6) = true := by
  decide +kernel

theorem slice7 : checkSlice terms 7 (target 7) = true := by
  decide +kernel

theorem checked : check terms target = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3
  · exact slice4
  · exact slice5
  · exact slice6
  · exact slice7

theorem length_terms : terms.length = 22 := by
  decide +kernel

theorem main (R : Type) [Field R] [CharP R 2] :
    OpenTanuki.bilinearRank (Catalogue.truncatedPolynomialMultiplication 8 R) ≤ 22 := by
  have h := tensorRank_le_of_check_mod Tz 1 2 err terms checked R
    (by push_cast; exact CharTwo.two_eq_zero) (by simp)
  have e : (fun i j o => ((Tz i j o : ℤ) : R)) =
      structureTensor (TruncatedPolynomialAlgebras.basis 8 R) := by
    funext a b c
    exact (structureTensor_truncated R 8 a b c).symm
  rw [e, length_terms] at h
  exact (algebraRank_eq (TruncatedPolynomialAlgebras.basis 8 R)).trans_le h

end TruncatedPolynomialAlgebras.R020362