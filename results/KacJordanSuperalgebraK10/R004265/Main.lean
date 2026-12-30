import Mathlib.Basic.Complex.Basic
import Catalogue.KacJordanSuperalgebraK10
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.StructuredMatMul

/-! Multiplication in the Kac Jordan superalgebra `K_10` has tensor rank at most `61` over `ℂ`:
fifty-eight products of linear forms compute twice its structure tensor, which is integral. -/

namespace KacJordanSuperalgebraK10.R004265
open OpenTanuki Catalogue SparseDecomposition

/-- Twice the listed products of `K_10`, as integers. -/
def listedZ (a b c : ℕ) : ℤ :=
  match a, b with
  | 0, 0 => if c = 0 then 2 else 0
  | 5, 5 => if c = 5 then 2 else 0
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 => if c = b then 2 else 0
  | 0, 6 | 0, 7 | 0, 8 | 0, 9 | 5, 6 | 5, 7 | 5, 8 | 5, 9 => if c = b then 1 else 0
  | 8, 6 => if c = 1 then 2 else 0
  | 8, 7 => if c = 2 then 2 else 0
  | 9, 6 => if c = 3 then 2 else 0
  | 9, 7 => if c = 4 then 2 else 0
  | 6, 7 | 8, 9 => if c = 0 then 2 else if c = 5 then -6 else 0
  | 1, 4 => if c = 0 then 4 else 0
  | 2, 3 => if c = 0 then -4 else 0
  | 1, 7 => if c = 8 then -2 else 0
  | 1, 9 => if c = 6 then 2 else 0
  | 2, 6 => if c = 8 then 2 else 0
  | 2, 9 => if c = 7 then 2 else 0
  | 3, 7 => if c = 9 then -2 else 0
  | 3, 8 => if c = 6 then -2 else 0
  | 4, 6 => if c = 9 then 2 else 0
  | 4, 8 => if c = 7 then -2 else 0
  | _, _ => 0

/-- Twice the structure tensor of `K_10`, as integers. -/
def T2 : Tensor 10 10 10 ℤ := fun a b c =>
  listedZ a b c + if a ≠ b then (if 6 ≤ (a : ℕ) ∧ 6 ≤ (b : ℕ) then -1 else 1) * listedZ b a c else 0

set_option maxHeartbeats 4000000 in
theorem listed_cast_nat (F : Type) [Field F] [Invertible (2 : F)] (a b c : ℕ) :
    (listedZ a b c : F) = 2 * KacJordanSuperalgebraK10.listed F a b c := by
  unfold listedZ KacJordanSuperalgebraK10.listed
  split <;> split <;> simp_all <;> (try split_ifs) <;> norm_num

theorem listed_cast (F : Type) [Field F] [Invertible (2 : F)] (a b : Fin 10) (c : ℕ) :
    (listedZ a b c : F) = 2 * KacJordanSuperalgebraK10.listed F a b c :=
  listed_cast_nat F a b c

theorem two_mul_tensor (F : Type) [Field F] [Invertible (2 : F)] (a b c : Fin 10) :
    2 * KacJordanSuperalgebraK10.tensor F a b c = (T2 a b c : F) := by
  simp only [KacJordanSuperalgebraK10.tensor, T2]
  push_cast
  rw [listed_cast, listed_cast]
  split_ifs <;> ring

def termsPart0 : List (Term 10 10 10 ℤ) := [
  ⟨[(0, 1)], [(0, 1)], [(0, 2)]⟩,
  ⟨[(0, 1)], [(1, 1)], [(1, 2)]⟩,
  ⟨[(0, 1)], [(2, 1)], [(2, 2)]⟩,
  ⟨[(0, 1)], [(3, 1)], [(3, 2)]⟩,
  ⟨[(0, 1)], [(4, 1)], [(4, 2)]⟩,
  ⟨[(0, 1)], [(6, 1)], [(6, 1)]⟩,
  ⟨[(0, 1)], [(7, 1)], [(7, 1)]⟩,
  ⟨[(0, 1)], [(8, 1)], [(8, 1)]⟩,
  ⟨[(0, 1)], [(9, 1)], [(9, 1)]⟩,
  ⟨[(1, 1)], [(0, 1)], [(1, 2)]⟩,
  ⟨[(1, 1)], [(4, 1)], [(0, 4)]⟩,
  ⟨[(1, 1)], [(7, 1)], [(8, -2)]⟩,
  ⟨[(1, 1)], [(9, 1)], [(6, 2)]⟩,
  ⟨[(2, 1)], [(0, 1)], [(2, 2)]⟩,
  ⟨[(2, 1)], [(3, 1)], [(0, -4)]⟩,
  ⟨[(2, 1)], [(6, 1)], [(8, 2)]⟩,
  ⟨[(2, 1)], [(9, 1)], [(7, 2)]⟩,
  ⟨[(3, 1)], [(0, 1)], [(3, 2)]⟩,
  ⟨[(3, 1)], [(2, 1)], [(0, -4)]⟩,
  ⟨[(3, 1)], [(7, 1)], [(9, -2)]⟩,
  ⟨[(3, 1)], [(8, 1)], [(6, -2)]⟩,
  ⟨[(4, 1)], [(0, 1)], [(4, 2)]⟩,
  ⟨[(4, 1)], [(1, 1)], [(0, 4)]⟩,
  ⟨[(4, 1)], [(6, 1)], [(9, 2)]⟩,
  ⟨[(4, 1)], [(8, 1)], [(7, -2)]⟩,
  ⟨[(5, 1)], [(5, 1)], [(5, 2)]⟩,
  ⟨[(5, 1)], [(6, 1)], [(6, 1)]⟩,
  ⟨[(5, 1)], [(7, 1)], [(7, 1)]⟩,
  ⟨[(5, 1)], [(8, 1)], [(8, 1)]⟩,
  ⟨[(5, 1)], [(9, 1)], [(9, 1)]⟩,
  ⟨[(6, 1)], [(0, 1)], [(6, 1)]⟩,
  ⟨[(6, 1)], [(2, 1)], [(8, 2)]⟩,
  ⟨[(6, 1)], [(4, 1)], [(9, 2)]⟩,
  ⟨[(6, 1)], [(5, 1)], [(6, 1)]⟩,
  ⟨[(6, 1)], [(7, 1)], [(0, 2), (5, -6)]⟩,
  ⟨[(6, 1)], [(8, 1)], [(1, -2)]⟩,
  ⟨[(6, 1)], [(9, 1)], [(3, -2)]⟩,
  ⟨[(7, 1)], [(0, 1)], [(7, 1)]⟩,
  ⟨[(7, 1)], [(1, 1)], [(8, -2)]⟩,
  ⟨[(7, 1)], [(3, 1)], [(9, -2)]⟩
]

def termsPart1 : List (Term 10 10 10 ℤ) := [
  ⟨[(7, 1)], [(5, 1)], [(7, 1)]⟩,
  ⟨[(7, 1)], [(6, 1)], [(0, -2), (5, 6)]⟩,
  ⟨[(7, 1)], [(8, 1)], [(2, -2)]⟩,
  ⟨[(7, 1)], [(9, 1)], [(4, -2)]⟩,
  ⟨[(8, 1)], [(0, 1)], [(8, 1)]⟩,
  ⟨[(8, 1)], [(3, 1)], [(6, -2)]⟩,
  ⟨[(8, 1)], [(4, 1)], [(7, -2)]⟩,
  ⟨[(8, 1)], [(5, 1)], [(8, 1)]⟩,
  ⟨[(8, 1)], [(6, 1)], [(1, 2)]⟩,
  ⟨[(8, 1)], [(7, 1)], [(2, 2)]⟩,
  ⟨[(8, 1)], [(9, 1)], [(0, 2), (5, -6)]⟩,
  ⟨[(9, 1)], [(0, 1)], [(9, 1)]⟩,
  ⟨[(9, 1)], [(1, 1)], [(6, 2)]⟩,
  ⟨[(9, 1)], [(2, 1)], [(7, 2)]⟩,
  ⟨[(9, 1)], [(5, 1)], [(9, 1)]⟩,
  ⟨[(9, 1)], [(6, 1)], [(3, 2)]⟩,
  ⟨[(9, 1)], [(7, 1)], [(4, 2)]⟩,
  ⟨[(9, 1)], [(8, 1)], [(0, -2), (5, 6)]⟩
]

def terms : List (Term 10 10 10 ℤ) :=
  termsPart0 ++ termsPart1

/-- `1` times the integer structure tensor, listed slice by slice. -/
def target : Fin 10 → Slice 10 10 ℤ :=
  StructuredMatMul.denseSlices fun i j o => 1 * T2 i j o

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

theorem slice8 : checkSlice terms 8 (target 8) = true := by
  decide +kernel

theorem slice9 : checkSlice terms 9 (target 9) = true := by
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
  · exact slice8
  · exact slice9

theorem length_terms : terms.length = 58 := by
  decide +kernel

theorem main [Invertible (2 : ℂ)] :
    OpenTanuki.bilinearRank (Catalogue.kacSuperalgebraMultiplication ℂ) ≤ 61 := by
  have d := ((ofCheck terms (StructuredMatMul.denseSlices fun i j o => 1 * T2 i j o) checked).map (Int.castRingHom ℂ)).smul (⅟2 : ℂ)
  rw [StructuredMatMul.toTensor_denseSlices] at d
  have e : ((⅟2 : ℂ) • fun i j o => Int.castRingHom ℂ (1 * T2 i j o)) =
      KacJordanSuperalgebraK10.tensor ℂ := by
    funext a b c
    simp only [Pi.smul_apply, smul_eq_mul, one_mul, eq_intCast, ← two_mul_tensor, ← mul_assoc,
      invOf_mul_self, one_mul]
  have hr := tensorRank_le (e ▸ d)
  rw [length_terms] at hr
  exact (Phase1.algebraRank_structAlg _).trans_le (hr.trans (by norm_num))

end KacJordanSuperalgebraK10.R004265