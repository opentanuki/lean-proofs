import Catalogue.KacJordanSuperalgebraK10
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Border.Degeneration
import OpenTanuki.Bilinear.Quantities
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.Basic

namespace KacJordanSuperalgebraK10.R004267
open OpenTanuki Catalogue Polynomial

/-- The variable `t` in the field of rational functions over `F`. -/
noncomputable def tF (F : Type*) [Field F] : FractionRing F[X] := algebraMap F[X] _ X

theorem tF_ne_zero (F : Type*) [Field F] : tF F ≠ 0 := by
  intro h
  exact X_ne_zero (IsFractionRing.injective F[X] (FractionRing F[X]) (h.trans (map_zero _).symm))

theorem algebraMap_C_eq (F : Type*) [Field F] (c : F) :
    algebraMap F[X] (FractionRing F[X]) (Polynomial.C c) = algebraMap F (FractionRing F[X]) c := by
  rw [IsScalarTower.algebraMap_apply F F[X] (FractionRing F[X]), Polynomial.algebraMap_eq]

/-- A degeneration of order one with integer data and a common denominator `D`. Let
`a_t := A0_t + ε A1_t`, `b_t := B0_t + ε B1_t` and `c_t := (Cm_t / ε + C0_t) / D`. If
`∑ A0 B0 Cm = 0` and the constant term `∑ (A0 B0 C0 + A1 B0 Cm + A0 B1 Cm)` is `T`, then `T / D`
has border rank at most `r`. -/
theorem borderRank_le_of_int_degen {m n k r : ℕ} (F : Type*) [Field F] (T : Tensor m n k ℤ)
    (D : ℤ) (hD : (D : F) ≠ 0)
    (A0 A1 : Fin r → Fin m → ℤ) (B0 B1 : Fin r → Fin n → ℤ) (C0 Cm : Fin r → Fin k → ℤ)
    (hm : ∀ i j o, ∑ t, A0 t i * B0 t j * Cm t o = 0)
    (h0 : ∀ i j o, ∑ t, (A0 t i * B0 t j * C0 t o + A1 t i * B0 t j * Cm t o +
      A0 t i * B1 t j * Cm t o) = T i j o) :
    borderRank (fun i j o => (T i j o : F) / D) ≤ r := by
  have hτ := tF_ne_zero F
  have hDL : (D : FractionRing F[X]) ≠ 0 := by
    intro h
    apply hD
    have hinj := IsFractionRing.injective F[X] (FractionRing F[X])
    have h1 : algebraMap F[X] (FractionRing F[X]) (Polynomial.C (D : F)) = 0 := by
      rw [map_intCast, map_intCast]; exact h
    have h2 := hinj (h1.trans (map_zero _).symm)
    exact Polynomial.C_eq_zero.mp h2
  let S1 : Tensor m n k ℤ := fun i j o => ∑ t, (A1 t i * B0 t j * C0 t o +
    A0 t i * B1 t j * C0 t o + A1 t i * B1 t j * Cm t o)
  let S2 : Tensor m n k ℤ := fun i j o => ∑ t, A1 t i * B1 t j * C0 t o
  let Q : Tensor m n k F[X] := fun i j o => Polynomial.C ((T i j o : F) / D) +
    X * Polynomial.C ((S1 i j o : F) / D) + X ^ 2 * Polynomial.C ((S2 i j o : F) / D)
  refine HasPolynomialDegeneration.borderRank_le ⟨Q, fun i j o => by simp [Q], ⟨?_⟩⟩
  exact
    { a := fun t i => (A0 t i : FractionRing F[X]) + tF F * A1 t i
      b := fun t j => (B0 t j : FractionRing F[X]) + tF F * B1 t j
      c := fun t o => ((Cm t o : FractionRing F[X]) / tF F + C0 t o) / D
      coefficients := fun i j o => by
        have key : ∀ t, ((A0 t i : FractionRing F[X]) + tF F * A1 t i) *
            ((B0 t j : FractionRing F[X]) + tF F * B1 t j) *
            (((Cm t o : FractionRing F[X]) / tF F + C0 t o) / D) =
            (((A0 t i * B0 t j * Cm t o : ℤ) : FractionRing F[X]) / tF F +
            ((A0 t i * B0 t j * C0 t o + A1 t i * B0 t j * Cm t o + A0 t i * B1 t j * Cm t o : ℤ) :
              FractionRing F[X]) +
            tF F * ((A1 t i * B0 t j * C0 t o + A0 t i * B1 t j * C0 t o +
              A1 t i * B1 t j * Cm t o : ℤ) : FractionRing F[X]) +
            tF F ^ 2 * ((A1 t i * B1 t j * C0 t o : ℤ) : FractionRing F[X])) / D := by
          intro t
          push_cast
          field_simp
          ring
        rw [Finset.sum_congr rfl fun t _ => key t, ← Finset.sum_div]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum, ← Int.cast_sum, ← Int.cast_sum,
          ← Int.cast_sum, ← Int.cast_sum, hm, h0]
        simp only [Q, S1, S2, map_add, map_mul, map_pow, algebraMap_C_eq, map_div₀, map_intCast,
          tF, Int.cast_zero, zero_div, zero_add]
        field_simp }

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

set_option maxHeartbeats 1000000 in
theorem listed_eq [Invertible (2 : ℂ)] (a b : Fin 10) (c : ℕ) :
    KacJordanSuperalgebraK10.listed ℂ a b c = (listedZ a b c : ℂ) / 2 := by
  fin_cases a <;> fin_cases b <;> simp only [KacJordanSuperalgebraK10.listed, listedZ] <;>
    first | (split_ifs <;> norm_num [invOf_eq_inv]) | norm_num

/-- Twice the structure constants of `K_10`. -/
def T2 : Tensor 10 10 10 ℤ := fun a b c =>
  listedZ a b c + if a ≠ b then (if 6 ≤ (a : ℕ) ∧ 6 ≤ (b : ℕ) then -1 else 1) * listedZ b a c
    else 0

theorem tensor_cast [Invertible (2 : ℂ)] :
    KacJordanSuperalgebraK10.tensor ℂ = fun a b c => ((T2 a b c : ℤ) : ℂ) / ((2 : ℤ) : ℂ) := by
  funext a b c
  simp only [KacJordanSuperalgebraK10.tensor, T2, listed_eq]
  split_ifs <;> push_cast <;> ring

/-! Thirty-four terms of an order-one degeneration. With `α := x_(e_1) + x_(e_2)`, the unit
actions come from the terms `(e_1 + ε X)(e_1 + ε X) X / ε` and `(α + ε m)(α + ε m) m / (2ε)` with
one correction each. The form `uz · vw = 2 e_1`, `uw · vz = -2 e_1` takes two squares, whose
diagonal parts join the corrections of the terms `(X + ε m)(X + ε m) (X m) / ε` for the action of
`uz, uw, vz, vw` on the odd part. The odd products take the terms `(u + ε m)(u - ε m)`,
`(v + ε m)(v - ε m)` and three more. -/

def A0L : List (List ℤ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0]]
def A1L : List (List ℤ) := [[0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def B0L : List (List ℤ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1, 1], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0]]
def B1L : List (List ℤ) := [[0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def C0L : List (List ℤ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-4, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-4, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-4, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, -6, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-2, 0, 0, 0, 0, 6, 0, 0, 0, 0], [2, 0, 0, 0, 0, -6, 0, 0, 0, 0], [2, 0, 0, 0, 0, -6, 0, 0, 0, 0], [-2, 0, 0, 0, 0, 6, 0, 0, 0, 0]]
def CmL : List (List ℤ) := [[0, 2, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0], [0, -2, -2, -2, -2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, -2, 0], [0, 0, 0, 0, 0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0, -2, 0, 2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 2, 0], [0, 0, 0, 0, 0, 0, 0, 2, 0, 0], [0, 0, 0, 0, 0, 0, 0, -2, -2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, -2], [0, 0, 0, 0, 0, 0, -2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 2, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, -2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 2, 0, -2], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, -1, -1, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -2, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, -2, 0, 0, 0, 0, 0, 0, 0], [0, 2, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, -2, 0, 0, 0, 0, 0], [0, 0, 0, 2, 2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- The entry `(t, i)` of a table given as a list of rows. -/
def tab {N : ℕ} (L : List (List ℤ)) (t : Fin 34) (i : Fin N) : ℤ := (L.getD t.val []).getD i.val 0

theorem main [Invertible (2 : ℂ)] :
    OpenTanuki.bilinearBorderRank (Catalogue.kacSuperalgebraMultiplication ℂ) ≤ 36 := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).le.trans ?_
  rw [tensor_cast]
  refine (borderRank_le_of_int_degen ℂ T2 2 (by norm_num) (tab A0L) (tab A1L) (tab B0L) (tab B1L)
    (tab C0L) (tab CmL) (by decide +kernel) (by decide +kernel)).trans ?_
  norm_num

end KacJordanSuperalgebraK10.R004267