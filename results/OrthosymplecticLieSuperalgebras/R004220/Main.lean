import Catalogue.OrthosymplecticLieSuperalgebras
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Border.Degeneration
import OpenTanuki.Bilinear.Quantities
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.Basic

namespace OrthosymplecticLieSuperalgebras.R004220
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

/-- The structure constants of `𝔬𝔰𝔭(1|2)` in the basis `h, e, f, x, y`. -/
def Ttab : List (List (List ℤ)) := [[[0, 0, 0, 0, 0], [0, 2, 0, 0, 0], [0, 0, -2, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, -1]], [[0, -2, 0, 0, 0], [0, 0, 0, 0, 0], [4, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 2, 0]], [[0, 0, 2, 0, 0], [-4, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 2], [0, 0, 0, 0, 0]], [[0, 0, 0, -1, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, -2], [0, -1, 0, 0, 0], [1, 0, 0, 0, 0]], [[0, 0, 0, 0, 1], [0, 0, 0, -2, 0], [0, 0, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 1, 0, 0]]]

/-- The structure constants as a tensor. -/
def Tz : Tensor 5 5 5 ℤ := fun a b c => ((Ttab.getD a []).getD b []).getD c 0

/-- Six times the structure constants. -/
def T6 : Tensor 5 5 5 ℤ := fun a b c => 6 * Tz a b c

set_option maxHeartbeats 4000000 in
theorem tensor_eq [Invertible (2 : ℂ)] :
    OrthosymplecticLieSuperalgebras.tensor 1 ℂ = fun a b c => ((Tz a b c : ℤ) : ℂ) := by
  funext a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [OrthosymplecticLieSuperalgebras.tensor, OrthosymplecticLieSuperalgebras.basisMat,
      OrthosymplecticLieSuperalgebras.coord, OrthosymplecticLieSuperalgebras.entry,
      OrthosymplecticLieSuperalgebras.unitMat, OrthosymplecticLieSuperalgebras.parity,
      OrthosymplecticLieSuperalgebras.tri, OrthosymplecticLieSuperalgebras.upperPairs,
      Matrix.mul_apply, Fin.sum_univ_succ, Tz, Ttab, invOf_eq_inv] <;> norm_num

theorem tensor_cast [Invertible (2 : ℂ)] :
    OrthosymplecticLieSuperalgebras.tensor 1 ℂ = fun a b c => ((T6 a b c : ℤ) : ℂ) / ((6 : ℤ) : ℂ) := by
  rw [tensor_eq]
  funext a b c
  simp only [T6]
  push_cast
  ring

/-! Ten terms. The bracket of `𝔰𝔩_2` takes the pivot terms `(h + ε v)(h - ε v) v / ε` for
`v = e, f` with one correction and two products for `[e, f] = 4h`. The products with an odd
argument take five terms `(ℓ + ε g)(ℓ - ε g)(C / ε + C')` with odd linear forms
`ℓ = x, y, x + y, x - y, x + 2y`: the squares `ℓ²` satisfy two linear relations, which give the
leading coefficients `C` in the odd part, and the forms `g` express `h, e, f` through the five
rank-one maps `C ℓ`. -/

def A0L : List (List ℤ) := [[1, 0, 0, 0, 0], [1, 0, 0, 0, 0], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [0, 0, 0, 1, 1], [0, 0, 0, 1, -1], [0, 0, 0, 1, 2]]
def A1L : List (List ℤ) := [[0, 6, 0, 0, 0], [0, 0, 6, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [2, 0, 4, 0, 0], [-1, 2, 0, 0, 0], [2, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]
def B0L : List (List ℤ) := [[1, 0, 0, 0, 0], [1, 0, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 1, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [0, 0, 0, 1, 1], [0, 0, 0, 1, -1], [0, 0, 0, 1, 2]]
def B1L : List (List ℤ) := [[0, -6, 0, 0, 0], [0, 0, -6, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [-2, 0, -4, 0, 0], [1, -2, 0, 0, 0], [-2, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]
def C0L : List (List ℤ) := [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [24, 0, 0, 0, 0], [-24, 0, 0, 0, 0], [-6, -6, 0, 0, 0], [-6, 0, 6, 0, 0], [6, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]
def CmL : List (List ℤ) := [[0, -2, 0, 0, 0], [0, 0, 2, 0, 0], [0, 2, -2, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 3], [0, 0, 0, 6, 0], [0, 0, 0, 3, -3], [0, 0, 0, -1, -1], [0, 0, 0, -2, 1]]

/-- The entry `(t, i)` of a table given as a list of rows. -/
def tab {N : ℕ} (L : List (List ℤ)) (t : Fin 10) (i : Fin N) : ℤ := (L.getD t.val []).getD i.val 0

theorem main [Invertible (2 : ℂ)] :
    OpenTanuki.bilinearBorderRank (Catalogue.orthosymplecticLieSuperbracket 1 ℂ) ≤ 10 := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).le.trans ?_
  rw [tensor_cast]
  exact borderRank_le_of_int_degen ℂ T6 6 (by norm_num) (tab A0L) (tab A1L) (tab B0L) (tab B1L)
    (tab C0L) (tab CmL) (by decide +kernel) (by decide +kernel)

end OrthosymplecticLieSuperalgebras.R004220