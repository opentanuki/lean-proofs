import Catalogue.MotzkinAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Border.Degeneration
import OpenTanuki.Bilinear.Quantities
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.Basic

namespace MotzkinAlgebras.R004261
open OpenTanuki Catalogue Polynomial

/-- The variable `t` in the field of rational functions over `F`. -/
noncomputable def tF (F : Type*) [Field F] : FractionRing F[X] := algebraMap F[X] _ X

theorem tF_ne_zero (F : Type*) [Field F] : tF F ≠ 0 := by
  intro h
  exact X_ne_zero (IsFractionRing.injective F[X] (FractionRing F[X]) (h.trans (map_zero _).symm))

theorem algebraMap_C_eq (F : Type*) [Field F] (c : F) :
    algebraMap F[X] (FractionRing F[X]) (Polynomial.C c) = algebraMap F (FractionRing F[X]) c := by
  rw [IsScalarTower.algebraMap_apply F F[X] (FractionRing F[X]), Polynomial.algebraMap_eq]

/-- A degeneration of order one with integer data. Let `a_t := A0_t + ε A1_t`,
`b_t := B0_t + ε B1_t` and `c_t := Cm_t / ε + C0_t`. If `∑ A0 B0 Cm = 0` and the constant term
`∑ (A0 B0 C0 + A1 B0 Cm + A0 B1 Cm)` is `T`, then `T` has border rank at most `r`. -/
theorem borderRank_le_of_int_degen {m n k r : ℕ} (F : Type*) [Field F] (T : Tensor m n k ℤ)
    (A0 A1 : Fin r → Fin m → ℤ) (B0 B1 : Fin r → Fin n → ℤ) (C0 Cm : Fin r → Fin k → ℤ)
    (hm : ∀ i j o, ∑ t, A0 t i * B0 t j * Cm t o = 0)
    (h0 : ∀ i j o, ∑ t, (A0 t i * B0 t j * C0 t o + A1 t i * B0 t j * Cm t o +
      A0 t i * B1 t j * Cm t o) = T i j o) :
    borderRank (fun i j o => (T i j o : F)) ≤ r := by
  have hτ := tF_ne_zero F
  let S1 : Tensor m n k ℤ := fun i j o => ∑ t, (A1 t i * B0 t j * C0 t o +
    A0 t i * B1 t j * C0 t o + A1 t i * B1 t j * Cm t o)
  let S2 : Tensor m n k ℤ := fun i j o => ∑ t, A1 t i * B1 t j * C0 t o
  let Q : Tensor m n k F[X] := fun i j o => Polynomial.C (T i j o : F) +
    X * Polynomial.C (S1 i j o : F) + X ^ 2 * Polynomial.C (S2 i j o : F)
  refine HasPolynomialDegeneration.borderRank_le ⟨Q, fun i j o => by simp [Q], ⟨?_⟩⟩
  exact
    { a := fun t i => (A0 t i : FractionRing F[X]) + tF F * A1 t i
      b := fun t j => (B0 t j : FractionRing F[X]) + tF F * B1 t j
      c := fun t o => (Cm t o : FractionRing F[X]) / tF F + C0 t o
      coefficients := fun i j o => by
        have key : ∀ t, ((A0 t i : FractionRing F[X]) + tF F * A1 t i) *
            ((B0 t j : FractionRing F[X]) + tF F * B1 t j) *
            ((Cm t o : FractionRing F[X]) / tF F + C0 t o) =
            ((A0 t i * B0 t j * Cm t o : ℤ) : FractionRing F[X]) / tF F +
            ((A0 t i * B0 t j * C0 t o + A1 t i * B0 t j * Cm t o + A0 t i * B1 t j * Cm t o : ℤ) :
              FractionRing F[X]) +
            tF F * ((A1 t i * B0 t j * C0 t o + A0 t i * B1 t j * C0 t o +
              A1 t i * B1 t j * Cm t o : ℤ) : FractionRing F[X]) +
            tF F ^ 2 * ((A1 t i * B1 t j * C0 t o : ℤ) : FractionRing F[X]) := by
          intro t
          push_cast
          field_simp
          ring
        rw [Finset.sum_congr rfl fun t _ => key t]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum, ← Int.cast_sum, ← Int.cast_sum,
          ← Int.cast_sum, ← Int.cast_sum, hm, h0]
        simp only [Q, S1, S2, map_add, map_mul, map_pow, map_intCast]
        simp [tF] }

/-- The integer structure constants of `M_2(1)`. -/
def Tz : Tensor (motzkinNumber (2 * 2)) (motzkinNumber (2 * 2)) (motzkinNumber (2 * 2)) ℤ :=
  fun a b c => if MotzkinAlgebras.stack 2 (MotzkinAlgebras.diagram 2 a) (MotzkinAlgebras.diagram 2 b) =
    MotzkinAlgebras.diagram 2 c then 1 else 0

theorem tensor_cast : MotzkinAlgebras.tensor 2 ℂ (1 : ℂ) = fun a b c => ((Tz a b c : ℤ) : ℂ) := by
  funext a b c
  simp only [MotzkinAlgebras.tensor, Tz, one_pow]
  split_ifs <;> simp

/-! In the basis `E_11 := d_1 - d_8`, `E_12 := d_2 - d_8`, `E_21 := d_5 - d_8`, `E_22 := d_6 - d_8`
and `e := d_8`, `g := d_0 - d_1 - d_6 + d_8`, `p := d_7 - d_8`, `q := d_4 - d_8`,
`w := d_3 - d_4 - d_7 + d_8`, the algebra `M_2(1)` is the product of `M_2` and the algebra with
idempotents `e`, `g`, arrows `p = e p g`, `q = g q e` and `q p = w`, `p q = 0`. Strassen's seven
products and an eight-term degeneration of the second factor give fifteen terms. -/

def A0L : List (List ℤ) := [[2, 1, 0, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 1, 1, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 1, 0, 0, 0, 0, 0, 0], [-1, -1, 0, 0, 0, 1, 0, 0, 0], [-1, 0, 1, 0, 0, 0, -1, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0, 0]]
def A1L : List (List ℤ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]]
def B0L : List (List ℤ) := [[2, 1, 0, 0, 0, 0, 1, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0, -1, 0, 0], [-1, -1, 0, 0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 1, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0]]
def B1L : List (List ℤ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]]
def C0L : List (List ℤ) := [[0, 1, 0, 0, 0, 0, 1, 0, -2], [0, 0, 0, 0, 0, 1, -1, 0, 0], [0, 0, 1, 0, 0, 0, 1, 0, -2], [0, 1, 0, 0, 0, 1, 0, 0, -2], [0, -1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, -1], [0, 1, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0, -1, 0, 1], [0, 0, 0, 1, -1, 0, 0, -1, 1]]
def CmL : List (List ℤ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, -1], [0, 0, 0, 0, 0, 0, 0, -1, 1], [0, 0, 0, 0, 1, 0, 0, 0, -1], [0, 0, 0, 0, -1, 0, 0, 0, 1], [0, 0, 0, 1, -1, 0, 0, -1, 1], [0, 0, 0, -1, 1, 0, 0, 1, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- The entry `(t, i)` of a table given as a list of rows. -/
def tab {N : ℕ} (L : List (List ℤ)) (t : Fin 15) (i : Fin N) : ℤ := (L.getD t.val []).getD i.val 0

theorem main  :
    OpenTanuki.bilinearBorderRank (Catalogue.motzkinMultiplication 2 ℂ (1 : ℂ)) ≤ 15 := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).le.trans ?_
  rw [tensor_cast]
  exact borderRank_le_of_int_degen ℂ Tz (tab A0L) (tab A1L) (tab B0L) (tab B1L) (tab C0L) (tab CmL)
    (by decide +kernel) (by decide +kernel)

end MotzkinAlgebras.R004261