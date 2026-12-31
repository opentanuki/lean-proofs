import Catalogue.GroupAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Catalogue.SymmetricGroups
import OpenTanuki.Structures.MagmaAlgebra
import OpenTanuki.Catalogue.StructureConstants
import OpenTanuki.Algebra.Structure
import OpenTanuki.Border.Degeneration
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.CharP.CharAndCard

namespace GroupAlgebras.R004187
open OpenTanuki Catalogue Polynomial

/-- The elements of `S_3` in a fixed order. -/
def ofIdx : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 1 2 * Equiv.swap 0 1]

/-- The position of an element of `S_3` in that order. -/
def toIdx (g : Equiv.Perm (Fin 3)) : Fin 6 :=
  if g = ofIdx 0 then 0 else if g = ofIdx 1 then 1 else if g = ofIdx 2 then 2 else
    if g = ofIdx 3 then 3 else if g = ofIdx 4 then 4 else 5

/-- A numbering of `S_3`. -/
def eS3 : Equiv.Perm (Fin 3) ≃ Fin 6 where
  toFun := toIdx
  invFun := ofIdx
  left_inv := by
    show ∀ g, ofIdx (toIdx g) = g
    decide
  right_inv := by
    show ∀ i, toIdx (ofIdx i) = i
    decide

/-- The integer multiplication table of `S_3`. -/
abbrev cT : Fin 6 → Fin 6 → Fin 6 → ℤ := Structures.tableTensor ℤ eS3

theorem hcast (F : Type*) [CommRing F] (i j k : Fin 6) :
    structureTensor (Structures.MagmaAlgebra.basis F (Equiv.Perm (Fin 3)) eS3) i j k = (cT i j k : F) := by
  rw [Structures.structureTensor_magmaAlgebra_basis]
  simp only [Structures.tableTensor, cT]
  split_ifs <;> simp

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

theorem border_bridge_basis {F : Type*} [Field F] {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] [Module.Finite F A] {d : ℕ}
    (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    bilinearBorderRank (LinearMap.mul F A) = borderRank (Tensor.structureConstants (R := F) c) := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact bilinearBorderRank_mul_eq b

def A0L : List (List ℤ) := [[1, 1, 1, 1, 1, 1], [1, -1, -1, -1, 1, 1], [2, 0, 0, 0, 2, 2], [1, -1, 0, -2, 2, 0], [1, 1, 1, 1, 1, 1], [1, -1, -1, -1, 1, 1], [1, 1, 1, 1, 1, 1], [-1, -1, 0, -2, 0, -2], [-1, 1, 1, 1, -1, -1]]
def A1L : List (List ℤ) := [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, -2, -2], [0, 0, 1, 1, -1, -1], [0, 0, -1, -1, -1, -1], [0, 0, 1, 1, -1, -1], [0, 0, -2, 0, 0, -2], [0, 0, 1, 1, 1, 1], [0, 0, -2, 0, 2, 0]]
def B0L : List (List ℤ) := [[1, 1, 1, 1, 1, 1], [1, -1, -1, -1, 1, 1], [2, 0, 0, 0, 2, 2], [1, 1, 1, 1, 1, 1], [-1, 1, 1, 1, -1, -1], [-1, -1, 0, -2, 0, -2], [1, -1, -1, -1, 1, 1], [1, 1, 1, 1, 1, 1], [1, -1, 0, -2, 2, 0]]
def B1L : List (List ℤ) := [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, -2, -2], [0, 0, -1, -1, -1, -1], [0, 0, -2, 0, 2, 0], [0, 0, 1, 1, 1, 1], [0, 0, 1, 1, -1, -1], [0, 0, -2, 0, 0, -2], [0, 0, 1, 1, -1, -1]]
def C0L : List (List ℤ) := [[-1, -1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 1, -1, 1, -1], [0, 0, 0, 0, 0, 0], [0, 0, 1, -1, 1, -1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]]
def CmL : List (List ℤ) := [[1, 1, 1, 1, 1, 1], [1, -1, -1, -1, 1, 1], [-2, 0, 0, 0, -2, -2], [1, -1, -1, -1, 1, 1], [-1, 1, 0, 2, 0, -2], [-1, -1, -1, -1, -1, -1], [1, 1, 0, 2, 2, 0], [-1, 1, 1, 1, -1, -1], [-1, -1, -1, -1, -1, -1]]

/-- The entry `(t, i)` of a table given as a list of rows. -/
def tab {N : ℕ} (L : List (List ℤ)) (t : Fin 9) (i : Fin N) : ℤ := (L.getD t.val []).getD i.val 0

def TpL : List (List (List ℤ)) := [[[-2, 0, 0, 0, 0, 0], [0, -2, 0, 0, 0, 0], [0, 0, 4, 0, 0, 0], [0, 0, 0, 4, 0, 0], [0, 0, 0, 0, 4, 0], [0, 0, 0, 0, 0, 4]], [[0, -2, 0, 0, 0, 0], [-2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 4], [0, 0, 0, 0, 4, 0], [0, 0, 0, 4, 0, 0], [0, 0, 4, 0, 0, 0]], [[0, 0, 4, 0, 0, 0], [0, 0, 0, 0, 4, 0], [4, 0, 0, 0, 6, 6], [0, 0, 0, 0, 6, -2], [0, 4, 6, 6, 0, 0], [0, 0, 6, -2, 0, 0]], [[0, 0, 0, 4, 0, 0], [0, 0, 0, 0, 0, 4], [0, 0, 0, 0, -2, 6], [4, 0, 0, 0, 6, 6], [0, 0, -2, 6, 0, 0], [0, 4, 6, 6, 0, 0]], [[0, 0, 0, 0, 4, 0], [0, 0, 4, 0, 0, 0], [0, 0, 6, -2, 0, 0], [0, 4, 6, 6, 0, 0], [0, 0, 0, 0, 6, -2], [4, 0, 0, 0, 6, 6]], [[0, 0, 0, 0, 0, 4], [0, 0, 0, 4, 0, 0], [0, 4, 6, 6, 0, 0], [0, 0, -2, 6, 0, 0], [4, 0, 0, 0, 6, 6], [0, 0, 0, 0, -2, 6]]]

/-- The constant term of the degeneration, an integer table congruent to the multiplication table
modulo `3`. -/
def Tp (i j o : Fin 6) : ℤ := ((TpL.getD i.val []).getD j.val []).getD o.val 0

/-- In characteristic `3`, `F[S_3]` is the path algebra of a two-cycle with paths of length three
set to zero. Writing it in `F × F × M_2(F)` with the arrows `ε E_12` and `E_21` and the loops
`ε E_11`, `ε E_22` makes it a limit of `F × F × M_2(F)`, whose multiplication takes `1 + 1 + 7`
products by Strassen's algorithm. -/
theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 3) :
    OpenTanuki.bilinearBorderRank (Catalogue.groupAlgebraMultiplication (Catalogue.SymmetricGroups 3) R) ≤ 9 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : CharP R 3 := charP_of_card_eq_prime hcard
  unfold Catalogue.groupAlgebraMultiplication
  rw [border_bridge_basis (Structures.MagmaAlgebra.basis R (Equiv.Perm (Fin 3)) eS3) cT (hcast R)]
  have hmod : ∀ i j o, Tp i j o % 3 = cT i j o % 3 := by decide +kernel
  have hT : Tensor.structureConstants (R := R) cT = fun i j o => ((Tp i j o : ℤ) : R) / ((1 : ℤ) : R) := by
    funext i j o
    rw [Int.cast_one, div_one]
    exact ((CharP.intCast_eq_intCast R 3).mpr (hmod i j o)).symm
  rw [hT]
  exact borderRank_le_of_int_degen R Tp 1 (by simp) (tab A0L) (tab A1L) (tab B0L) (tab B1L)
    (tab C0L) (tab CmL) (by decide +kernel) (by decide +kernel)

end GroupAlgebras.R004187