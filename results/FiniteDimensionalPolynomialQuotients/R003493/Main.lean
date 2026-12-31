import Catalogue.FiniteDimensionalPolynomialQuotients
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Data.Complex.Basic
import Catalogue.RankHelpers.LiteralInstances
import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Algebra.QuadraticAlderStrassen
import OpenTanuki.Catalogue.IntegerCertificate

/-! Multiplication in a finite-dimensional quotient of a polynomial ring, through a model algebra with integer structure constants. -/

namespace FiniteDimensionalPolynomialQuotients.R003493
set_option linter.unusedSimpArgs false

open OpenTanuki Catalogue MvPolynomial Module

/-- The ideal `I`. -/
noncomputable abbrev I : Ideal (MvPolynomial (Fin 4) ℂ) :=
  Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} ^ 2 + Ideal.span {MvPolynomial.X 2, MvPolynomial.X 3} ^ 2

/-- The quotient `ℂ[x]/I`. -/
abbrev Q : Type := FiniteDimensionalPolynomialQuotients 4 ℂ I

/-- The monomials that form a basis of `ℂ[x]/I`. -/
noncomputable def m : Fin 9 → MvPolynomial (Fin 4) ℂ :=
  ![1, X 3, X 2, X 1, X 0, X 1 * X 3, X 1 * X 2, X 0 * X 3, X 0 * X 2]

/-- The structure constants of `ℂ[x]/I` in the basis `m`. -/
def T0 : Fin 9 → Fin 9 → Fin 9 → ℤ :=
  ![![![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1]],
    ![![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]]]

/-- The structure tensor over `ℂ`. -/
abbrev cT : Tensor 9 9 9 ℂ := fun i j k => (T0 i j k : ℂ)

/-- The algebra with structure tensor `cT`. -/
abbrev B : Type := StructAlg ℂ cT

theorem T0_unit : ∀ j k : Fin 9, T0 0 j k = if j = k then 1 else 0 := by decide

theorem T0_unit' : ∀ i k : Fin 9, T0 i 0 k = if i = k then 1 else 0 := by decide

theorem T0_comm : ∀ i j k : Fin 9, T0 i j k = T0 j i k := by decide

theorem T0_assoc : ∀ i j k l : Fin 9, ∑ m, T0 i j m * T0 m k l = ∑ m, T0 j k m * T0 i m l := by
  decide +kernel

theorem cT_unit : ∀ j k : Fin 9, cT 0 j k = if j = k then 1 else 0 := fun j k => by
  simp only [cT, T0_unit j k]; split_ifs <;> simp

theorem cT_unit' : ∀ i k : Fin 9, cT i 0 k = if i = k then 1 else 0 := fun i k => by
  simp only [cT, T0_unit' i k]; split_ifs <;> simp

theorem cT_assoc : ∀ i j k l : Fin 9, ∑ m, cT i j m * cT m k l = ∑ m, cT j k m * cT i m l :=
  fun i j k l => by
    have h := congrArg (Int.cast : ℤ → ℂ) (T0_assoc i j k l)
    push_cast at h
    exact h

/-- `B` is a commutative ring with identity `e_0`. -/
noncomputable abbrev BRing : CommRing B :=
  { StructAlg.ring ((StructAlg.basis : Basis (Fin 9) ℂ B) 0) (StructAlg.basis_mul_of_tensor cT_unit)
      (StructAlg.mul_basis_of_tensor cT_unit') (StructAlg.mul_assoc_of_tensor cT_assoc) with
    mul_comm := fun x y => StructAlg.ext fun k => by
      show ∑ i, ∑ j, cT i j k * x i * y j = ∑ i, ∑ j, cT i j k * y i * x j
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [cT]
      rw [T0_comm]
      ring }

/-- An integer coordinate vector as an element of `B`. -/
def castV (v : Fin 9 → ℤ) : B := fun k => (v k : ℂ)

/-- The product of integer coordinate vectors. -/
def mulZ (v w : Fin 9 → ℤ) : Fin 9 → ℤ := fun k => ∑ i, ∑ j, T0 i j k * v i * w j

/-- The coordinate vector of `e_j`. -/
def unitZ (j : Fin 9) : Fin 9 → ℤ := fun k => if j = k then 1 else 0

/-- Powers of integer coordinate vectors. -/
def powZ (v : Fin 9 → ℤ) : ℕ → Fin 9 → ℤ
  | 0 => unitZ 0
  | n + 1 => mulZ (powZ v n) v

theorem castV_mul (v w : Fin 9 → ℤ) : castV v * castV w = castV (mulZ v w) :=
  StructAlg.ext fun k => by
    show ∑ i, ∑ j, cT i j k * castV v i * castV w j = castV (mulZ v w) k
    simp only [castV, mulZ, cT]
    push_cast
    rfl

theorem castV_add (v w : Fin 9 → ℤ) : castV v + castV w = castV (v + w) :=
  StructAlg.ext fun k => by simp [castV]

theorem castV_sub (v w : Fin 9 → ℤ) : castV v - castV w = castV (v - w) :=
  StructAlg.ext fun k => by simp [castV]

theorem castV_neg (v : Fin 9 → ℤ) : -castV v = castV (-v) :=
  StructAlg.ext fun k => by simp [castV]

theorem basis_eq (j : Fin 9) : (StructAlg.basis : Basis (Fin 9) ℂ B) j = castV (unitZ j) :=
  StructAlg.ext fun k => by
    rw [StructAlg.basis_apply]
    simp only [castV, unitZ]
    split_ifs <;> simp

theorem castV_eq_zero {v : Fin 9 → ℤ} (h : v = 0) : castV v = 0 :=
  StructAlg.ext fun k => by simp [castV, h]

theorem castV_congr {v w : Fin 9 → ℤ} (h : v = w) : castV v = castV w := h ▸ rfl

/-- The coordinates of the variables in the basis `m`. -/
def gen : Fin 4 → Fin 9 → ℤ := ![![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0]]

/-- The span of the classes of the basis monomials. -/
noncomputable abbrev S : Submodule ℂ Q := Submodule.span ℂ (Set.range fun j => Ideal.Quotient.mk I (m j))

/-- The generators of `I`. -/
noncomputable def gs : Fin 6 → MvPolynomial (Fin 4) ℂ := ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2, MvPolynomial.X 2 ^ 2, MvPolynomial.X 2 * MvPolynomial.X 3, MvPolynomial.X 3 ^ 2]

theorem gs_mem : ∀ l, gs l ∈ I := by
  have hI : I = Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} ^ 2 ⊔
      Ideal.span {MvPolynomial.X 2, MvPolynomial.X 3} ^ 2 := Submodule.add_eq_sup _ _
  intro l
  rw [hI]
  fin_cases l
  · exact Ideal.mem_sup_left (show MvPolynomial.X 0 ^ 2 ∈ _ from
      Ideal.pow_mem_pow (Ideal.subset_span (by simp)) 2)
  · exact Ideal.mem_sup_left (show MvPolynomial.X 0 * MvPolynomial.X 1 ∈ _ by
      rw [sq]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
  · exact Ideal.mem_sup_left (show MvPolynomial.X 1 ^ 2 ∈ _ from
      Ideal.pow_mem_pow (Ideal.subset_span (by simp)) 2)
  · exact Ideal.mem_sup_right (show MvPolynomial.X 2 ^ 2 ∈ _ from
      Ideal.pow_mem_pow (Ideal.subset_span (by simp)) 2)
  · exact Ideal.mem_sup_right (show MvPolynomial.X 2 * MvPolynomial.X 3 ∈ _ by
      rw [sq]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
  · exact Ideal.mem_sup_right (show MvPolynomial.X 3 ^ 2 ∈ _ from
      Ideal.pow_mem_pow (Ideal.subset_span (by simp)) 2)

theorem memComb {P : MvPolynomial (Fin 4) ℂ} (qs : Fin 6 → MvPolynomial (Fin 4) ℂ)
    (h : P = ∑ l, qs l * gs l) : P ∈ I :=
  h ▸ Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (gs_mem l)

/-- A combination of the basis monomials with integer coefficients. -/
noncomputable def lc (c : Fin 9 → ℤ) : MvPolynomial (Fin 4) ℂ := ∑ k, (c k : MvPolynomial (Fin 4) ℂ) * m k

theorem memLC {p : MvPolynomial (Fin 4) ℂ} (c : Fin 9 → ℤ) (h : p - lc c ∈ I) :
    Ideal.Quotient.mk I p ∈ S := by
  have e : Ideal.Quotient.mk I p = Ideal.Quotient.mk I (lc c) := Ideal.Quotient.eq.mpr h
  rw [e, lc, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [map_mul, map_intCast, ← zsmul_eq_mul]
  exact zsmul_mem (Submodule.subset_span (Set.mem_range_self k)) _

theorem span_0_0 : Ideal.Quotient.mk I (X 0 * m 0) ∈ S :=
  memLC ![0, 0, 0, 0, 1, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_0_1 : Ideal.Quotient.mk I (X 0 * m 1) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 1, 0] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_0_2 : Ideal.Quotient.mk I (X 0 * m 2) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 1] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_0_3 : Ideal.Quotient.mk I (X 0 * m 3) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 1, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_0_4 : Ideal.Quotient.mk I (X 0 * m 4) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![1, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_0_5 : Ideal.Quotient.mk I (X 0 * m 5) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, X 3, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_0_6 : Ideal.Quotient.mk I (X 0 * m 6) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, X 2, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_0_7 : Ideal.Quotient.mk I (X 0 * m 7) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![X 3, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_0_8 : Ideal.Quotient.mk I (X 0 * m 8) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![X 2, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_0 : Ideal.Quotient.mk I (X 1 * m 0) ∈ S :=
  memLC ![0, 0, 0, 1, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_1 : Ideal.Quotient.mk I (X 1 * m 1) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 1, 0, 0, 0] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_2 : Ideal.Quotient.mk I (X 1 * m 2) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 1, 0, 0] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_3 : Ideal.Quotient.mk I (X 1 * m 3) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 1, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_4 : Ideal.Quotient.mk I (X 1 * m 4) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 1, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_5 : Ideal.Quotient.mk I (X 1 * m 5) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, X 3, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_6 : Ideal.Quotient.mk I (X 1 * m 6) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, X 2, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_7 : Ideal.Quotient.mk I (X 1 * m 7) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, X 3, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_8 : Ideal.Quotient.mk I (X 1 * m 8) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, X 2, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_0 : Ideal.Quotient.mk I (X 2 * m 0) ∈ S :=
  memLC ![0, 0, 1, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_1 : Ideal.Quotient.mk I (X 2 * m 1) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, 1, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_2 : Ideal.Quotient.mk I (X 2 * m 2) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 1, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_3 : Ideal.Quotient.mk I (X 2 * m 3) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 1, 0, 0] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_4 : Ideal.Quotient.mk I (X 2 * m 4) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 1] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_5 : Ideal.Quotient.mk I (X 2 * m 5) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, X 1, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_6 : Ideal.Quotient.mk I (X 2 * m 6) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, X 1, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_7 : Ideal.Quotient.mk I (X 2 * m 7) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, X 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_8 : Ideal.Quotient.mk I (X 2 * m 8) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, X 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_3_0 : Ideal.Quotient.mk I (X 3 * m 0) ∈ S :=
  memLC ![0, 1, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_3_1 : Ideal.Quotient.mk I (X 3 * m 1) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, 0, 1] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_3_2 : Ideal.Quotient.mk I (X 3 * m 2) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, 1, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_3_3 : Ideal.Quotient.mk I (X 3 * m 3) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 1, 0, 0, 0] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_3_4 : Ideal.Quotient.mk I (X 3 * m 4) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 1, 0] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_3_5 : Ideal.Quotient.mk I (X 3 * m 5) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, 0, X 1] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_3_6 : Ideal.Quotient.mk I (X 3 * m 6) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, X 1, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_3_7 : Ideal.Quotient.mk I (X 3 * m 7) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, 0, X 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_3_8 : Ideal.Quotient.mk I (X 3 * m 8) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, X 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_X : ∀ (v : Fin 4) (j : Fin 9), Ideal.Quotient.mk I (X v * m j) ∈ S := by
  intro v j
  fin_cases v <;> fin_cases j
  exacts [span_0_0, span_0_1, span_0_2, span_0_3, span_0_4, span_0_5, span_0_6, span_0_7, span_0_8, span_1_0, span_1_1, span_1_2, span_1_3, span_1_4, span_1_5, span_1_6, span_1_7, span_1_8, span_2_0, span_2_1, span_2_2, span_2_3, span_2_4, span_2_5, span_2_6, span_2_7, span_2_8, span_3_0, span_3_1, span_3_2, span_3_3, span_3_4, span_3_5, span_3_6, span_3_7, span_3_8]

theorem span_all (p : MvPolynomial (Fin 4) ℂ) : Ideal.Quotient.mk I p ∈ S := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : (C a : MvPolynomial (Fin 4) ℂ) = a • m 0 := by
      rw [smul_eq_C_mul]; simp [m]
    rw [h1, show Ideal.Quotient.mk I (a • m 0) = a • Ideal.Quotient.mk I (m 0) from
      map_smul (Ideal.Quotient.mkₐ ℂ I) a (m 0)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0))
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul]
    refine Submodule.span_induction (p := fun s _ => s * Ideal.Quotient.mk I (X v) ∈ S) ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨j, rfl⟩
      rw [← map_mul, mul_comm]
      exact span_X v j
    · simp
    · intro x y _ _ hx hy
      rw [add_mul]
      exact add_mem hx hy
    · intro a x _ hx
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ _ hx

theorem span_top : S = ⊤ := eq_top_iff.mpr fun q _ => by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact span_all p

theorem nil_B : ∀ j : Fin 9, j ≠ 0 → powZ (unitZ j) 9 = 0 := by decide +kernel

/-- `ℂ[x]/I` is isomorphic to `B` through a multiplicative linear equivalence, and it is a local
ring. -/
theorem transfer : (∃ e : Q ≃ₗ[ℂ] B, ∀ x y, e (x * y) = e x * e y) ∧ IsLocalRing Q := by
  let _ : CommRing B := BRing
  let _ : Algebra ℂ B := Algebra.ofModule smul_mul_assoc mul_smul_comm
  have castV_one : (1 : B) = castV (unitZ 0) := basis_eq 0
  have cm : ∀ v w : Fin 9 → ℤ, castV v * castV w = castV (mulZ v w) := castV_mul
  have ca : ∀ v w : Fin 9 → ℤ, castV v + castV w = castV (v + w) := castV_add
  have cs : ∀ v w : Fin 9 → ℤ, castV v - castV w = castV (v - w) := castV_sub
  have cn : ∀ v : Fin 9 → ℤ, -castV v = castV (-v) := castV_neg
  have castV_pow : ∀ (v : Fin 9 → ℤ) (n : ℕ), castV v ^ n = castV (powZ v n) := by
    intro v n
    induction n with
    | zero => rw [pow_zero]; exact castV_one
    | succ n ih => rw [pow_succ, ih, cm]; rfl
  let φ : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] B := aeval fun i => castV (gen i)
  have hJ : ∀ S : Set (MvPolynomial (Fin 4) ℂ), (∀ p ∈ S, ∀ q ∈ S, φ (p * q) = 0) →
      Ideal.span S ^ 2 ≤ RingHom.ker φ := by
    intro S hS
    rw [sq, Ideal.span_mul_span]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨p, hp, q, hq, rfl⟩
    exact (RingHom.mem_ker).mpr (hS p hp q hq)
  have h1 := hJ {MvPolynomial.X 0, MvPolynomial.X 1} (by
    intro p hp q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    all_goals
      simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
      exact castV_eq_zero (by decide +kernel))
  have h2 := hJ {MvPolynomial.X 2, MvPolynomial.X 3} (by
    intro p hp q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    all_goals
      simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
      exact castV_eq_zero (by decide +kernel))
  have φ_I : ∀ a ∈ I, φ a = 0 := by
    intro a ha
    have hI : I = Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} ^ 2 ⊔
        Ideal.span {MvPolynomial.X 2, MvPolynomial.X 3} ^ 2 := Submodule.add_eq_sup _ _
    rw [hI] at ha
    exact (RingHom.mem_ker).mp ((sup_le h1 h2) ha)
  have φ_m_0 : φ (1) = castV (unitZ 0) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
  have φ_m_1 : φ (X 3) = castV (unitZ 1) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
    exact castV_congr (by decide +kernel)
  have φ_m_2 : φ (X 2) = castV (unitZ 2) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
    exact castV_congr (by decide +kernel)
  have φ_m_3 : φ (X 1) = castV (unitZ 3) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
    exact castV_congr (by decide +kernel)
  have φ_m_4 : φ (X 0) = castV (unitZ 4) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
    exact castV_congr (by decide +kernel)
  have φ_m_5 : φ (X 1 * X 3) = castV (unitZ 5) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
    exact castV_congr (by decide +kernel)
  have φ_m_6 : φ (X 1 * X 2) = castV (unitZ 6) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
    exact castV_congr (by decide +kernel)
  have φ_m_7 : φ (X 0 * X 3) = castV (unitZ 7) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
    exact castV_congr (by decide +kernel)
  have φ_m_8 : φ (X 0 * X 2) = castV (unitZ 8) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
    exact castV_congr (by decide +kernel)
  have φ_m : ∀ j, φ (m j) = (StructAlg.basis : Basis (Fin 9) ℂ B) j := by
    intro j
    rw [basis_eq]
    fin_cases j
    exacts [φ_m_0, φ_m_1, φ_m_2, φ_m_3, φ_m_4, φ_m_5, φ_m_6, φ_m_7, φ_m_8]
  let ψ : Q →ₐ[ℂ] B := Ideal.Quotient.liftₐ I φ φ_I
  have ψ_mk : ∀ p, ψ (Ideal.Quotient.mk I p) = φ p := fun p => rfl
  let σ : B →ₗ[ℂ] Q :=
    (StructAlg.basis : Basis (Fin 9) ℂ B).constr ℂ fun j => Ideal.Quotient.mk I (m j)
  have ψσ : ∀ b, ψ (σ b) = b := by
    have h : ψ.toLinearMap ∘ₗ σ = LinearMap.id := (StructAlg.basis : Basis (Fin 9) ℂ B).ext fun j => by
      simp only [LinearMap.comp_apply, σ, Basis.constr_basis, AlgHom.toLinearMap_apply,
        LinearMap.id_apply]
      rw [ψ_mk, φ_m]
    exact fun b => LinearMap.congr_fun h b
  have σψ : ∀ q, σ (ψ q) = q := by
    have h : σ ∘ₗ ψ.toLinearMap = LinearMap.id := LinearMap.ext_on_range span_top fun j => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply]
      rw [ψ_mk, φ_m, Basis.constr_basis]
    exact fun q => LinearMap.congr_fun h q
  let eQ : Q ≃ₐ[ℂ] B :=
    AlgEquiv.ofBijective ψ ⟨Function.LeftInverse.injective σψ, Function.RightInverse.surjective ψσ⟩
  refine ⟨⟨eQ.toLinearEquiv, fun x y => map_mul eQ x y⟩, ?_⟩
  have _ : Nontrivial B := ⟨⟨1, 0, fun h => by
    have h0 := congrArg (fun x : B => x 0) h
    simp [castV_one, castV, unitZ] at h0⟩⟩
  have hB : IsLocalRing B := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    let b := (StructAlg.basis : Basis (Fin 9) ℂ B)
    have hnil : ∀ i : Fin 8, IsNilpotent (b i.succ) := fun i =>
      ⟨9, by rw [basis_eq, castV_pow, nil_B _ (Fin.succ_ne_zero i)]; exact castV_eq_zero rfl⟩
    have ha : a = a 0 • (1 : B) + ∑ i : Fin 8, a i.succ • b i.succ := by
      conv_lhs => rw [← b.sum_repr a]
      rw [Fin.sum_univ_succ]
      rfl
    have hn : IsNilpotent (∑ i : Fin 8, a i.succ • b i.succ) :=
      isNilpotent_sum fun i _ => (hnil i).smul _
    by_cases h0 : a 0 = 0
    · right
      rw [ha, h0, zero_smul, zero_add]
      exact hn.isUnit_one_sub
    · left
      rw [ha]
      refine hn.isUnit_add_left_of_commute ?_ (Commute.all _ _)
      rw [Algebra.smul_def, mul_one]
      exact (isUnit_iff_ne_zero.mpr h0).map _
  have _ : Nontrivial Q := eQ.symm.injective.nontrivial
  exact IsLocalRing.of_surjective' (eQ.symm : B →+* Q) eQ.symm.surjective

theorem finrank_Q : finrank ℂ Q = 9 := by
  obtain ⟨⟨e, _⟩, _⟩ := transfer
  rw [e.finrank_eq, Module.finrank_eq_card_basis (StructAlg.basis : Basis (Fin 9) ℂ B),
    Fintype.card_fin]

theorem rank_Q : bilinearRank (polynomialQuotientMultiplication 4 ℂ I) = tensorRank cT := by
  obtain ⟨⟨e, he⟩, _⟩ := transfer
  have h1 : algebraRank ℂ B = algebraRank ℂ Q := algebraRank_congr e he
  have h2 : algebraRank ℂ B = tensorRank (structureTensor (StructAlg.basis : Basis (Fin 9) ℂ B)) :=
    algebraRank_eq _
  have h3 : structureTensor (StructAlg.basis : Basis (Fin 9) ℂ B) = cT := StructAlg.structureTensor_basis
  show algebraRank ℂ Q = _
  rw [← h1, h2, h3]

theorem borderRank_Q : bilinearBorderRank (polynomialQuotientMultiplication 4 ℂ I) = borderRank cT := by
  obtain ⟨⟨e, he⟩, _⟩ := transfer
  have h1 : bilinearBorderRank (LinearMap.mul ℂ B) = bilinearBorderRank (LinearMap.mul ℂ Q) :=
    bilinearBorderRank_congr (LinearMap.mul ℂ Q) (LinearMap.mul ℂ B) e e e (fun x y => (he x y).symm)
  have h2 := bilinearBorderRank_mul_eq (StructAlg.basis : Basis (Fin 9) ℂ B)
  have h3 : structureTensor (StructAlg.basis : Basis (Fin 9) ℂ B) = cT := StructAlg.structureTensor_basis
  show bilinearBorderRank (LinearMap.mul ℂ Q) = _
  rw [← h1, h2, h3]

theorem rank_ge : 17 ≤ bilinearRank (polynomialQuotientMultiplication 4 ℂ I) := by
  have _ := transfer.2
  have h := algebraRank_alderStrassen_local ℂ Q
  have e := finrank_Q
  exact le_of_eq_of_le (by omega) h

theorem quad_ge : 17 ≤
    StraightLine.quadraticComplexity (bilinearPolynomials (polynomialQuotientMultiplication 4 ℂ I)) := by
  have _ := transfer.2
  have h := quadraticComplexity_alderStrassen_local ℂ Q
  have e := finrank_Q
  exact le_of_eq_of_le (by omega) h

theorem border_ge : 9 ≤ bilinearBorderRank (polynomialQuotientMultiplication 4 ℂ I) := by
  rw [borderRank_Q]
  exact le_borderRank_of_int_first ℂ T0 id (fun z => (0, z)) (fun x y => if x = y then 1 else 0) 1
    (by decide +kernel) (by simp)

/-- Rational decompositions bound the rank of `cT`. -/
theorem tensorRank_le_of_rat {rk : ℕ} (a b c : Fin rk → Fin 9 → ℚ)
    (h : ∀ i j o, (T0 i j o : ℚ) = ∑ t, a t i * b t j * c t o) : tensorRank cT ≤ rk :=
  tensorRank_le
    { a := fun t i => (a t i : ℂ)
      b := fun t j => (b t j : ℂ)
      c := fun t o => (c t o : ℂ)
      coefficients := fun i j o => by
        have h' := congrArg (Rat.cast : ℚ → ℂ) (h i j o)
        push_cast at h'
        exact h' }

/-- The first two factors of a decomposition of `cT` with 21 terms. -/
def da : Fin 21 → Fin 9 → ℚ :=
  ![![1, 0, 0, 0, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 0, -1, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 0, -1, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0, 0, -1, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0, 0, 0, -1], ![1, 1, 0, 1, 0, 0, 0, 0, 0], ![1, 1, -1, 1, 0, 0, 0, 0, 0], ![0, -1, 0, -1, 0, 0, 0, 0, 0], ![1, -1, -1, 1, 0, 0, 0, 0, 0], ![1, -1, 0, -1, 0, 0, 0, 0, 0], ![1, 1, 0, -1, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, -1, 0, 0, 0, 0], ![0, -1, 1, 0, 1, 0, 0, 0, 0], ![1, 1, 1, 0, 1, 0, 0, 0, 0], ![1, -1, 0, 0, -1, 0, 0, 0, 0], ![0, -1, -1, -1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, -1, 0, 0, 0, 0]]

/-- The third factors of the decomposition. -/
def dc : Fin 21 → Fin 9 → ℚ :=
  ![![0, 0, 0, 0, 0, 1/2, 0, 0, 0], ![0, 0, 0, 0, 0, -1/2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1/2, 0, 0], ![0, 0, 0, 0, 0, 0, -1/2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1/2, 0], ![0, 0, 0, 0, 0, 0, 0, -1/2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1/2], ![0, 0, 0, 0, 0, 0, 0, 0, -1/2], ![1/2, -1/4, 0, 3/4, 3/4, -1/4, 1, 0, 0], ![0, 1/3, -1/3, -1/3, -1/3, 1/3, -1/2, 0, -1/6], ![-1, 1/4, 1, -1/4, -5/4, 1/4, -3/2, 0, 1/2], ![0, -1/4, 0, 1/4, 1/4, -1/4, 0, 0, 0], ![1/2, -5/12, -1/3, -1/12, 11/12, 1/12, 1/2, 0, -1/6], ![0, 1/4, 0, -1/4, -1/4, -1/4, 0, 0, 0], ![0, -1/6, 2/3, 1/6, 1/6, -1/6, 0, 0, -2/3], ![0, 1/4, 0, -1/4, -1/4, 1/4, -1/2, -1/2, -1/2], ![0, -1/4, 0, 1/4, 1/4, -1/4, 1/2, 0, 1/2], ![0, 1/4, 0, -1/4, -1/4, 1/4, -1/2, 0, 1/2], ![0, 1/4, 0, -1/4, -5/4, 1/4, -1/2, 0, 1/2], ![0, 1/12, -1/3, -1/12, -1/12, 1/12, 1/2, 0, -1/6], ![0, -1/2, 0, 1/2, 3/2, -1/2, 1, 1/2, -1]]

theorem dec_ok : ∀ i j o, (T0 i j o : ℚ) = ∑ t, da t i * da t j * dc t o := by decide +kernel

theorem rank_le : bilinearRank (polynomialQuotientMultiplication 4 ℂ I) ≤ 21 := by
  rw [rank_Q]
  exact tensorRank_le_of_rat da da dc dec_ok

theorem main  :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.polynomialQuotientMultiplication 4 ℂ (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} ^ 2 + Ideal.span {MvPolynomial.X 2, MvPolynomial.X 3} ^ 2))) ≤ 21 := by
  show StraightLine.quadraticComplexity (bilinearPolynomials (polynomialQuotientMultiplication 4 ℂ I)) ≤ 21
  exact ((quadraticComplexity_bilinearPolynomials_le_bilinearRank _).trans rank_le).trans (by norm_num)

end FiniteDimensionalPolynomialQuotients.R003493