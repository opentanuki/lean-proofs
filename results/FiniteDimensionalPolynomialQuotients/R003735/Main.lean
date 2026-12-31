import Catalogue.FiniteDimensionalPolynomialQuotients
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Data.Complex.Basic
import Catalogue.RankHelpers.LiteralInstances
import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Algebra.QuadraticAlderStrassen
import OpenTanuki.Catalogue.IntegerCertificate
import OpenTanuki.Algebra.SquareZeroRank

/-! Multiplication in a finite-dimensional quotient of a polynomial ring, through a model algebra with integer structure constants. -/

namespace FiniteDimensionalPolynomialQuotients.R003735
set_option linter.unusedSimpArgs false

open OpenTanuki Catalogue MvPolynomial Module

/-- The ideal `I`. -/
noncomputable abbrev I : Ideal (MvPolynomial (Fin 3) ℂ) :=
  Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2, MvPolynomial.X 2 ^ 2}

/-- The quotient `ℂ[x]/I`. -/
abbrev Q : Type := FiniteDimensionalPolynomialQuotients 3 ℂ I

/-- The monomials that form a basis of `ℂ[x]/I`. -/
noncomputable def m : Fin 6 → MvPolynomial (Fin 3) ℂ :=
  ![1, X 2, X 1, X 0, X 1 * X 2, X 0 * X 2]

/-- The structure constants of `ℂ[x]/I` in the basis `m`. -/
def T0 : Fin 6 → Fin 6 → Fin 6 → ℤ :=
  ![![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]],
    ![![0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]],
    ![![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]]]

/-- The structure tensor over `ℂ`. -/
abbrev cT : Tensor 6 6 6 ℂ := fun i j k => (T0 i j k : ℂ)

/-- The algebra with structure tensor `cT`. -/
abbrev B : Type := StructAlg ℂ cT

theorem T0_unit : ∀ j k : Fin 6, T0 0 j k = if j = k then 1 else 0 := by decide

theorem T0_unit' : ∀ i k : Fin 6, T0 i 0 k = if i = k then 1 else 0 := by decide

theorem T0_comm : ∀ i j k : Fin 6, T0 i j k = T0 j i k := by decide

theorem T0_assoc : ∀ i j k l : Fin 6, ∑ m, T0 i j m * T0 m k l = ∑ m, T0 j k m * T0 i m l := by
  decide +kernel

theorem cT_unit : ∀ j k : Fin 6, cT 0 j k = if j = k then 1 else 0 := fun j k => by
  simp only [cT, T0_unit j k]; split_ifs <;> simp

theorem cT_unit' : ∀ i k : Fin 6, cT i 0 k = if i = k then 1 else 0 := fun i k => by
  simp only [cT, T0_unit' i k]; split_ifs <;> simp

theorem cT_assoc : ∀ i j k l : Fin 6, ∑ m, cT i j m * cT m k l = ∑ m, cT j k m * cT i m l :=
  fun i j k l => by
    have h := congrArg (Int.cast : ℤ → ℂ) (T0_assoc i j k l)
    push_cast at h
    exact h

/-- `B` is a commutative ring with identity `e_0`. -/
noncomputable abbrev BRing : CommRing B :=
  { StructAlg.ring ((StructAlg.basis : Basis (Fin 6) ℂ B) 0) (StructAlg.basis_mul_of_tensor cT_unit)
      (StructAlg.mul_basis_of_tensor cT_unit') (StructAlg.mul_assoc_of_tensor cT_assoc) with
    mul_comm := fun x y => StructAlg.ext fun k => by
      show ∑ i, ∑ j, cT i j k * x i * y j = ∑ i, ∑ j, cT i j k * y i * x j
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [cT]
      rw [T0_comm]
      ring }

/-- An integer coordinate vector as an element of `B`. -/
def castV (v : Fin 6 → ℤ) : B := fun k => (v k : ℂ)

/-- The product of integer coordinate vectors. -/
def mulZ (v w : Fin 6 → ℤ) : Fin 6 → ℤ := fun k => ∑ i, ∑ j, T0 i j k * v i * w j

/-- The coordinate vector of `e_j`. -/
def unitZ (j : Fin 6) : Fin 6 → ℤ := fun k => if j = k then 1 else 0

/-- Powers of integer coordinate vectors. -/
def powZ (v : Fin 6 → ℤ) : ℕ → Fin 6 → ℤ
  | 0 => unitZ 0
  | n + 1 => mulZ (powZ v n) v

theorem castV_mul (v w : Fin 6 → ℤ) : castV v * castV w = castV (mulZ v w) :=
  StructAlg.ext fun k => by
    show ∑ i, ∑ j, cT i j k * castV v i * castV w j = castV (mulZ v w) k
    simp only [castV, mulZ, cT]
    push_cast
    rfl

theorem castV_add (v w : Fin 6 → ℤ) : castV v + castV w = castV (v + w) :=
  StructAlg.ext fun k => by simp [castV]

theorem castV_sub (v w : Fin 6 → ℤ) : castV v - castV w = castV (v - w) :=
  StructAlg.ext fun k => by simp [castV]

theorem castV_neg (v : Fin 6 → ℤ) : -castV v = castV (-v) :=
  StructAlg.ext fun k => by simp [castV]

theorem basis_eq (j : Fin 6) : (StructAlg.basis : Basis (Fin 6) ℂ B) j = castV (unitZ j) :=
  StructAlg.ext fun k => by
    rw [StructAlg.basis_apply]
    simp only [castV, unitZ]
    split_ifs <;> simp

theorem castV_eq_zero {v : Fin 6 → ℤ} (h : v = 0) : castV v = 0 :=
  StructAlg.ext fun k => by simp [castV, h]

theorem castV_congr {v w : Fin 6 → ℤ} (h : v = w) : castV v = castV w := h ▸ rfl

/-- The coordinates of the variables in the basis `m`. -/
def gen : Fin 3 → Fin 6 → ℤ := ![![0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0]]

/-- The span of the classes of the basis monomials. -/
noncomputable abbrev S : Submodule ℂ Q := Submodule.span ℂ (Set.range fun j => Ideal.Quotient.mk I (m j))

/-- The generators of `I`. -/
noncomputable def gs : Fin 4 → MvPolynomial (Fin 3) ℂ := ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2, MvPolynomial.X 2 ^ 2]

theorem gs_mem : ∀ l, gs l ∈ I := by
  intro l
  fin_cases l <;> exact Ideal.subset_span (by simp [gs])

theorem memComb {P : MvPolynomial (Fin 3) ℂ} (qs : Fin 4 → MvPolynomial (Fin 3) ℂ)
    (h : P = ∑ l, qs l * gs l) : P ∈ I :=
  h ▸ Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (gs_mem l)

/-- A combination of the basis monomials with integer coefficients. -/
noncomputable def lc (c : Fin 6 → ℤ) : MvPolynomial (Fin 3) ℂ := ∑ k, (c k : MvPolynomial (Fin 3) ℂ) * m k

theorem memLC {p : MvPolynomial (Fin 3) ℂ} (c : Fin 6 → ℤ) (h : p - lc c ∈ I) :
    Ideal.Quotient.mk I p ∈ S := by
  have e : Ideal.Quotient.mk I p = Ideal.Quotient.mk I (lc c) := Ideal.Quotient.eq.mpr h
  rw [e, lc, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [map_mul, map_intCast, ← zsmul_eq_mul]
  exact zsmul_mem (Submodule.subset_span (Set.mem_range_self k)) _

theorem span_0_0 : Ideal.Quotient.mk I (X 0 * m 0) ∈ S :=
  memLC ![0, 0, 0, 1, 0, 0] (memComb ![0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_0_1 : Ideal.Quotient.mk I (X 0 * m 1) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 1] (memComb ![0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_0_2 : Ideal.Quotient.mk I (X 0 * m 2) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0] (memComb ![0, 1, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_0_3 : Ideal.Quotient.mk I (X 0 * m 3) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0] (memComb ![1, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_0_4 : Ideal.Quotient.mk I (X 0 * m 4) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0] (memComb ![0, X 2, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_0_5 : Ideal.Quotient.mk I (X 0 * m 5) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0] (memComb ![X 2, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_0 : Ideal.Quotient.mk I (X 1 * m 0) ∈ S :=
  memLC ![0, 0, 1, 0, 0, 0] (memComb ![0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_1 : Ideal.Quotient.mk I (X 1 * m 1) ∈ S :=
  memLC ![0, 0, 0, 0, 1, 0] (memComb ![0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_2 : Ideal.Quotient.mk I (X 1 * m 2) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0] (memComb ![0, 0, 1, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_3 : Ideal.Quotient.mk I (X 1 * m 3) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0] (memComb ![0, 1, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_4 : Ideal.Quotient.mk I (X 1 * m 4) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0] (memComb ![0, 0, X 2, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_5 : Ideal.Quotient.mk I (X 1 * m 5) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0] (memComb ![0, X 2, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_0 : Ideal.Quotient.mk I (X 2 * m 0) ∈ S :=
  memLC ![0, 1, 0, 0, 0, 0] (memComb ![0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_1 : Ideal.Quotient.mk I (X 2 * m 1) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 1] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_2 : Ideal.Quotient.mk I (X 2 * m 2) ∈ S :=
  memLC ![0, 0, 0, 0, 1, 0] (memComb ![0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_3 : Ideal.Quotient.mk I (X 2 * m 3) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 1] (memComb ![0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_4 : Ideal.Quotient.mk I (X 2 * m 4) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, X 1] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_5 : Ideal.Quotient.mk I (X 2 * m 5) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, X 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_X : ∀ (v : Fin 3) (j : Fin 6), Ideal.Quotient.mk I (X v * m j) ∈ S := by
  intro v j
  fin_cases v <;> fin_cases j
  exacts [span_0_0, span_0_1, span_0_2, span_0_3, span_0_4, span_0_5, span_1_0, span_1_1, span_1_2, span_1_3, span_1_4, span_1_5, span_2_0, span_2_1, span_2_2, span_2_3, span_2_4, span_2_5]

theorem span_all (p : MvPolynomial (Fin 3) ℂ) : Ideal.Quotient.mk I p ∈ S := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : (C a : MvPolynomial (Fin 3) ℂ) = a • m 0 := by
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

theorem nil_B : ∀ j : Fin 6, j ≠ 0 → powZ (unitZ j) 6 = 0 := by decide +kernel

/-- `ℂ[x]/I` is isomorphic to `B` through a multiplicative linear equivalence, and it is a local
ring. -/
theorem transfer : (∃ e : Q ≃ₗ[ℂ] B, ∀ x y, e (x * y) = e x * e y) ∧ IsLocalRing Q := by
  let _ : CommRing B := BRing
  let _ : Algebra ℂ B := Algebra.ofModule smul_mul_assoc mul_smul_comm
  have castV_one : (1 : B) = castV (unitZ 0) := basis_eq 0
  have cm : ∀ v w : Fin 6 → ℤ, castV v * castV w = castV (mulZ v w) := castV_mul
  have ca : ∀ v w : Fin 6 → ℤ, castV v + castV w = castV (v + w) := castV_add
  have cs : ∀ v w : Fin 6 → ℤ, castV v - castV w = castV (v - w) := castV_sub
  have cn : ∀ v : Fin 6 → ℤ, -castV v = castV (-v) := castV_neg
  have castV_pow : ∀ (v : Fin 6 → ℤ) (n : ℕ), castV v ^ n = castV (powZ v n) := by
    intro v n
    induction n with
    | zero => rw [pow_zero]; exact castV_one
    | succ n ih => rw [pow_succ, ih, cm]; rfl
  let φ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] B := aeval fun i => castV (gen i)
  have φ_gens : ∀ g ∈ ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2, MvPolynomial.X 2 ^ 2} : Set (MvPolynomial (Fin 3) ℂ)), φ g = 0 := by
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl
    all_goals
      simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
      exact castV_eq_zero (by decide +kernel)
  have φ_I : ∀ a ∈ I, φ a = 0 := fun a ha =>
    (RingHom.mem_ker).mp (Ideal.span_le.mpr (fun g hg => (RingHom.mem_ker).mpr (φ_gens g hg)) ha)
  have φ_m_0 : φ (1) = castV (unitZ 0) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
  have φ_m_1 : φ (X 2) = castV (unitZ 1) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
    exact castV_congr (by decide +kernel)
  have φ_m_2 : φ (X 1) = castV (unitZ 2) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
    exact castV_congr (by decide +kernel)
  have φ_m_3 : φ (X 0) = castV (unitZ 3) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
    exact castV_congr (by decide +kernel)
  have φ_m_4 : φ (X 1 * X 2) = castV (unitZ 4) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
    exact castV_congr (by decide +kernel)
  have φ_m_5 : φ (X 0 * X 2) = castV (unitZ 5) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
    exact castV_congr (by decide +kernel)
  have φ_m : ∀ j, φ (m j) = (StructAlg.basis : Basis (Fin 6) ℂ B) j := by
    intro j
    rw [basis_eq]
    fin_cases j
    exacts [φ_m_0, φ_m_1, φ_m_2, φ_m_3, φ_m_4, φ_m_5]
  let ψ : Q →ₐ[ℂ] B := Ideal.Quotient.liftₐ I φ φ_I
  have ψ_mk : ∀ p, ψ (Ideal.Quotient.mk I p) = φ p := fun p => rfl
  let σ : B →ₗ[ℂ] Q :=
    (StructAlg.basis : Basis (Fin 6) ℂ B).constr ℂ fun j => Ideal.Quotient.mk I (m j)
  have ψσ : ∀ b, ψ (σ b) = b := by
    have h : ψ.toLinearMap ∘ₗ σ = LinearMap.id := (StructAlg.basis : Basis (Fin 6) ℂ B).ext fun j => by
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
    let b := (StructAlg.basis : Basis (Fin 6) ℂ B)
    have hnil : ∀ i : Fin 5, IsNilpotent (b i.succ) := fun i =>
      ⟨6, by rw [basis_eq, castV_pow, nil_B _ (Fin.succ_ne_zero i)]; exact castV_eq_zero rfl⟩
    have ha : a = a 0 • (1 : B) + ∑ i : Fin 5, a i.succ • b i.succ := by
      conv_lhs => rw [← b.sum_repr a]
      rw [Fin.sum_univ_succ]
      rfl
    have hn : IsNilpotent (∑ i : Fin 5, a i.succ • b i.succ) :=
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

theorem finrank_Q : finrank ℂ Q = 6 := by
  obtain ⟨⟨e, _⟩, _⟩ := transfer
  rw [e.finrank_eq, Module.finrank_eq_card_basis (StructAlg.basis : Basis (Fin 6) ℂ B),
    Fintype.card_fin]

theorem rank_Q : bilinearRank (polynomialQuotientMultiplication 3 ℂ I) = tensorRank cT := by
  obtain ⟨⟨e, he⟩, _⟩ := transfer
  have h1 : algebraRank ℂ B = algebraRank ℂ Q := algebraRank_congr e he
  have h2 : algebraRank ℂ B = tensorRank (structureTensor (StructAlg.basis : Basis (Fin 6) ℂ B)) :=
    algebraRank_eq _
  have h3 : structureTensor (StructAlg.basis : Basis (Fin 6) ℂ B) = cT := StructAlg.structureTensor_basis
  show algebraRank ℂ Q = _
  rw [← h1, h2, h3]

theorem borderRank_Q : bilinearBorderRank (polynomialQuotientMultiplication 3 ℂ I) = borderRank cT := by
  obtain ⟨⟨e, he⟩, _⟩ := transfer
  have h1 : bilinearBorderRank (LinearMap.mul ℂ B) = bilinearBorderRank (LinearMap.mul ℂ Q) :=
    bilinearBorderRank_congr (LinearMap.mul ℂ Q) (LinearMap.mul ℂ B) e e e (fun x y => (he x y).symm)
  have h2 := bilinearBorderRank_mul_eq (StructAlg.basis : Basis (Fin 6) ℂ B)
  have h3 : structureTensor (StructAlg.basis : Basis (Fin 6) ℂ B) = cT := StructAlg.structureTensor_basis
  show bilinearBorderRank (LinearMap.mul ℂ Q) = _
  rw [← h1, h2, h3]

theorem rank_ge : 11 ≤ bilinearRank (polynomialQuotientMultiplication 3 ℂ I) := by
  have _ := transfer.2
  have h := algebraRank_alderStrassen_local ℂ Q
  have e := finrank_Q
  exact le_of_eq_of_le (by omega) h

theorem quad_ge : 11 ≤
    StraightLine.quadraticComplexity (bilinearPolynomials (polynomialQuotientMultiplication 3 ℂ I)) := by
  have _ := transfer.2
  have h := quadraticComplexity_alderStrassen_local ℂ Q
  have e := finrank_Q
  exact le_of_eq_of_le (by omega) h

theorem border_ge : 6 ≤ bilinearBorderRank (polynomialQuotientMultiplication 3 ℂ I) := by
  rw [borderRank_Q]
  exact le_borderRank_of_int_first ℂ T0 id (fun z => (0, z)) (fun x y => if x = y then 1 else 0) 1
    (by decide +kernel) (by simp)

/-- Rational decompositions bound the rank of `cT`. -/
theorem tensorRank_le_of_rat {rk : ℕ} (a b c : Fin rk → Fin 6 → ℚ)
    (h : ∀ i j o, (T0 i j o : ℚ) = ∑ t, a t i * b t j * c t o) : tensorRank cT ≤ rk :=
  tensorRank_le
    { a := fun t i => (a t i : ℂ)
      b := fun t j => (b t j : ℂ)
      c := fun t o => (c t o : ℂ)
      coefficients := fun i j o => by
        have h' := congrArg (Rat.cast : ℚ → ℂ) (h i j o)
        push_cast at h'
        exact h' }

/-- The first two factors of a decomposition of `cT` with 12 terms. -/
def da : Fin 12 → Fin 6 → ℚ :=
  ![![1, 0, 0, 0, 1, 0], ![1, 0, 0, 0, -1, 0], ![1, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, -1], ![1, -1, 2, 2, 0, 0], ![1, -2, 4, 4, 0, 0], ![1, -2, 2, -2, 0, 0], ![1, -4, 4, -4, 0, 0], ![1, -1, -1, 1, 0, 0], ![1, -2, -2, 2, 0, 0], ![1, 1, 2, 2, 0, 0], ![1, 2, 4, 4, 0, 0]]

/-- The third factors of the decomposition. -/
def dc : Fin 12 → Fin 6 → ℚ :=
  ![![0, 0, 0, 0, 1/2, 0], ![0, 0, 0, 0, -1/2, 0], ![0, 0, 0, 0, 0, 1/2], ![0, 0, 0, 0, 0, -1/2], ![-8/9, -1, 5/12, 3/4, 1/24, 5/24], ![2/9, 1/4, -5/48, -3/16, -1/24, -1/12], ![4/9, 0, 1/6, -1/2, 5/48, -5/48], ![-1/9, 0, -1/24, 1/8, -1/24, 1/24], ![8/9, 0, -2/3, 0, -1/6, 1/6], ![-2/9, 0, 1/6, 0, 5/48, -5/48], ![8/9, 1, 1/12, -1/4, -1/24, -5/24], ![-2/9, -1/4, -1/48, 1/16, 1/24, 1/12]]

theorem dec_ok : ∀ i j o, (T0 i j o : ℚ) = ∑ t, da t i * da t j * dc t o := by decide +kernel

theorem rank_le : bilinearRank (polynomialQuotientMultiplication 3 ℂ I) ≤ 12 := by
  rw [rank_Q]
  exact tensorRank_le_of_rat da da dc dec_ok

/-- The subspace of `B` where the coordinates in `S` vanish. -/
def cs (S : Finset (Fin 6)) : Submodule ℂ B where
  carrier := {z | ∀ k ∈ S, z k = 0}
  add_mem' := fun {a b} ha hb k hk => by rw [StructAlg.add_apply, ha k hk, hb k hk, add_zero]
  zero_mem' := fun k _ => rfl
  smul_mem' := fun c z hz k hk => by rw [StructAlg.smul_apply, hz k hk, mul_zero]

theorem mem_cs_empty (z : B) : z ∈ cs ∅ := fun k hk => absurd hk (Finset.notMem_empty k)

/-- Products land in a coordinate subspace when the structure constants vanish there. -/
theorem mul_mem_cs {S₁ S₂ S₃ : Finset (Fin 6)}
    (htab : ∀ i j k, i ∉ S₁ → j ∉ S₂ → k ∈ S₃ → T0 i j k = 0) {a z : B} (ha : a ∈ cs S₁)
    (hz : z ∈ cs S₂) : a * z ∈ cs S₃ := by
  intro k hk
  rw [StructAlg.mul_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hi : i ∈ S₁
  · rw [ha i hi, mul_zero, zero_mul]
  by_cases hj : j ∈ S₂
  · rw [hz j hj, mul_zero]
  · simp [cT, htab i j k hi hj hk]

theorem basis_mem_cs {S : Finset (Fin 6)} {j : Fin 6} (h : j ∉ S) :
    (StructAlg.basis : Basis (Fin 6) ℂ B) j ∈ cs S := fun k hk => by
  have hne : j ≠ k := fun e => h (e ▸ hk)
  simp [StructAlg.basis_apply, hne]

theorem finrank_cs_ge (S : Finset (Fin 6)) {r : ℕ} (L : Fin r → Fin 6)
    (hL : Function.Injective L) (hLS : ∀ t, L t ∉ S) : r ≤ finrank ℂ (cs S) := by
  have hli := (StructAlg.basis : Basis (Fin 6) ℂ B).linearIndependent.comp L hL
  have hspan : Submodule.span ℂ (Set.range ((StructAlg.basis : Basis (Fin 6) ℂ B) ∘ L)) ≤ cs S := by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact basis_mem_cs (hLS t)
  have h := Submodule.finrank_mono hspan
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at h

section QuadBlock

open Finset

/-- A symmetric matrix `a bᵀ + b aᵀ` has rank at most two: if `D` times its entries at
`(1,1)`, `(1,3)`, `(1,2)` vanish and `D P(1,4) = D P(2,3) = e`, then `e = 0`. -/
theorem polar_rank_two_aux (D a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ e : ℂ)
    (h11 : D * (a₁ * b₁ + a₁ * b₁) = 0) (h13 : D * (a₁ * b₃ + a₃ * b₁) = 0)
    (h12 : D * (a₁ * b₂ + a₂ * b₁) = 0)
    (h14 : D * (a₁ * b₄ + a₄ * b₁) = e) (h23 : D * (a₂ * b₃ + a₃ * b₂) = e) : e = 0 := by
  have hY : (D * (a₁ * b₃ - a₃ * b₁)) ^ 2 = 0 := by
    linear_combination (D * (a₁ * b₃ + a₃ * b₁)) * h13 - (D * (a₃ * b₃ + a₃ * b₃)) * h11 
  have hY0 : D * (a₁ * b₃ - a₃ * b₁) = 0 := pow_eq_zero_iff two_ne_zero |>.mp hY
  have he : e ^ 2 = 0 := by
    linear_combination (D * (a₃ * b₄ + a₄ * b₃)) * h12 + (D * (a₂ * b₄ - a₄ * b₂)) * hY0 -
      (D * (a₂ * b₃ + a₃ * b₂)) * h14 - e * h23
  exact pow_eq_zero_iff two_ne_zero |>.mp he

/-- Two products of linear forms in both inputs cannot compute the pair of forms
`(u₁v₂ + u₂v₁, u₂v₂)`. -/
theorem quad_false_of_le_two {M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] [AddCommGroup P] [Module ℂ P] {f : M →ₗ[ℂ] N →ₗ[ℂ] P} {x y : M} {x' y' : N}
    {φ ψ : P →ₗ[ℂ] ℂ}
    (h1 : φ (f x x') = 0) (h2 : φ (f x y') = 1) (h3 : φ (f y x') = 1)
    (h5 : ψ (f x x') = 0) (h6 : ψ (f x y') = 0) (h7 : ψ (f y x') = 0) (h8 : ψ (f y y') = 1)
    (k : ℕ) (hk : k ≤ 2) (hq : QuadraticAlgorithmWithin f k) : False := by
  obtain ⟨u, v, c, hc⟩ := hq
  have hp := polar_of_quadraticAlgorithm hc
  have ev (χ : P →ₗ[ℂ] ℂ) (z z' : M × N) :
      χ (f z.1 z'.2 + f z'.1 z.2) = ∑ t, (u t z * v t z' + u t z' * v t z) * χ (c t) := by
    rw [hp, map_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [map_smul, smul_eq_mul]
  have Φss := ev φ (x, 0) (x, 0)
  have Φss' := ev φ (x, 0) (0, x')
  have Φst := ev φ (x, 0) (y, 0)
  have Φst' := ev φ (x, 0) (0, y')
  have Φts' := ev φ (y, 0) (0, x')
  have Ψss := ev ψ (x, 0) (x, 0)
  have Ψss' := ev ψ (x, 0) (0, x')
  have Ψst := ev ψ (x, 0) (y, 0)
  have Ψst' := ev ψ (x, 0) (0, y')
  have Ψts' := ev ψ (y, 0) (0, x')
  have Ψtt' := ev ψ (y, 0) (0, y')
  dsimp only at Φss Φss' Φst Φst' Φts' Ψss Ψss' Ψst Ψst' Ψts' Ψtt'
  simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add] at Φss Φss' Φst Φst' Φts' Ψss Ψss' Ψst Ψst' Ψts' Ψtt'
  rw [h1] at Φss'
  rw [h2] at Φst'
  rw [h3] at Φts'
  rw [h5] at Ψss'
  rw [h6] at Ψst'
  rw [h7] at Ψts'
  rw [h8] at Ψtt'
  interval_cases k
  · simp at Ψtt'
  · simp only [Fin.sum_univ_one] at Φss Φss' Φst Φst' Φts'
    have h := polar_rank_two_aux (φ (c 0)) (u 0 (x, 0)) (u 0 (y, 0)) (u 0 (0, x')) (u 0 (0, y'))
      (v 0 (x, 0)) (v 0 (y, 0)) (v 0 (0, x')) (v 0 (0, y')) 1
      (by linear_combination -Φss) (by linear_combination -Φss') (by linear_combination -Φst)
      (by linear_combination -Φst') (by linear_combination -Φts')
    exact one_ne_zero h
  · simp only [Fin.sum_univ_two] at Φss Φss' Φst Φst' Φts' Ψss Ψss' Ψst Ψst' Ψts' Ψtt'
    have h₁ := polar_rank_two_aux (φ (c 0) * ψ (c 1) - φ (c 1) * ψ (c 0))
      (u 0 (x, 0)) (u 0 (y, 0)) (u 0 (0, x')) (u 0 (0, y'))
      (v 0 (x, 0)) (v 0 (y, 0)) (v 0 (0, x')) (v 0 (0, y')) (ψ (c 1))
      (by linear_combination (-ψ (c 1)) * Φss + φ (c 1) * Ψss)
      (by linear_combination (-ψ (c 1)) * Φss' + φ (c 1) * Ψss')
      (by linear_combination (-ψ (c 1)) * Φst + φ (c 1) * Ψst)
      (by linear_combination (-ψ (c 1)) * Φst' + φ (c 1) * Ψst')
      (by linear_combination (-ψ (c 1)) * Φts' + φ (c 1) * Ψts')
    have h₀ := polar_rank_two_aux (φ (c 1) * ψ (c 0) - φ (c 0) * ψ (c 1))
      (u 1 (x, 0)) (u 1 (y, 0)) (u 1 (0, x')) (u 1 (0, y'))
      (v 1 (x, 0)) (v 1 (y, 0)) (v 1 (0, x')) (v 1 (0, y')) (ψ (c 0))
      (by linear_combination (-ψ (c 0)) * Φss + φ (c 0) * Ψss)
      (by linear_combination (-ψ (c 0)) * Φss' + φ (c 0) * Ψss')
      (by linear_combination (-ψ (c 0)) * Φst + φ (c 0) * Ψst)
      (by linear_combination (-ψ (c 0)) * Φst' + φ (c 0) * Ψst')
      (by linear_combination (-ψ (c 0)) * Φts' + φ (c 0) * Ψts')
    rw [h₀, h₁] at Ψtt'
    simp at Ψtt'

/-- A quadratic algorithm for the multiplication with `r` products gives one for `ℓ ∘ μ` with
`r - 2 dim I - dim (A ⧸ I)` products, where `μ : M × M → A` is the restricted multiplication,
`I` a nilpotent two-sided ideal, `I I, M I, I M ⊆ I₀ ⊆ I`, `M M ⊆ I`, and `ℓ` vanishes on `I₀`. -/
theorem quad_mul_mem {A : Type*} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
    (I : Ideal A) [I.IsTwoSided] (hI : IsNilpotent I)
    (I₀ : Submodule ℂ A) (hI₀ : ∀ z ∈ I₀, z ∈ I) (M : Submodule ℂ A)
    (hII : ∀ z ∈ I, ∀ z' ∈ I, z * z' ∈ I₀) (hMI : ∀ x ∈ M, ∀ z ∈ I, x * z ∈ I₀)
    (hIM : ∀ z ∈ I, ∀ x ∈ M, z * x ∈ I₀) (hMM : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ I)
    {W : Type*} [AddCommGroup W] [Module ℂ W] (ℓ : A →ₗ[ℂ] W) (hℓ : ∀ z ∈ I₀, ℓ z = 0)
    {r : ℕ} (h : QuadraticAlgorithmWithin (LinearMap.mul ℂ A) r) :
    ∃ r', QuadraticAlgorithmWithin
        (((LinearMap.mul ℂ A).compl₁₂ M.subtype M.subtype).compr₂ ℓ) r' ∧
      r' + 2 * finrank ℂ (I.restrictScalars ℂ) + finrank ℂ (A ⧸ I) ≤ r := by
  classical
  obtain ⟨u, v, c, hc⟩ := h
  have hpol := polar_of_quadraticAlgorithm hc
  let I' := I.restrictScalars ℂ
  let J : Submodule ℂ (A × A) := I'.prod I'
  obtain ⟨L, K, -, -, hkill, hsup, hdim, hstuck⟩ := exists_kill u v univ J ⊤
  rw [top_inf_eq] at hsup
  have hzero (z : A × A) (hz : z ∈ L ⊓ J) (z' : A × A) (hz' : z' ∈ L) :
      z.1 * z'.2 + z'.1 * z.2 = 0 := by
    have he := hpol z z'
    simp only [LinearMap.mul_apply'] at he
    rw [he]
    refine sum_eq_zero fun t _ => ?_
    by_cases htK : t ∈ K
    · rcases hkill t htK with h0 | h0
      · rw [h0 z (Submodule.mem_inf.mp hz).1, h0 z' hz', zero_mul, zero_mul, add_zero, zero_smul]
      · rw [h0 z (Submodule.mem_inf.mp hz).1, h0 z' hz', mul_zero, mul_zero, add_zero,
          zero_smul]
    · obtain ⟨h1, h2⟩ := hstuck t (mem_univ t) htK z hz
      rw [h1, h2, zero_mul, mul_zero, add_zero, zero_smul]
  have hbot : L ⊓ J = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    obtain ⟨hx, hy⟩ := Submodule.mem_prod.mp (Submodule.mem_inf.mp hz).2
    have hx' : z.1 ∈ I := hx
    have hy' : z.2 ∈ I := hy
    have hmem (p : A × A) : p ∈ L ⊔ J := by rw [hsup]; exact Submodule.mem_top
    obtain ⟨l₁, hl₁, j₁, hj₁, h₁⟩ := Submodule.mem_sup.mp (hmem ((0 : A), (1 : A)))
    obtain ⟨l₂, hl₂, j₂, hj₂, h₂⟩ := Submodule.mem_sup.mp (hmem ((1 : A), (0 : A)))
    obtain ⟨ha, hb⟩ := Submodule.mem_prod.mp hj₁
    obtain ⟨hc', hd⟩ := Submodule.mem_prod.mp hj₂
    have ha' : j₁.1 ∈ I := ha
    have hb' : j₁.2 ∈ I := hb
    have hc'' : j₂.1 ∈ I := hc'
    have hd' : j₂.2 ∈ I := hd
    have e₁ := hzero z hz l₁ hl₁
    have e₂ := hzero z hz l₂ hl₂
    rw [eq_sub_of_add_eq h₁] at e₁
    rw [eq_sub_of_add_eq h₂] at e₂
    simp only [Prod.fst_sub, Prod.snd_sub] at e₁ e₂
    have hx₁ : z.1 = z.1 * j₁.2 + j₁.1 * z.2 := eq_of_sub_eq_zero (by rw [← e₁]; noncomm_ring)
    have hy₁ : z.2 = j₂.1 * z.2 + z.1 * j₂.2 := eq_of_sub_eq_zero (by rw [← e₂]; noncomm_ring)
    have hpow (k : ℕ) : z.1 ∈ I ^ k ∧ z.2 ∈ I ^ k := by
      induction k with
      | zero =>
        simp only [Submodule.pow_zero, Ideal.one_eq_top, Submodule.mem_top, and_self]
      | succ k ih =>
        constructor
        · rw [hx₁]
          refine Ideal.add_mem _ ?_ ?_
          · rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul ih.1 hb'
          · rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul ha' ih.2
        · rw [hy₁]
          refine Ideal.add_mem _ ?_ ?_
          · rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul hc'' ih.2
          · rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul ih.1 hd'
    obtain ⟨e, he⟩ := hI
    obtain ⟨h1, h2⟩ := hpow e
    rw [he] at h1 h2
    exact Prod.ext (Ideal.mem_bot.mp h1) (Ideal.mem_bot.mp h2)
  have hJ : finrank ℂ J = 2 * finrank ℂ I' := by
    rw [(Submodule.prodEquiv I' I').finrank_eq, Module.finrank_prod]
    ring
  have hcard : K.card = 2 * finrank ℂ I' := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq L J
    rw [hsup, hbot, finrank_bot, finrank_top] at h
    rw [finrank_top] at hdim
    omega
  obtain ⟨σ', hσ'⟩ := exists_retraction_of_sup_eq_top L J hsup
  have hL (z : A × A) (hz : z ∈ L) : z.1 * z.2 = ∑ t ∈ Kᶜ, (u t z * v t z) • c t := by
    have h0 := hc z.1 z.2
    simp only [LinearMap.mul_apply', Prod.mk.eta] at h0
    rw [h0]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
    rw [Finset.mem_compl, not_not] at ht
    rcases hkill t ht with h0 | h0
    · rw [h0 z hz, zero_mul, zero_smul]
    · rw [h0 z hz, mul_zero, zero_smul]
  let q := Ideal.Quotient.mkₐ ℂ I
  obtain ⟨sec, hsec⟩ := q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective ℂ I))
  have hsec' (x : A ⧸ I) : q (sec x) = x := LinearMap.congr_fun hsec x
  have hq (a b : A) (hab : a - b ∈ I) : q b = q a := by
    rw [Ideal.Quotient.mkₐ_eq_mk]
    exact (Ideal.Quotient.eq.mpr hab).symm
  have hσq (a b : A) : q (σ' (a, b)).1 = q a ∧ q (σ' (a, b)).2 = q b := by
    obtain ⟨h1, h2⟩ := Submodule.mem_prod.mp (hσ' (a, b)).2
    exact ⟨hq a _ h1, hq b _ h2⟩
  have hspan : Submodule.span ℂ ((fun t => q (c t)) '' ((Kᶜ : Finset (Fin r)) : Set (Fin r))) =
      ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = q ((σ' (sec x, 1)).1 * (σ' (sec x, 1)).2) := by
      rw [map_mul, (hσq _ _).1, (hσq _ _).2, hsec', map_one, mul_one]
    rw [hx, hL _ (hσ' _).1, map_sum]
    exact Submodule.sum_mem _ fun t ht => by
      rw [show q ((u t (σ' (sec x, 1)) * v t (σ' (sec x, 1))) • c t) =
          (u t (σ' (sec x, 1)) * v t (σ' (sec x, 1))) • q (c t) from
        q.toLinearMap.map_smul _ _]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by simpa using ht, rfl⟩)
  obtain ⟨U, hU, bas, hbas⟩ := exists_basis_in (Kᶜ : Finset (Fin r)) (fun t => q (c t)) hspan
  let σ'' : A ⧸ I →ₗ[ℂ] A := bas.constr ℂ (fun i : U => c i)
  have hσ'' (i : U) : σ'' (q (c i)) = c i := by
    rw [← hbas i]
    exact bas.constr_basis ℂ _ i
  let π : A →ₗ[ℂ] A := LinearMap.id - σ''.comp q.toLinearMap
  have hπc (t : Fin r) (ht : t ∈ U) : π (c t) = 0 := by
    change c t - σ'' (q (c t)) = 0
    rw [hσ'' ⟨t, ht⟩, sub_self]
  have hπI (z : A) (hz : z ∈ I) : π z = z := by
    change z - σ'' (q z) = z
    rw [show q z = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero, sub_zero]
  let τ : (M × M) →ₗ[ℂ] A × A := σ'.comp (M.subtype.prodMap M.subtype)
  have hτ (x y : M) : τ (x, y) = σ' ((x : A), (y : A)) := rfl
  refine ⟨(Kᶜ \ U).card, quadraticAlgorithmWithin_of_finset (Kᶜ \ U) (fun t => (u t).comp τ)
    (fun t => (v t).comp τ) (fun t => ℓ (π (c t))) fun x y => ?_, ?_⟩
  · change ℓ ((x : A) * y) = _
    simp only [LinearMap.comp_apply, hτ]
    set p := σ' ((x : A), (y : A))
    obtain ⟨ha, hb⟩ := Submodule.mem_prod.mp (hσ' ((x : A), (y : A))).2
    have ha' : (x : A) - p.1 ∈ I := ha
    have hb' : (y : A) - p.2 ∈ I := hb
    have hxy : (x : A) * y ∈ I := hMM x x.2 y y.2
    have ht0 : p.1 * p.2 - (x : A) * y ∈ I₀ := by
      have e : p.1 * p.2 - (x : A) * y = -((x : A) * ((y : A) - p.2)) +
          -(((x : A) - p.1) * (y : A)) + ((x : A) - p.1) * ((y : A) - p.2) := by noncomm_ring
      rw [e]
      exact add_mem (add_mem (I₀.neg_mem (hMI x x.2 _ hb')) (I₀.neg_mem (hIM _ ha' y y.2)))
        (hII _ ha' _ hb')
    have hp : ℓ ((x : A) * y) = ℓ (π (p.1 * p.2)) := by
      rw [show p.1 * p.2 = (x : A) * y + (p.1 * p.2 - (x : A) * y) by abel, map_add,
        hπI _ hxy, hπI _ (hI₀ _ ht0), map_add, hℓ _ ht0, add_zero]
    rw [hp, hL p (hσ' _).1, map_sum, map_sum]
    simp only [LinearMap.map_smul]
    symm
    refine Finset.sum_subset Finset.sdiff_subset fun t ht ht' => ?_
    have htU : t ∈ U := by
      by_contra hn
      exact ht' (Finset.mem_sdiff.mpr ⟨ht, hn⟩)
    rw [hπc t htU, map_zero, smul_zero]
  · have h1 := Finset.card_sdiff_of_subset hU
    have h2 : finrank ℂ (A ⧸ I) = U.card := by
      rw [finrank_eq_card_basis bas, Fintype.card_coe]
    have h3 : Kᶜ.card + K.card = r := by
      rw [Finset.card_compl_add_card, Fintype.card_fin]
    have h4 := Finset.card_le_card hU
    change _ + 2 * finrank ℂ I' + _ ≤ r
    omega

/-- The bound `2 dim A` for quadratic algorithms from a two-sided subspace `J` with `J J J = 0`,
`I₀ ≤ J`, `M` with `J J, M J, J M ⊆ I₀`, `M M ⊆ J`, `dim A ≤ dim J + 3`, and the pair of forms
`(u₁v₂ + u₂v₁, u₂v₂)` on `x, y ∈ M`. -/
theorem two_mul_finrank_le_quad_of_forms {A : Type*} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
    (J I₀ M : Submodule ℂ A)
    (hJl : ∀ a z, z ∈ J → a * z ∈ J) (hJr : ∀ a z, z ∈ J → z * a ∈ J)
    (hJ3 : ∀ a ∈ J, ∀ b ∈ J, ∀ c ∈ J, a * b * c = 0) (hI₀ : I₀ ≤ J)
    (hJJ : ∀ z ∈ J, ∀ z' ∈ J, z * z' ∈ I₀) (hMJ : ∀ x ∈ M, ∀ z ∈ J, x * z ∈ I₀)
    (hJM : ∀ z ∈ J, ∀ x ∈ M, z * x ∈ I₀) (hMM : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ J)
    (hdim : finrank ℂ A ≤ finrank ℂ J + 3) {x y : A} (hx : x ∈ M) (hy : y ∈ M)
    (φ ψ : A →ₗ[ℂ] ℂ) (hφ : ∀ z ∈ I₀, φ z = 0) (hψ : ∀ z ∈ I₀, ψ z = 0)
    (h1 : φ (x * x) = 0) (h2 : φ (x * y) = 1) (h3 : φ (y * x) = 1)
    (h5 : ψ (x * x) = 0) (h6 : ψ (x * y) = 0) (h7 : ψ (y * x) = 0) (h8 : ψ (y * y) = 1)
    (r : ℕ) (hr : QuadraticAlgorithmWithin (LinearMap.mul ℂ A) r) : 2 * finrank ℂ A ≤ r := by
  let I : Ideal A :=
    { carrier := J
      add_mem' := J.add_mem
      zero_mem' := J.zero_mem
      smul_mem' := fun a z hz => hJl a z hz }
  have : I.IsTwoSided := ⟨fun b ha => hJr b _ ha⟩
  have hIJ : I.restrictScalars ℂ = J := Submodule.ext fun z => Iff.rfl
  have hd : finrank ℂ (A ⧸ I) + finrank ℂ (I.restrictScalars ℂ) = finrank ℂ A :=
    (I.restrictScalars ℂ).finrank_quotient_add_finrank
  have hJ' : finrank ℂ (I.restrictScalars ℂ) = finrank ℂ J := by rw [hIJ]
  have hnil : IsNilpotent I := by
    refine ⟨3, le_bot_iff.mp ?_⟩
    change I ^ (0 + 1 + 1 + 1) ≤ ⊥
    rw [Submodule.pow_succ, Submodule.pow_succ, Submodule.pow_succ, Submodule.pow_zero]
    refine Ideal.mul_le.mpr fun a ha b hb => ?_
    refine Submodule.mul_induction_on ha (fun a₁ ha₁ a₂ ha₂ => ?_) (fun s t hs ht => ?_)
    · rw [Ideal.mem_bot]
      exact hJ3 a₁ (Ideal.mul_le_right ha₁) a₂ ha₂ b hb
    · rw [Ideal.mem_bot] at hs ht ⊢
      rw [add_mul, hs, ht, add_zero]
  obtain ⟨r', hr', hle⟩ := quad_mul_mem I hnil I₀ (fun z hz => hI₀ hz) M hJJ hMJ hJM hMM
    (φ.prod ψ) (fun z hz => by simp [hφ z hz, hψ z hz]) hr
  have h3' : 3 ≤ r' := by
    by_contra hlt
    exact quad_false_of_le_two (f := ((LinearMap.mul ℂ A).compl₁₂ M.subtype M.subtype).compr₂
      (φ.prod ψ)) (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (x' := ⟨x, hx⟩) (y' := ⟨y, hy⟩)
      (φ := LinearMap.fst ℂ ℂ ℂ) (ψ := LinearMap.snd ℂ ℂ ℂ) h1 h2 h3 h5 h6 h7 h8 r' (by omega) hr'
  omega

/-- If `χ ∘ f` has an identity minor of size `ρ`, a quadratic algorithm for `f` has at least `ρ`
products whose output `χ` does not kill. -/
theorem minor_le_card {M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    [AddCommGroup P] [Module ℂ P] {f : M →ₗ[ℂ] N →ₗ[ℂ] P} {r : ℕ}
    {u v : Fin r → (M × N) →ₗ[ℂ] ℂ} {c : Fin r → P}
    (hc : ∀ x y, f x y = ∑ t, (u t (x, y) * v t (x, y)) • c t) (χ : P →ₗ[ℂ] ℂ) {ρ : ℕ}
    (a : Fin ρ → M) (b : Fin ρ → N) (hab : ∀ i j, χ (f (a i) (b j)) = if i = j then 1 else 0) :
    ρ ≤ (Finset.univ.filter fun t => χ (c t) ≠ 0).card := by
  classical
  set S := Finset.univ.filter fun t => χ (c t) ≠ 0 with hS
  let Λ : (M × N) →ₗ[ℂ] (S → ℂ) × (S → ℂ) :=
    LinearMap.prod (LinearMap.pi fun t : S => u t) (LinearMap.pi fun t : S => v t)
  let w : Fin ρ ⊕ Fin ρ → M × N := Sum.elim (fun i => (a i, 0)) (fun j => (0, b j))
  have hpol := polar_of_quadraticAlgorithm hc
  have hli : LinearIndependent ℂ (Λ ∘ w) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    set z := ∑ k, g k • w k with hz_def
    have hz : Λ z = 0 := by
      rw [hz_def, map_sum]
      simpa only [map_smul, Function.comp_apply] using hg
    have huv (t : Fin r) (ht : t ∈ S) : u t z = 0 ∧ v t z = 0 := by
      have h1 := congrArg (fun p => p.1 ⟨t, ht⟩) hz
      have h2 := congrArg (fun p => p.2 ⟨t, ht⟩) hz
      exact ⟨h1, h2⟩
    have hχ (z' : M × N) : χ (f z.1 z'.2 + f z'.1 z.2) = 0 := by
      rw [hpol, map_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [map_smul, smul_eq_mul]
      by_cases ht : t ∈ S
      · rw [(huv t ht).1, (huv t ht).2]
        ring
      · have h0 : χ (c t) = 0 := by
          by_contra hne
          exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩)
        rw [h0, mul_zero]
    have hz1 : z.1 = ∑ i, g (Sum.inl i) • a i := by
      rw [hz_def, Prod.fst_sum, Fintype.sum_sum_type]
      simp [w]
    have hz2 : z.2 = ∑ j, g (Sum.inr j) • b j := by
      rw [hz_def, Prod.snd_sum, Fintype.sum_sum_type]
      simp [w]
    intro k
    cases k with
    | inl j =>
      have h := hχ (0, b j)
      simp only [map_zero, LinearMap.zero_apply, add_zero] at h
      rw [hz1, map_sum, LinearMap.sum_apply, map_sum] at h
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hab, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
      exact h
    | inr i =>
      have h := hχ (a i, 0)
      simp only [map_zero, zero_add] at h
      rw [hz2, map_sum, map_sum] at h
      simp only [map_smul, smul_eq_mul, hab, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true] at h
      exact h
  have h := hli.fintype_card_le_finrank
  rw [Fintype.card_sum, Fintype.card_fin, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at h
  omega

/-- The bound `2 dim A` for quadratic algorithms from a two-sided subspace `J` with `J J = 0`,
a subspace `M` with `M J = J M = 0` and `M M ⊆ J`, once every quadratic algorithm for the
restricted multiplication `M × M → A` has at least `dim A - dim J` products. -/
theorem two_mul_finrank_le_quad_of_submodule {A : Type*} [Ring A] [Algebra ℂ A]
    [Module.Finite ℂ A] (J M : Submodule ℂ A)
    (hJl : ∀ a z, z ∈ J → a * z ∈ J) (hJr : ∀ a z, z ∈ J → z * a ∈ J)
    (hJJ : ∀ z ∈ J, ∀ z' ∈ J, z * z' = 0) (hMJ : ∀ x ∈ M, ∀ z ∈ J, x * z = 0)
    (hJM : ∀ z ∈ J, ∀ x ∈ M, z * x = 0) (hMM : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ J)
    (hR : ∀ r', QuadraticAlgorithmWithin ((LinearMap.mul ℂ A).compl₁₂ M.subtype M.subtype) r' →
      finrank ℂ A ≤ finrank ℂ J + r')
    (r : ℕ) (hr : QuadraticAlgorithmWithin (LinearMap.mul ℂ A) r) : 2 * finrank ℂ A ≤ r := by
  let I : Ideal A :=
    { carrier := J
      add_mem' := J.add_mem
      zero_mem' := J.zero_mem
      smul_mem' := fun a z hz => hJl a z hz }
  have : I.IsTwoSided := ⟨fun b ha => hJr b _ ha⟩
  have hIJ : I.restrictScalars ℂ = J := Submodule.ext fun z => Iff.rfl
  have hd : finrank ℂ (A ⧸ I) + finrank ℂ (I.restrictScalars ℂ) = finrank ℂ A :=
    (I.restrictScalars ℂ).finrank_quotient_add_finrank
  have hJ' : finrank ℂ (I.restrictScalars ℂ) = finrank ℂ J := by rw [hIJ]
  have hnil : IsNilpotent I := by
    refine ⟨2, le_bot_iff.mp ?_⟩
    change I ^ (0 + 1 + 1) ≤ ⊥
    rw [Submodule.pow_succ, Submodule.pow_succ, Submodule.pow_zero]
    refine Ideal.mul_le.mpr fun a ha b hb => ?_
    rw [Ideal.mem_bot]
    exact hJJ a (Ideal.mul_le_right ha) b hb
  obtain ⟨r', hr', hle⟩ := quad_mul_mem I hnil ⊥
    (fun z hz => by rw [Submodule.mem_bot] at hz; rw [hz]; exact I.zero_mem) M
    (fun z hz z' hz' => by rw [hJJ z hz z' hz']; exact Submodule.zero_mem _)
    (fun x hx z hz => by rw [hMJ x hx z hz]; exact Submodule.zero_mem _)
    (fun z hz x hx => by rw [hJM z hz x hx]; exact Submodule.zero_mem _) hMM
    LinearMap.id (fun z hz => by rw [Submodule.mem_bot] at hz; rw [hz, map_zero]) hr
  have h := hR r' (by obtain ⟨u, v, c, hc⟩ := hr'; exact ⟨u, v, c, hc⟩)
  omega

/-- `minor_le_card` for an identity minor of size one. -/
theorem minor1_le_card {M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] [AddCommGroup P] [Module ℂ P] {f : M →ₗ[ℂ] N →ₗ[ℂ] P} {r : ℕ}
    {u v : Fin r → (M × N) →ₗ[ℂ] ℂ} {c : Fin r → P}
    (hc : ∀ x y, f x y = ∑ t, (u t (x, y) * v t (x, y)) • c t) (χ : P →ₗ[ℂ] ℂ) (a₀ : M) (b₀ : N)
    (h00 : χ (f a₀ b₀) = 1) : 1 ≤ (Finset.univ.filter fun t => χ (c t) ≠ 0).card :=
  minor_le_card hc χ ![a₀] ![b₀] (by intro i j; fin_cases i; fin_cases j; simpa using h00)

/-- `minor_le_card` for an identity minor of size two. -/
theorem minor2_le_card {M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] [AddCommGroup P] [Module ℂ P] {f : M →ₗ[ℂ] N →ₗ[ℂ] P} {r : ℕ}
    {u v : Fin r → (M × N) →ₗ[ℂ] ℂ} {c : Fin r → P}
    (hc : ∀ x y, f x y = ∑ t, (u t (x, y) * v t (x, y)) • c t) (χ : P →ₗ[ℂ] ℂ) (a₀ a₁ : M)
    (b₀ b₁ : N) (h00 : χ (f a₀ b₀) = 1) (h01 : χ (f a₀ b₁) = 0) (h10 : χ (f a₁ b₀) = 0)
    (h11 : χ (f a₁ b₁) = 1) : 2 ≤ (Finset.univ.filter fun t => χ (c t) ≠ 0).card :=
  minor_le_card hc χ ![a₀, a₁] ![b₀, b₁] (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11])

/-- `minor_le_card` for an identity minor of size three. -/
theorem minor3_le_card {M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] [AddCommGroup P] [Module ℂ P] {f : M →ₗ[ℂ] N →ₗ[ℂ] P} {r : ℕ}
    {u v : Fin r → (M × N) →ₗ[ℂ] ℂ} {c : Fin r → P}
    (hc : ∀ x y, f x y = ∑ t, (u t (x, y) * v t (x, y)) • c t) (χ : P →ₗ[ℂ] ℂ) (a₀ a₁ a₂ : M)
    (b₀ b₁ b₂ : N) (h00 : χ (f a₀ b₀) = 1) (h01 : χ (f a₀ b₁) = 0) (h02 : χ (f a₀ b₂) = 0)
    (h10 : χ (f a₁ b₀) = 0) (h11 : χ (f a₁ b₁) = 1) (h12 : χ (f a₁ b₂) = 0)
    (h20 : χ (f a₂ b₀) = 0) (h21 : χ (f a₂ b₁) = 0) (h22 : χ (f a₂ b₂) = 1) :
    3 ≤ (Finset.univ.filter fun t => χ (c t) ≠ 0).card :=
  minor_le_card hc χ ![a₀, a₁, a₂] ![b₀, b₁, b₂] (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h02, h10, h11, h12, h20, h21, h22])

/-- If `f` is concise and a quadratic algorithm for `f` has at most `(dim M + dim N) / 2`
products, its factors are linearly independent, so every member `χ ∘ f` with `χ (c t) ≠ 0` for
all products is nondegenerate on the left. -/
theorem nondeg_of_all_ne {M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] [AddCommGroup P] [Module ℂ P] [Module.Finite ℂ M] [Module.Finite ℂ N]
    {f : M →ₗ[ℂ] N →ₗ[ℂ] P} {r : ℕ} {u v : Fin r → (M × N) →ₗ[ℂ] ℂ} {c : Fin r → P}
    (hc : ∀ x y, f x y = ∑ t, (u t (x, y) * v t (x, y)) • c t)
    (hl : ∀ a, (∀ b, f a b = 0) → a = 0) (hr : ∀ b, (∀ a, f a b = 0) → b = 0)
    (hdim : 2 * r ≤ finrank ℂ M + finrank ℂ N) (χ : P →ₗ[ℂ] ℂ) (hχ : ∀ t, χ (c t) ≠ 0)
    (a : M) (ha : ∀ b, χ (f a b) = 0) : a = 0 := by
  classical
  have hpol := polar_of_quadraticAlgorithm hc
  have hker : ∀ z : M × N, (∀ i ∈ (Finset.univ : Finset (Fin r ⊕ Fin r)),
      Sum.elim u v i z = 0) → z = 0 := by
    intro z hz
    have hz0 (z' : M × N) : f z.1 z'.2 + f z'.1 z.2 = 0 := by
      rw [hpol]
      refine Finset.sum_eq_zero fun t _ => ?_
      have h1 := hz (Sum.inl t) (Finset.mem_univ _)
      have h2 := hz (Sum.inr t) (Finset.mem_univ _)
      simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
      rw [h1, h2, zero_mul, mul_zero, add_zero, zero_smul]
    refine Prod.ext (hl _ fun b => ?_) (hr _ fun a' => ?_)
    · have h := hz0 (0, b)
      simpa using h
    · have h := hz0 (a', 0)
      simpa using h
  obtain ⟨s, -, hs, e, he⟩ := exists_eval_basis_in (Finset.univ : Finset (Fin r ⊕ Fin r))
    (Sum.elim u v) hker
  have hsu : s = Finset.univ := by
    apply Finset.eq_univ_of_card
    have h1 := Finset.card_le_univ s
    rw [Fintype.card_sum, Fintype.card_fin, hs, Module.finrank_prod] at *
    omega
  -- the coefficients of a vanishing combination of the factors vanish
  have hzero (g : Fin r ⊕ Fin r → ℂ) (hg : ∀ z, ∑ i, g i * Sum.elim u v i z = 0) (i : Fin r ⊕ Fin r) :
      g i = 0 := by
    have hi : i ∈ s := hsu ▸ Finset.mem_univ i
    let y : s → ℂ := fun j => if (j : Fin r ⊕ Fin r) = i then 1 else 0
    have h := hg (e.symm y)
    have hev (j : Fin r ⊕ Fin r) : Sum.elim u v j (e.symm y) = if j = i then 1 else 0 := by
      have hj : j ∈ s := hsu ▸ Finset.mem_univ j
      have := he (e.symm y) ⟨j, hj⟩
      rw [LinearEquiv.apply_symm_apply] at this
      rw [← this]
    simp only [hev, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h
  -- apply it to the polar form at `(a, 0)`
  have hpz (z' : M × N) : ∑ i, (Sum.elim (fun t => χ (c t) * v t (a, 0))
      (fun t => χ (c t) * u t (a, 0)) i) * Sum.elim u v i z' = 0 := by
    have h' : ∑ t, ((u t) (a, 0) * (v t) z' + (u t) z' * (v t) (a, 0)) * χ (c t) = 0 := by
      have h := congrArg χ (hpol (a, 0) z')
      dsimp only at h
      simp only [map_add, map_zero, LinearMap.zero_apply, ha, add_zero, map_sum, map_smul,
        smul_eq_mul] at h
      exact h.symm
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_add_distrib, ← h']
    exact Finset.sum_congr rfl fun t _ => by ring
  have huv (t : Fin r) : u t (a, 0) = 0 ∧ v t (a, 0) = 0 := by
    have h1 := hzero _ hpz (Sum.inl t)
    have h2 := hzero _ hpz (Sum.inr t)
    simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
    exact ⟨(mul_eq_zero.mp h2).resolve_left (hχ t), (mul_eq_zero.mp h1).resolve_left (hχ t)⟩
  have h0 := hker (a, 0) fun i _ => by
    cases i with
    | inl t => exact (huv t).1
    | inr t => exact (huv t).2
  exact congrArg Prod.fst h0

end QuadBlock

/-- Coordinates of a product with a basis vector. -/
theorem mul_basis_coord (j k : Fin 6) (z : B) :
    ((StructAlg.basis : Basis (Fin 6) ℂ B) j * z) k = ∑ l, (T0 j l k : ℂ) * z l := by
  rw [StructAlg.mul_apply, Finset.sum_eq_single j
    (fun a _ ha => by simp [StructAlg.basis_apply, Ne.symm ha]) (by simp)]
  exact Finset.sum_congr rfl fun l _ => by simp [StructAlg.basis_apply, cT]

/-- Coordinates of a product with a basis vector on the right. -/
theorem mul_basis_coord' (j k : Fin 6) (z : B) :
    (z * (StructAlg.basis : Basis (Fin 6) ℂ B) j) k = ∑ l, (T0 l j k : ℂ) * z l := by
  rw [StructAlg.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single j (fun a _ ha => by simp [StructAlg.basis_apply, Ne.symm ha]) (by simp)]
  simp [StructAlg.basis_apply, cT]

/-- A degree-one element that multiplies `x` and `z` to zero is zero. -/
theorem concise_V (a : B) (ha : a ∈ cs {0, 4, 5}) (h1 : a * (StructAlg.basis : Basis (Fin 6) ℂ B) 1 = 0)
    (h3 : a * (StructAlg.basis : Basis (Fin 6) ℂ B) 3 = 0) : a = 0 := by
  have q15 : (a * (StructAlg.basis : Basis (Fin 6) ℂ B) 1) 5 = 0 := by rw [h1]; rfl
  have q14 : (a * (StructAlg.basis : Basis (Fin 6) ℂ B) 1) 4 = 0 := by rw [h1]; rfl
  have q35 : (a * (StructAlg.basis : Basis (Fin 6) ℂ B) 3) 5 = 0 := by rw [h3]; rfl
  rw [mul_basis_coord'] at q15 q14 q35
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at q15 q14 q35
  norm_num [T0] at q15 q14 q35
  refine StructAlg.ext fun k => ?_
  fin_cases k <;> simp [ha 0 (by decide), ha 4 (by decide), ha 5 (by decide), q15, q14, q35]

/-- `x - s y` lies in the kernel of the member `yz* + s xz*` of the pencil. -/
theorem ker_V (s : ℂ) (b : B) (hb : b ∈ cs {0, 4, 5}) :
    (((StructAlg.basis : Basis (Fin 6) ℂ B) 3 - s • (StructAlg.basis : Basis (Fin 6) ℂ B) 2) * b) 4 + s * (((StructAlg.basis : Basis (Fin 6) ℂ B) 3 - s • (StructAlg.basis : Basis (Fin 6) ℂ B) 2) * b) 5 = 0 := by
  rw [sub_mul, smul_mul_assoc, StructAlg.sub_apply, StructAlg.sub_apply, StructAlg.smul_apply,
    StructAlg.smul_apply, mul_basis_coord, mul_basis_coord, mul_basis_coord, mul_basis_coord]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [T0, hb 0 (by decide), hb 4 (by decide), hb 5 (by decide)]

/-- Every quadratic algorithm for the multiplication of `ℂ[x]/I` has at least twice its dimension
many products: on `J = m²` and the degree-one part `M`, three products cannot compute the
multiplication `M × M → A`. Their factors would be linearly independent, so a member of the pencil
reached by all three products would be nondegenerate, but every member is degenerate; and a
nonzero member reached by at most one product contradicts its identity minor of size two. -/
theorem quad_ge2 : ∀ r, QuadraticAlgorithmWithin (LinearMap.mul ℂ Q) r → 12 ≤ r := by
  intro r hr
  obtain ⟨⟨e, he⟩, _⟩ := transfer
  have hfin : finrank ℂ B = 6 := by
    rw [Module.finrank_eq_card_basis (StructAlg.basis : Basis (Fin 6) ℂ B), Fintype.card_fin]
  have hJ := finrank_cs_ge {0, 1, 2, 3} (![4, 5] : Fin 2 → Fin 6) (by decide) (by decide)
  have hM := finrank_cs_ge {0, 4, 5} (![1, 2, 3] : Fin 3 → Fin 6) (by decide) (by decide)
  have hzero {S₁ S₂ : Finset (Fin 6)}
      (htab : ∀ i j k, i ∉ S₁ → j ∉ S₂ → k ∈ (Finset.univ : Finset (Fin 6)) → T0 i j k = 0)
      {a z : B} (ha : a ∈ cs S₁) (hz : z ∈ cs S₂) : a * z = 0 := by
    have h := mul_mem_cs htab ha hz
    exact StructAlg.ext fun k => h k (Finset.mem_univ k)
  have hbb (i j l : Fin 6) : ((StructAlg.basis : Basis (Fin 6) ℂ B) i * (StructAlg.basis : Basis (Fin 6) ℂ B) j) l = (T0 i j l : ℂ) :=
    StructAlg.basis_mul_basis_apply i j l
  have hcoord (l : Fin 6) (z : B) : (StructAlg.basis : Basis (Fin 6) ℂ B).coord l z = z l := by
    rw [Basis.coord_apply, StructAlg.basis_repr]
  let _ : CommRing B := BRing
  let _ : Algebra ℂ B := Algebra.ofModule smul_mul_assoc mul_smul_comm
  have hB : QuadraticAlgorithmWithin (LinearMap.mul ℂ B) r := by
    obtain ⟨u, v, c, hc⟩ := hr
    have h' := QuadraticAlgorithmWithin.of_kill hc (f' := LinearMap.mul ℂ B)
      (LinearMap.prodMap e.symm.toLinearMap e.symm.toLinearMap) e.toLinearMap
      (fun x y => by simp [he]) ∅ (by simp)
    simpa using h'
  have key := two_mul_finrank_le_quad_of_submodule (cs {0, 1, 2, 3}) (cs {0, 4, 5})
    (fun a z hz => mul_mem_cs (by decide) (mem_cs_empty a) hz)
    (fun a z hz => mul_mem_cs (by decide) hz (mem_cs_empty a))
    (fun z hz z' hz' => hzero (by decide) hz hz')
    (fun x hx z hz => hzero (by decide) hx hz)
    (fun z hz x hx => hzero (by decide) hz hx)
    (fun x hx y hy => mul_mem_cs (by decide) hx hy) ?_ r hB
  · rw [hfin] at key
    exact key
  intro r' hr'
  rw [hfin]
  suffices h4 : 4 ≤ r' by omega
  by_contra hlt
  obtain ⟨u, v, c, hc⟩ := hr'
  have hE (j : Fin 6) (hj : j ∉ ({0, 4, 5} : Finset (Fin 6))) : (StructAlg.basis : Basis (Fin 6) ℂ B) j ∈ cs {0, 4, 5} :=
    basis_mem_cs hj
  have hexp3 (χ : B →ₗ[ℂ] ℂ) (g : Fin 6 → Fin 6 → ℂ) (hg : ∀ i k, χ ((StructAlg.basis : Basis (Fin 6) ℂ B) i * (StructAlg.basis : Basis (Fin 6) ℂ B) k) = g i k)
      (s₀ s₁ s₂ t₀ t₁ t₂ : ℂ) (i₀ i₁ i₂ k₀ k₁ k₂ : Fin 6) :
      χ ((s₀ • (StructAlg.basis : Basis (Fin 6) ℂ B) i₀ + s₁ • (StructAlg.basis : Basis (Fin 6) ℂ B) i₁ + s₂ • (StructAlg.basis : Basis (Fin 6) ℂ B) i₂) *
        (t₀ • (StructAlg.basis : Basis (Fin 6) ℂ B) k₀ + t₁ • (StructAlg.basis : Basis (Fin 6) ℂ B) k₁ + t₂ • (StructAlg.basis : Basis (Fin 6) ℂ B) k₂)) =
      s₀ * t₀ * g i₀ k₀ + s₀ * t₁ * g i₀ k₁ + s₀ * t₂ * g i₀ k₂ +
      s₁ * t₀ * g i₁ k₀ + s₁ * t₁ * g i₁ k₁ + s₁ * t₂ * g i₁ k₂ +
      s₂ * t₀ * g i₂ k₀ + s₂ * t₁ * g i₂ k₁ + s₂ * t₂ * g i₂ k₂ := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul, smul_eq_mul, hg]
    ring
  have hg (p q : ℂ) (i k : Fin 6) : (p • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 4 + q • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 5) ((StructAlg.basis : Basis (Fin 6) ℂ B) i * (StructAlg.basis : Basis (Fin 6) ℂ B) k) =
      p * (T0 i k 4 : ℂ) + q * (T0 i k 5 : ℂ) := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hcoord, hcoord, hbb, hbb,
      smul_eq_mul, smul_eq_mul]
  have hval (p q : ℂ) (z : B) : (p • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 4 + q • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 5) z = p * z 4 + q * z 5 := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hcoord, hcoord,
      smul_eq_mul, smul_eq_mul]
  have h2p (p q : ℂ) (hp : p ≠ 0) :
      2 ≤ (Finset.univ.filter fun t => (p • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 4 + q • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 5) (c t) ≠ 0).card :=
    minor2_le_card hc (p • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 4 + q • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 5)
        (⟨(1 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 2, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 2 (by decide))) (Submodule.smul_mem _ _ (hE 2 (by decide)))) (Submodule.smul_mem _ _ (hE 2 (by decide)))⟩ : ↥(cs {0, 4, 5})) (⟨(1 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 1 (by decide))) (Submodule.smul_mem _ _ (hE 1 (by decide)))) (Submodule.smul_mem _ _ (hE 1 (by decide)))⟩ : ↥(cs {0, 4, 5})) (⟨(1 / p : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 1 (by decide))) (Submodule.smul_mem _ _ (hE 1 (by decide)))) (Submodule.smul_mem _ _ (hE 1 (by decide)))⟩ : ↥(cs {0, 4, 5})) (⟨(1 / p : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 2, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 2 (by decide))) (Submodule.smul_mem _ _ (hE 2 (by decide)))) (Submodule.smul_mem _ _ (hE 2 (by decide)))⟩ : ↥(cs {0, 4, 5}))
        (by show (p • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 4 + q • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 5) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 2) * ((1 / p : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1)) = 1; rw [hexp3 _ _ (hg _ _)]; norm_num [T0]; field_simp)
        (by show (p • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 4 + q • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 5) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 2) * ((1 / p : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 2)) = 0; rw [hexp3 _ _ (hg _ _)]; norm_num [T0])
        (by show (p • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 4 + q • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 5) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1) * ((1 / p : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1)) = 0; rw [hexp3 _ _ (hg _ _)]; norm_num [T0])
        (by show (p • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 4 + q • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 5) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1) * ((1 / p : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 2)) = 1; rw [hexp3 _ _ (hg _ _)]; norm_num [T0]; field_simp)
  have h2q (p q : ℂ) (hq : q ≠ 0) :
      2 ≤ (Finset.univ.filter fun t => (p • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 4 + q • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 5) (c t) ≠ 0).card :=
    minor2_le_card hc (p • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 4 + q • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 5)
        (⟨(1 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 3, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 3 (by decide))) (Submodule.smul_mem _ _ (hE 3 (by decide)))) (Submodule.smul_mem _ _ (hE 3 (by decide)))⟩ : ↥(cs {0, 4, 5})) (⟨(1 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 1 (by decide))) (Submodule.smul_mem _ _ (hE 1 (by decide)))) (Submodule.smul_mem _ _ (hE 1 (by decide)))⟩ : ↥(cs {0, 4, 5})) (⟨(1 / q : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 1 (by decide))) (Submodule.smul_mem _ _ (hE 1 (by decide)))) (Submodule.smul_mem _ _ (hE 1 (by decide)))⟩ : ↥(cs {0, 4, 5})) (⟨(1 / q : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 3, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 3 (by decide))) (Submodule.smul_mem _ _ (hE 3 (by decide)))) (Submodule.smul_mem _ _ (hE 3 (by decide)))⟩ : ↥(cs {0, 4, 5}))
        (by show (p • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 4 + q • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 5) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 3) * ((1 / q : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1)) = 1; rw [hexp3 _ _ (hg _ _)]; norm_num [T0]; field_simp)
        (by show (p • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 4 + q • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 5) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 3) * ((1 / q : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 3)) = 0; rw [hexp3 _ _ (hg _ _)]; norm_num [T0])
        (by show (p • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 4 + q • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 5) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1) * ((1 / q : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1)) = 0; rw [hexp3 _ _ (hg _ _)]; norm_num [T0])
        (by show (p • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 4 + q • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 5) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 1) * ((1 / q : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 3)) = 1; rw [hexp3 _ _ (hg _ _)]; norm_num [T0]; field_simp)
  have hcard2 (χ : B →ₗ[ℂ] ℂ) (t₁ t₂ : Fin r') (hne : t₁ ≠ t₂) (h₁ : χ (c t₁) = 0)
      (h₂ : χ (c t₂) = 0) : (Finset.univ.filter fun s => χ (c s) ≠ 0).card ≤ r' - 2 := by
    have hsub : (Finset.univ.filter fun s => χ (c s) ≠ 0) ⊆ (Finset.univ.erase t₁).erase t₂ := by
      intro s hs
      have hs' := (Finset.mem_filter.mp hs).2
      rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨fun h => hs' (h ▸ h₂), fun h => hs' (h ▸ h₁), Finset.mem_univ s⟩
    have h := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t₂⟩),
      Finset.card_erase_of_mem (Finset.mem_univ t₁), Finset.card_univ, Fintype.card_fin] at h
    omega
  by_cases hall : ∃ s : Fin 4, ∀ t, ((1 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 4 + (s.val : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 5) (c t) ≠ 0
  · obtain ⟨s, hs⟩ := hall
    have hl : ∀ a : ↥(cs {0, 4, 5}), (∀ b : ↥(cs {0, 4, 5}),
        ((LinearMap.mul ℂ B).compl₁₂ (cs {0, 4, 5}).subtype (cs {0, 4, 5}).subtype) a b = 0) →
        a = 0 := fun a h =>
      Submodule.coe_eq_zero.mp (concise_V a a.2 (h ⟨_, hE 1 (by decide)⟩) (h ⟨_, hE 3 (by decide)⟩))
    have hr0 : ∀ b : ↥(cs {0, 4, 5}), (∀ a : ↥(cs {0, 4, 5}),
        ((LinearMap.mul ℂ B).compl₁₂ (cs {0, 4, 5}).subtype (cs {0, 4, 5}).subtype) a b = 0) →
        b = 0 := fun b h =>
      Submodule.coe_eq_zero.mp (concise_V b b.2
        (by rw [mul_comm]; exact h ⟨_, hE 1 (by decide)⟩)
        (by rw [mul_comm]; exact h ⟨_, hE 3 (by decide)⟩))
    have hk := nondeg_of_all_ne hc hl hr0 (by omega) _ hs
      ⟨(StructAlg.basis : Basis (Fin 6) ℂ B) 3 - (s.val : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B) 2,
        Submodule.sub_mem _ (hE 3 (by decide)) (Submodule.smul_mem _ _ (hE 2 (by decide)))⟩
      (fun b => by
        rw [hval, one_mul]
        exact ker_V (s.val : ℂ) b b.2)
    have h3 := congrArg (fun z : ↥(cs {0, 4, 5}) => (z : B) 3) hk
    simp [StructAlg.basis_apply] at h3
  · rw [not_exists] at hall
    have hall' (s : Fin 4) : ∃ t, ((1 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 4 + (s.val : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 5) (c t) = 0 := by
      have h := hall s
      rw [not_forall] at h
      obtain ⟨t, ht⟩ := h
      exact ⟨t, not_not.mp ht⟩
    choose τ hτ using hall'
    obtain ⟨s₁, s₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt τ (by
      rw [Fintype.card_fin, Fintype.card_fin]; omega)
    have e₁ := hτ s₁
    have e₂ := hτ s₂
    rw [hval] at e₁ e₂
    rw [heq] at e₁
    have hs : (s₁.val : ℂ) - (s₂.val : ℂ) ≠ 0 := by
      rw [sub_ne_zero]
      exact fun h => hne (Fin.ext (Nat.cast_injective h))
    have z5 : c (τ s₂) 5 = 0 := by
      have h : ((s₁.val : ℂ) - (s₂.val : ℂ)) * c (τ s₂) 5 = 0 := by linear_combination e₁ - e₂
      exact (mul_eq_zero.mp h).resolve_left hs
    have z4 : c (τ s₂) 4 = 0 := by linear_combination e₂ - (s₂.val : ℂ) * z5
    by_cases hex : ∃ t₁, t₁ ≠ τ s₂ ∧ (c t₁ 4 ≠ 0 ∨ c t₁ 5 ≠ 0)
    · obtain ⟨t₁, hne₁, hnz⟩ := hex
      have h2 : 2 ≤ (Finset.univ.filter fun t =>
          ((c t₁ 5) • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 4 + (-c t₁ 4) • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 5) (c t) ≠ 0).card := by
        rcases hnz with h | h
        · exact h2q _ _ (neg_ne_zero.mpr h)
        · exact h2p _ _ h
      have h1 := hcard2 ((c t₁ 5) • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 4 + (-c t₁ 4) • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 5) t₁ (τ s₂) hne₁
        (by rw [hval]; ring) (by rw [hval, z4, z5]; ring)
      omega
    · have h2 := h2p 1 0 one_ne_zero
      have hempty : (Finset.univ.filter fun t => ((1 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 6) ℂ B).coord 5) (c t) ≠ 0) = ∅ := by
        refine Finset.filter_false_of_mem fun t _ => ?_
        rw [hval, not_not]
        by_cases ht : t = τ s₂
        · rw [ht, z4, z5]; ring
        · have h := not_exists.mp hex t
          rw [not_and, not_or, not_not, not_not] at h
          obtain ⟨h4', -⟩ := h ht
          rw [h4']; ring
      rw [hempty, Finset.card_empty] at h2
      omega
theorem main  :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.polynomialQuotientMultiplication 3 ℂ (Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2, MvPolynomial.X 2 ^ 2}))) = 12 := by
  show StraightLine.quadraticComplexity (bilinearPolynomials (LinearMap.mul ℂ Q)) = 12
  exact le_antisymm ((quadraticComplexity_bilinearPolynomials_le_bilinearRank _).trans rank_le)
    (le_quadraticComplexity_of_forall (LinearMap.mul ℂ Q) quad_ge2)

end FiniteDimensionalPolynomialQuotients.R003735