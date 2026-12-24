import OpenTanuki.RepresentationTheory.SphericalHarmonics
import OpenTanuki.FieldTheory.MultiquadraticFast

/-! Condon–Shortley Clebsch–Gordan coefficients by Racah's formula.

The coefficients are indexed by doubled spins `a = 2j₁`, `b = 2j₂`, `c = 2J` and by the exponents
`i = j₁ + m₁`, `j = j₂ + m₂`, `o = J + M` of the monomial bases of binary forms. Racah's formula
`⟨j₁ m₁; j₂ m₂ | J M⟩ = δ_(M, m₁+m₂) √R · S` has a rational square `R` and a rational alternating
sum `S`. The transvectant coefficient of two monomials expands by Pascal's rule into
`∑_z (-1)^z C(r, z) i^(r-z) (a-i)^z j^z (b-j)^(r-z)` with falling factorials, which is
`r! i! (a-i)! j! (b-j)!` times the Racah sum, `r = j₁ + j₂ - J`. Hence the Condon–Shortley tensor is
the transvectant tensor in the bases `x^(j+m) y^(j-m) / √((j+m)! (j-m)!)` up to a positive scalar,
and it is equivalent over `ℝ` to the rational Clebsch–Gordan tensor of SU(2). For integer spins it
is equivalent over `ℂ` to the rational Clebsch–Gordan tensor of SO(3), through the isomorphism of
the binary forms of degree `2l` with the harmonic polynomials of degree `l` as sl₂ modules. Both
are `CGNormalization`s: tensors equivalent to the rational ones over the field of the change of
basis, so with the same border rank and the same rank over that field. -/

namespace OpenTanuki.RepresentationTheory

open Module LieAlgebra.SpecialLinear LieAlgebra.Orthogonal
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section TransvectantSum

theorem mul_descFactorial_pred (a n : ℕ) : a * (a - 1).descFactorial n = a.descFactorial (n + 1) := by
  rcases a with _ | a
  · simp
  · rw [Nat.succ_descFactorial_succ, Nat.add_sub_cancel]

/-- The transvectant coefficient of two monomials as a sum over the antidiagonal:
`∑_(z+w=r) (-1)^z C(r, z) a^w α^z b^z β^w` with falling factorials. -/
theorem transvectantCoeff_eq_sum (r : ℕ) : ∀ a α b β : ℕ, transvectantCoeff r a α b β =
    ∑ zw ∈ Finset.antidiagonal r, (r.choose zw.1 : ℤ) * ((-1) ^ zw.1 *
      (a.descFactorial zw.2 * α.descFactorial zw.1 * b.descFactorial zw.1 *
        β.descFactorial zw.2 : ℕ)) := by
  induction r with
  | zero => intro a α b β; simp [transvectantCoeff]
  | succ r ih =>
    intro a α b β
    have key := Finset.sum_antidiagonal_choose_succ_mul (R := ℤ) (fun z w => (-1) ^ z *
      ((a.descFactorial w * α.descFactorial z * b.descFactorial z * β.descFactorial w : ℕ) : ℤ)) r
    rw [transvectantCoeff, ih, ih, key, sub_eq_add_neg, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun zw _ => ?_
      rw [← mul_descFactorial_pred a (zw.2), ← mul_descFactorial_pred β (zw.2)]
      push_cast
      ring
    · refine Finset.sum_congr rfl fun zw hzw => ?_
      rw [Finset.mem_antidiagonal] at hzw
      rw [Nat.choose_symm_of_eq_add hzw.symm, ← mul_descFactorial_pred α (zw.1),
        ← mul_descFactorial_pred b (zw.1)]
      push_cast
      ring

end TransvectantSum

namespace CondonShortley

/-- The alternating sum in Racah's formula,
`∑_z (-1)^z / (z! (r-z)! (a-i-z)! (j-z)! (i+z-r)! (b-j+z-r)!)` over the `z` for which all six
arguments are nonnegative, with `r = (a + b - c)/2`. -/
def racahSum (a b c i j : ℕ) : ℚ :=
  ∑ z ∈ Finset.range ((a + b - c) / 2 + 1),
    if z ≤ a - i ∧ z ≤ j ∧ (a + b - c) / 2 ≤ i + z ∧ (a + b - c) / 2 ≤ b - j + z then
      (-1) ^ z / ((z.factorial * ((a + b - c) / 2 - z).factorial * (a - i - z).factorial *
        (j - z).factorial * (i + z - (a + b - c) / 2).factorial *
        (b - j + z - (a + b - c) / 2).factorial : ℕ) : ℚ)
    else 0

/-- The factor `(c+1) ((c+a-b)/2)! ((c-a+b)/2)! ((a+b-c)/2)! / ((a+b+c)/2 + 1)!` of Racah's
formula that depends only on the spins. -/
def racahNorm (a b c : ℕ) : ℚ :=
  ((c + 1) * ((c + a - b) / 2).factorial * ((c + b - a) / 2).factorial *
      ((a + b - c) / 2).factorial : ℕ) / (((a + b + c) / 2 + 1).factorial : ℕ)

theorem racahNorm_pos (a b c : ℕ) : 0 < racahNorm a b c := by
  unfold racahNorm
  have := Nat.factorial_pos ((c + a - b) / 2)
  have := Nat.factorial_pos ((c + b - a) / 2)
  have := Nat.factorial_pos ((a + b - c) / 2)
  have := Nat.factorial_pos ((a + b + c) / 2 + 1)
  positivity

/-- The square of the factor in Racah's formula: `racahNorm a b c` times
`o! (c-o)! i! (a-i)! j! (b-j)!`. -/
def racahSq (a b c i j o : ℕ) : ℚ :=
  racahNorm a b c * ((o.factorial * (c - o).factorial * i.factorial * (a - i).factorial *
    j.factorial * (b - j).factorial : ℕ) : ℚ)

theorem racahSq_nonneg (a b c i j o : ℕ) : 0 ≤ racahSq a b c i j o := by
  unfold racahSq
  have := racahNorm_pos a b c
  positivity

/-- The transvectant coefficient is `r! i! (a-i)! j! (b-j)!` times the Racah sum. -/
theorem transvectantCoeff_eq_racahSum {a b r i j : ℕ} (hra : r ≤ a) (hrb : r ≤ b) (hj : j ≤ b) :
    (transvectantCoeff r i (a - i) j (b - j) : ℚ) =
      ((r.factorial * i.factorial * (a - i).factorial * j.factorial * (b - j).factorial : ℕ) : ℚ) *
        racahSum a b (a + b - 2 * r) i j := by
  have hr : (a + b - (a + b - 2 * r)) / 2 = r := by omega
  rw [transvectantCoeff_eq_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, racahSum, hr,
    Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  dsimp only
  rw [Finset.mem_range] at hz
  split_ifs with hc
  · obtain ⟨h1, h2, h3, h4⟩ := hc
    have e1 := Nat.choose_mul_factorial_mul_factorial (show z ≤ r by omega)
    have e2 := Nat.factorial_mul_descFactorial (show r - z ≤ i by omega)
    have e3 := Nat.factorial_mul_descFactorial (show z ≤ a - i by omega)
    have e4 := Nat.factorial_mul_descFactorial (show z ≤ j by omega)
    have e5 := Nat.factorial_mul_descFactorial (show r - z ≤ b - j by omega)
    rw [show i + z - r = i - (r - z) by omega, show b - j + z - r = b - j - (r - z) by omega]
    have hN : r.factorial * i.factorial * (a - i).factorial * j.factorial * (b - j).factorial =
        (r.choose z * (i.descFactorial (r - z) * (a - i).descFactorial z * j.descFactorial z *
          (b - j).descFactorial (r - z))) *
        (z.factorial * (r - z).factorial * (a - i - z).factorial * (j - z).factorial *
          (i - (r - z)).factorial * (b - j - (r - z)).factorial) := by
      rw [← e1, ← e2, ← e3, ← e4, ← e5]
      ring
    have hD : ((z.factorial * (r - z).factorial * (a - i - z).factorial * (j - z).factorial *
        (i - (r - z)).factorial * (b - j - (r - z)).factorial : ℕ) : ℚ) ≠ 0 := by
      positivity
    rw [hN, Nat.cast_mul (r.choose z * _)]
    field_simp
    push_cast
    ring
  · have h0 : i.descFactorial (r - z) * (a - i).descFactorial z * j.descFactorial z *
        (b - j).descFactorial (r - z) = 0 := by
      simp only [not_and_or, not_le] at hc
      rcases hc with h | h | h | h
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; ring
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; ring
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (show i < r - z by omega)]; ring
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (show b - j < r - z by omega)]; ring
    simp only [h0, Nat.cast_zero, mul_zero, Int.cast_zero]

/-- The Condon–Shortley Clebsch–Gordan coefficient `⟨j₁ m₁; j₂ m₂ | J M⟩` by Racah's formula
`√(racahSq) · racahSum`, for doubled spins `a = 2j₁`, `b = 2j₂`, `c = 2J` and indices
`i = j₁ + m₁`, `j = j₂ + m₂`, `o = J + M`; it is zero unless the spins are admissible and
`M = m₁ + m₂`. -/
noncomputable def coeff (a b c i j o : ℕ) : ℝ :=
  if SU2Rep.Admissible a b c ∧ o + (a + b - c) / 2 = i + j then
    Real.sqrt (racahSq a b c i j o) * racahSum a b c i j
  else 0

end CondonShortley

/-- The Condon–Shortley Clebsch–Gordan tensor of SU(2) for doubled spins `a, b, c`, in the bases
`|j, m⟩` ordered by `m = -j, …, j`. -/
noncomputable def condonShortley (a b c : ℕ) : Tensor (a + 1) (b + 1) (c + 1) ℝ :=
  fun i j o => CondonShortley.coeff a b c i j o

section Equivalence

variable {R : Type*} [Field R] {m n k : ℕ}

/-- Invertible diagonal changes of basis in the three modes give an equivalent tensor. -/
theorem equivalent_transform_diagonal (T : Tensor m n k R) {p : Fin m → R} {q : Fin n → R}
    {s : Fin k → R} (hp : ∀ i, p i ≠ 0) (hq : ∀ j, q j ≠ 0) (hs : ∀ o, s o ≠ 0) :
    Equivalent (T.transform (Matrix.diagonal p) (Matrix.diagonal q) (Matrix.diagonal s)) T := by
  refine ⟨⟨_, _, _, rfl⟩, ⟨Matrix.diagonal p⁻¹, Matrix.diagonal q⁻¹, Matrix.diagonal s⁻¹, ?_⟩⟩
  rw [Tensor.transform_transform, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  have e1 : (fun i => p⁻¹ i * p i) = fun _ => 1 := funext fun i => inv_mul_cancel₀ (hp i)
  have e2 : (fun j => q⁻¹ j * q j) = fun _ => 1 := funext fun j => inv_mul_cancel₀ (hq j)
  have e3 : (fun o => s⁻¹ o * s o) = fun _ => 1 := funext fun o => inv_mul_cancel₀ (hs o)
  rw [e1, e2, e3, Matrix.diagonal_one, Matrix.diagonal_one, Matrix.diagonal_one,
    Tensor.transform_one]

/-- A nonzero multiple of a tensor is equivalent to it. -/
theorem equivalent_smul (T : Tensor m n k R) {t : R} (ht : t ≠ 0) : Equivalent (t • T) T := by
  have h : t • T = T.transform (Matrix.diagonal fun _ => t) (Matrix.diagonal fun _ => 1)
      (Matrix.diagonal fun _ => 1) := by
    rw [SO3Rep.transform_diagonal]
    funext i j o
    simp
  rw [h]
  exact equivalent_transform_diagonal T (fun _ => ht) (fun _ => one_ne_zero) (fun _ => one_ne_zero)

/-- Equivalence is preserved by a ring homomorphism applied to the entries. -/
theorem _root_.OpenTanuki.Equivalent.map {S : Type*} [CommRing S] {m' n' k' : ℕ} {T' : Tensor m' n' k' R}
    {T : Tensor m n k R} (h : Equivalent T' T) (φ : R →+* S) :
    Equivalent (fun i j o => φ (T' i j o)) (fun i j o => φ (T i j o)) := by
  have key {m₁ n₁ k₁ m₂ n₂ k₂ : ℕ} {U' : Tensor m₁ n₁ k₁ R} {U : Tensor m₂ n₂ k₂ R}
      (hU : IsRestriction U' U) :
      IsRestriction (fun i j o => φ (U' i j o)) (fun i j o => φ (U i j o)) := by
    obtain ⟨P, Q, S', rfl⟩ := hU
    refine ⟨P.map φ, Q.map φ, S'.map φ, ?_⟩
    funext i j o
    simp only [Tensor.transform_apply, map_sum, map_mul, Matrix.map_apply]
  exact ⟨key h.1, key h.2⟩

end Equivalence

namespace CondonShortley

theorem sqrt_factorial_mul_pos (x y : ℕ) : 0 < Real.sqrt ((x.factorial * y.factorial : ℕ) : ℝ) :=
  Real.sqrt_pos.mpr (by have := Nat.factorial_pos x; have := Nat.factorial_pos y; positivity)

/-- The Condon–Shortley tensor is the transvectant tensor in the bases
`x^(j+m) y^(j-m) / √((j+m)! (j-m)!)`, times `√(racahNorm) / r!`. -/
theorem condonShortley_eq_transform {a b r : ℕ} (ha : r ≤ a) (hb : r ≤ b) :
    condonShortley a b (a + b - 2 * r) =
      (SO3Rep.castTensor ℝ (SU2Rep.su2Tensor r a b)).transform
        (Matrix.diagonal fun i => (Real.sqrt ((i.val.factorial * (a - i.val).factorial : ℕ) : ℝ))⁻¹)
        (Matrix.diagonal fun j => (Real.sqrt ((j.val.factorial * (b - j.val).factorial : ℕ) : ℝ))⁻¹)
        (Matrix.diagonal fun o => Real.sqrt (racahNorm a b (a + b - 2 * r)) / r.factorial *
          Real.sqrt ((o.val.factorial * (a + b - 2 * r - o.val).factorial : ℕ) : ℝ)) := by
  have hr : (a + b - (a + b - 2 * r)) / 2 = r := by omega
  have hadm : SU2Rep.Admissible a b (a + b - 2 * r) := ⟨r, le_min ha hb, rfl⟩
  rw [SO3Rep.transform_diagonal]
  funext i j o
  simp only [condonShortley, coeff, hr, SO3Rep.castTensor, SU2Rep.su2Tensor]
  by_cases h : o.val + r = i.val + j.val
  · simp only [hadm, h, and_self, ↓reduceIte]
    have hT := transvectantCoeff_eq_racahSum (i := i.val) ha hb (Nat.lt_succ_iff.mp j.isLt)
    have hFi := sqrt_factorial_mul_pos i.val (a - i.val)
    have hFj := sqrt_factorial_mul_pos j.val (b - j.val)
    have hFo := sqrt_factorial_mul_pos o.val (a + b - 2 * r - o.val)
    have hRn := racahNorm_pos a b (a + b - 2 * r)
    have hrf : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
    set Fi : ℝ := ((i.val.factorial * (a - i.val).factorial : ℕ) : ℝ) with hFi_def
    set Fj : ℝ := ((j.val.factorial * (b - j.val).factorial : ℕ) : ℝ) with hFj_def
    set Fo : ℝ := ((o.val.factorial * (a + b - 2 * r - o.val).factorial : ℕ) : ℝ) with hFo_def
    have hFi0 : 0 ≤ Fi := by positivity
    have hFj0 : 0 ≤ Fj := by positivity
    have hFo0 : 0 ≤ Fo := by positivity
    have hsq : Real.sqrt (racahSq a b (a + b - 2 * r) i j o : ℝ) =
        Real.sqrt (racahNorm a b (a + b - 2 * r)) * Real.sqrt Fo * Real.sqrt Fi * Real.sqrt Fj := by
      have e : (racahSq a b (a + b - 2 * r) i j o : ℝ) =
          (racahNorm a b (a + b - 2 * r) : ℝ) * Fo * Fi * Fj := by
        simp only [racahSq, Rat.cast_mul, Rat.cast_natCast, hFi_def, hFj_def, hFo_def]
        push_cast
        ring
      rw [e, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity)]
    have hS : (racahSum a b (a + b - 2 * r) i j : ℝ) =
        (transvectantCoeff r i (a - i) j (b - j) : ℝ) / (r.factorial * Fi * Fj) := by
      have h1 := congrArg (Rat.cast : ℚ → ℝ) hT
      simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at h1
      rw [h1, hFi_def, hFj_def]
      push_cast
      field_simp
    have eFi : Fi = Real.sqrt Fi * Real.sqrt Fi := (Real.mul_self_sqrt hFi0).symm
    have eFj : Fj = Real.sqrt Fj * Real.sqrt Fj := (Real.mul_self_sqrt hFj0).symm
    rw [hsq, hS, Rat.cast_intCast]
    rw [eFi, eFj]
    field_simp
    rw [Real.sqrt_sq hFi.le, Real.sqrt_sq hFj.le]
  · simp [h]

/-- The Condon–Shortley tensor of SU(2) is equivalent over `ℝ` to the rational Clebsch–Gordan
tensor of SU(2): they differ by invertible diagonal changes of basis and a nonzero scalar. -/
theorem condonShortley_equivalent {a b c : ℕ} (h : SU2Rep.Admissible a b c) :
    Equivalent (condonShortley a b c) (SO3Rep.castTensor ℝ (clebschGordanSU2 a b c)) := by
  obtain ⟨r, hr, rfl⟩ := h
  have ha : r ≤ a := le_trans hr (min_le_left _ _)
  have hb : r ≤ b := le_trans hr (min_le_right _ _)
  obtain ⟨t, ht0, ht⟩ := SU2Rep.clebschGordanSU2_eq_smul_su2Tensor r a b ha hb
  have hcast : SO3Rep.castTensor ℝ (clebschGordanSU2 a b (a + b - 2 * r)) =
      (t : ℝ) • SO3Rep.castTensor ℝ (SU2Rep.su2Tensor r a b) := by
    rw [ht]
    funext i j o
    simp [SO3Rep.castTensor]
  rw [hcast, condonShortley_eq_transform ha hb]
  refine (equivalent_transform_diagonal _ (fun i => ?_) (fun j => ?_) (fun o => ?_)).trans
    (equivalent_smul _ (Rat.cast_ne_zero.mpr ht0)).symm
  · exact inv_ne_zero (sqrt_factorial_mul_pos _ _).ne'
  · exact inv_ne_zero (sqrt_factorial_mul_pos _ _).ne'
  · refine mul_ne_zero (div_ne_zero (Real.sqrt_pos.mpr ?_).ne' ?_) (sqrt_factorial_mul_pos _ _).ne'
    · exact_mod_cast racahNorm_pos a b (a + b - 2 * r)
    · exact_mod_cast Nat.factorial_ne_zero r

theorem borderRank_castTensor {L : Type*} [Field L] [CharZero L] {m n k : ℕ}
    (T : Tensor m n k ℚ) : borderRank (SO3Rep.castTensor L T) = borderRank T := by
  have hmap := borderRank_map (L := L) T
  have hcast : (fun i j o => algebraMap ℚ L (T i j o)) = SO3Rep.castTensor L T := by
    funext i j o
    simp [SO3Rep.castTensor]
  rw [← hcast, hmap]

/-- The Condon–Shortley tensor of SU(2) has the border rank of the rational Clebsch–Gordan tensor
of SU(2). -/
theorem borderRank_condonShortley {a b c : ℕ} (h : SU2Rep.Admissible a b c) :
    borderRank (condonShortley a b c) = borderRank (clebschGordanSU2 a b c) := by
  rw [(condonShortley_equivalent h).borderRank_eq, borderRank_castTensor]

/-- The Condon–Shortley tensor of SU(2) has the rank over `ℝ` of the rational Clebsch–Gordan
tensor of SU(2) viewed over `ℝ`. -/
theorem tensorRank_condonShortley {a b c : ℕ} (h : SU2Rep.Admissible a b c) :
    tensorRank (condonShortley a b c) = tensorRank (SO3Rep.castTensor ℝ (clebschGordanSU2 a b c)) :=
  (condonShortley_equivalent h).tensorRank_eq

end CondonShortley

namespace SU2Rep

/-- A rational tensor of binary forms that is equivariant remains equivariant over every field of
characteristic zero. -/
theorem isEquivariantTensor_cast {K : Type*} [Field K] [CharZero K] {a b c : ℕ}
    {T : Tensor (a + 1) (b + 1) (c + 1) ℚ} (h : IsEquivariantTensor (K := ℚ) a b c T) :
    IsEquivariantTensor (K := K) a b c (SO3Rep.castTensor K T) := by
  have e (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
      (A.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → K) = A.map Int.cast := by
    rw [Matrix.map_map]
    congr 1
    funext x
    simp
  have h1 := h.1.map (K := K)
  have h2 := h.2.map (K := K)
  rw [e, e, e] at h1 h2
  exact ⟨h1, h2⟩

end SU2Rep

namespace SO3Rep

section BinaryForms

variable {K : Type*} [Field K] [CharZero K] (i : K) (hi : i * i = -1)

/-- The binary forms of degree `2l` and the harmonic polynomials of degree `l` are isomorphic sl₂
modules, both being the highest-weight module of highest weight `2l`, over a field of
characteristic zero containing a square root of minus one. -/
noncomputable def binaryFormsEquiv (l : ℕ) : SU2Rep K (2 * l) ≃ₗ⁅K, sl (Fin 2) K⁆ AsSl2 i hi l :=
  (SU2Rep.equivHighestWeight K (2 * l)).symm.trans (equivV i hi l)

include hi in
/-- The rational Clebsch–Gordan tensor of SU(2) for doubled spins `2l, 2m, 2k` and the rational
Clebsch–Gordan tensor of SO(3) are equivalent over every field of characteristic zero containing
a square root of minus one: both are the tensors of an equivariant map `V(2l) × V(2m) → V(2k)`
of sl₂ modules, unique up to a scalar, in two choices of bases. -/
theorem clebschGordanSU2_equivalent {l m k : ℕ} (hT : Triangle l m k) :
    Equivalent (castTensor K (clebschGordanSU2 (2 * l) (2 * m) (2 * k)))
      (castTensor K (clebschGordan l m k)) := by
  have hadm := (admissible_iff_triangle l m k).mpr hT
  let g := tensorBilin (SU2Rep.monomialBasis K (2 * l)) (SU2Rep.monomialBasis K (2 * m))
    (SU2Rep.monomialBasis K (2 * k)) (castTensor K (clebschGordanSU2 (2 * l) (2 * m) (2 * k)))
  have hg : IsLieEquivariant (sl (Fin 2) K) g :=
    (SU2Rep.isEquivariantTensor_iff_tensorBilin _).mp
      (SU2Rep.isEquivariantTensor_cast (SU2Rep.clebschGordanSU2_isEquivariant _ _ _))
  have hg0 : g ≠ 0 := fun h0 => castTensor_ne_zero
    ((SU2Rep.clebschGordanSU2_ne_zero_iff _ _ _).mpr hadm) ((SU2Rep.tensorBilin_eq_zero_iff _).mp h0)
  let Φl := binaryFormsEquiv i hi l
  let Φm := binaryFormsEquiv i hi m
  let Φk := binaryFormsEquiv i hi k
  let g' := ofAsSl2Bilin i hi ((g.compl₁₂ (Φl.symm : AsSl2 i hi l →ₗ[K] SU2Rep K (2 * l))
    (Φm.symm : AsSl2 i hi m →ₗ[K] SU2Rep K (2 * m))).compr₂
    (Φk : SU2Rep K (2 * k) →ₗ[K] AsSl2 i hi k))
  have hg' : IsLieEquivariant (so (Fin 3) K) g' :=
    isLieEquivariant_ofAsSl2Bilin i hi (hg.compEquiv Φl.symm Φm.symm Φk)
  have hg'0 : g' ≠ 0 := fun h0 => hg0 ((compEquiv_eq_zero_iff g Φl.symm Φm.symm Φk).mp h0)
  let G := tensorBilin (basis K l) (basis K m) (basis K k) (castTensor K (clebschGordan l m k))
  have hG : IsLieEquivariant (so (Fin 3) K) G :=
    (isEquivariantTensor_iff_tensorBilin _).mp
      (isEquivariantTensor_cast.mpr (clebschGordan_isEquivariant l m k))
  have hG0 : G ≠ 0 := fun h0 => castTensor_ne_zero ((clebschGordan_ne_zero_iff l m k).mpr hT)
    ((tensorBilin_eq_zero_iff _).mp h0)
  obtain ⟨t, ht⟩ := equivariant_eq_smul i hi hG hg' hg'0
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ht
    exact hG0 ht
  let g₁ : SO3Rep K l →ₗ[K] SU2Rep K (2 * l) :=
    (Φl.symm : AsSl2 i hi l →ₗ[K] SU2Rep K (2 * l)).comp (toAsSl2 i hi l).toLinearMap
  let g₂ : SO3Rep K m →ₗ[K] SU2Rep K (2 * m) :=
    (Φm.symm : AsSl2 i hi m →ₗ[K] SU2Rep K (2 * m)).comp (toAsSl2 i hi m).toLinearMap
  let h₃ : SU2Rep K (2 * k) →ₗ[K] SO3Rep K k :=
    (toAsSl2 i hi k).symm.toLinearMap.comp (Φk : SU2Rep K (2 * k) →ₗ[K] AsSl2 i hi k)
  let f₁ : SU2Rep K (2 * l) →ₗ[K] SO3Rep K l :=
    (toAsSl2 i hi l).symm.toLinearMap.comp (Φl : SU2Rep K (2 * l) →ₗ[K] AsSl2 i hi l)
  let f₂ : SU2Rep K (2 * m) →ₗ[K] SO3Rep K m :=
    (toAsSl2 i hi m).symm.toLinearMap.comp (Φm : SU2Rep K (2 * m) →ₗ[K] AsSl2 i hi m)
  let e₃ : SO3Rep K k →ₗ[K] SU2Rep K (2 * k) :=
    (Φk.symm : AsSl2 i hi k →ₗ[K] SU2Rep K (2 * k)).comp (toAsSl2 i hi k).toLinearMap
  have hB : Equivalent (bilinearTensor (basis K l) (basis K m) (basis K k) g')
      (bilinearTensor (SU2Rep.monomialBasis K (2 * l)) (SU2Rep.monomialBasis K (2 * m))
        (SU2Rep.monomialBasis K (2 * k)) g) := by
    refine ⟨⟨_, _, _, bilinearTensor_comp _ _ _ _ _ _ g g' g₁ g₂ h₃ fun x y => rfl⟩,
      ⟨_, _, _, bilinearTensor_comp _ _ _ _ _ _ g' g f₁ f₂ e₃ fun x y => ?_⟩⟩
    change g x y = Φk.symm (Φk (g (Φl.symm (Φl x)) (Φm.symm (Φm y))))
    simp only [LieModuleEquiv.symm_apply_apply]
  have hCG : castTensor K (clebschGordan l m k) =
      t • bilinearTensor (basis K l) (basis K m) (basis K k) g' := by
    rw [← bilinearTensor_tensorBilin (basis K l) (basis K m) (basis K k)
      (castTensor K (clebschGordan l m k))]
    change bilinearTensor _ _ _ G = _
    rw [ht]
    funext a b o
    simp [bilinearTensor]
  have hSU : castTensor K (clebschGordanSU2 (2 * l) (2 * m) (2 * k)) =
      bilinearTensor (SU2Rep.monomialBasis K (2 * l)) (SU2Rep.monomialBasis K (2 * m))
        (SU2Rep.monomialBasis K (2 * k)) g :=
    (bilinearTensor_tensorBilin _ _ _ _).symm
  rw [hCG, hSU]
  exact (hB.symm.trans (equivalent_smul _ ht0).symm)

end BinaryForms

end SO3Rep

namespace CondonShortley

/-- The Condon–Shortley Clebsch–Gordan tensor of SO(3) for integer spins `l, m, k`: the SU(2)
tensor for doubled spins `2l, 2m, 2k`, in the bases `|l, m⟩` ordered by `m = -l, …, l`. -/
noncomputable def condonShortleySO3 (l m k : ℕ) : Tensor (2 * l + 1) (2 * m + 1) (2 * k + 1) ℝ :=
  condonShortley (2 * l) (2 * m) (2 * k)

/-- The Condon–Shortley tensor of SO(3), viewed over `ℂ`, is equivalent over `ℂ` to the rational
Clebsch–Gordan tensor of SO(3). -/
theorem condonShortleySO3_equivalent {l m k : ℕ} (hT : SO3Rep.Triangle l m k) :
    Equivalent (fun i j o => (condonShortleySO3 l m k i j o : ℂ))
      (SO3Rep.castTensor ℂ (clebschGordan l m k)) := by
  have hadm := (SO3Rep.admissible_iff_triangle l m k).mpr hT
  have h1 := (condonShortley_equivalent hadm).map Complex.ofRealHom
  have hc : (fun i j o => Complex.ofRealHom (SO3Rep.castTensor ℝ
      (clebschGordanSU2 (2 * l) (2 * m) (2 * k)) i j o)) =
      SO3Rep.castTensor ℂ (clebschGordanSU2 (2 * l) (2 * m) (2 * k)) := by
    funext i j o
    simp [SO3Rep.castTensor]
  rw [hc] at h1
  exact h1.trans (SO3Rep.clebschGordanSU2_equivalent Complex.I Complex.I_mul_I hT)

/-- The Condon–Shortley tensor of SO(3) has the border rank of the rational Clebsch–Gordan tensor
of SO(3). -/
theorem borderRank_condonShortleySO3 {l m k : ℕ} (hT : SO3Rep.Triangle l m k) :
    borderRank (condonShortleySO3 l m k) = borderRank (clebschGordan l m k) := by
  have h := (condonShortleySO3_equivalent hT).borderRank_eq
  rw [borderRank_castTensor] at h
  rw [← h]
  have hmap := borderRank_map (L := ℂ) (condonShortleySO3 l m k)
  rw [← hmap]
  rfl

end CondonShortley

/-- A normalization of the Clebsch–Gordan tensor of SO(3) over a field `L` of characteristic zero:
a tensor of the same format that is equivalent over `L` to the rational Clebsch–Gordan tensor, so
that it has the same border rank and the same rank over `L`. -/
structure CGNormalization (L : Type*) [Field L] [CharZero L] (l m k : ℕ) where
  /-- The tensor in the bases of the normalization. -/
  tensor : Tensor (2 * l + 1) (2 * m + 1) (2 * k + 1) L
  /-- The tensor is equivalent over `L` to the rational Clebsch–Gordan tensor. -/
  equivalent : Equivalent tensor (SO3Rep.castTensor L (clebschGordan l m k))

namespace CGNormalization

variable {L : Type*} [Field L] [CharZero L] {l m k : ℕ}

/-- A normalization has the border rank of the rational Clebsch–Gordan tensor. -/
theorem borderRank_eq (N : CGNormalization L l m k) :
    borderRank N.tensor = borderRank (clebschGordan l m k) := by
  rw [N.equivalent.borderRank_eq, CondonShortley.borderRank_castTensor]

/-- A normalization has the rank over `L` of the rational Clebsch–Gordan tensor viewed over
`L`. -/
theorem tensorRank_eq (N : CGNormalization L l m k) :
    tensorRank N.tensor = tensorRank (SO3Rep.castTensor L (clebschGordan l m k)) :=
  N.equivalent.tensorRank_eq

/-- The Condon–Shortley normalization over `ℂ`, by Racah's formula in the bases `|l, m⟩`. -/
noncomputable def condonShortley (hT : SO3Rep.Triangle l m k) : CGNormalization ℂ l m k :=
  ⟨_, CondonShortley.condonShortleySO3_equivalent hT⟩

/-- The real normalization of equivariant networks over `ℝ`, in the orthonormal bases of scaled
solid harmonics, with unit Frobenius norm. -/
noncomputable def realOrthonormal (hT : SO3Rep.Triangle l m k) : CGNormalization ℝ l m k :=
  ⟨_, SO3Rep.realClebschGordan_equivalent hT⟩

end CGNormalization

namespace CondonShortley

open FieldTheory FieldTheory.MultiQuadFast

variable {n : ℕ} (p : Fin n → ℚ)

/-- The product `∏ p_t` of the radicands over the set bits `t < n` of a label. -/
def bitProduct (L : ℕ) : ℚ := ∏ t : Fin n, if L.testBit t then p t else 1

/-- The first label `L < 2ⁿ` for which `x / bitProduct p L` is the square of a rational, or zero. -/
def sqrtLabel (x : ℚ) : ℕ :=
  ((List.range (2 ^ n)).find? fun L =>
    Rat.sqrt (x / bitProduct p L) * Rat.sqrt (x / bitProduct p L) == x / bitProduct p L).getD 0

/-- The Condon–Shortley coefficient by Racah's formula as a list of sparse terms of the
multiquadratic field of the radicands `p`: the root `√(racahSq)` written as a rational multiple of
the square-free monomial `√p^L`, times the Racah sum. -/
def coeffTerms (a b c i j o : ℕ) : List (ℕ × ℚ) :=
  if SU2Rep.Admissible a b c ∧ o + (a + b - c) / 2 = i + j then
    [(sqrtLabel p (racahSq a b c i j o),
      Rat.sqrt (racahSq a b c i j o / bitProduct p (sqrtLabel p (racahSq a b c i j o))) *
        racahSum a b c i j)]
  else []

/-- The check that the sparse terms represent the root in Racah's formula: the label is below
`2ⁿ`, and `racahSq` is the product of the radicands at the label times the square of the
nonnegative rational part. -/
def checkTerms (a b c i j o : ℕ) : Bool :=
  let L := sqrtLabel p (racahSq a b c i j o)
  let s := Rat.sqrt (racahSq a b c i j o / bitProduct p L)
  decide (L < 2 ^ n) && decide (0 ≤ s) && (s * s * bitProduct p L == racahSq a b c i j o)

theorem realEmbedding_ofTerms_single (hp : ∀ t, 0 ≤ p t) {L : ℕ} (hL : L < 2 ^ n) (x : ℚ) :
    MultiQuadModel.realEmbedding p hp (ofTerms p [(L, x)]) =
      x * ∏ t : Fin n, if L.testBit t then Real.sqrt (p t) else 1 := by
  rw [ofTerms, List.map_singleton, List.sum_singleton, MultiQuadModel.realEmbedding,
    MultiQuadModel.evalRoots_apply, Finset.sum_eq_single ⟨L, hL⟩]
  · simp [MultiQuadFast.single, Rat.smul_def]
  · intro k _ hk
    have : k.val ≠ L := fun h => hk (Fin.ext h)
    have h0 : MultiQuadFast.single p (L, x) k = 0 := by simp [MultiQuadFast.single, this]
    rw [h0, zero_smul]
  · simp

theorem prod_sqrt_eq_sqrt_bitProduct (hp : ∀ t, 0 ≤ p t) (L : ℕ) :
    (∏ t : Fin n, if L.testBit t then Real.sqrt (p t) else 1) =
      Real.sqrt (bitProduct p L : ℝ) := by
  rw [bitProduct, Rat.cast_prod, Real.sqrt_prod _ fun t _ => by
    split_ifs <;> simp [hp t]]
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs <;> simp

/-- When the check succeeds, the sparse terms evaluate under the real embedding of the
multiquadratic field to the Condon–Shortley coefficient by Racah's formula. -/
theorem realEmbedding_coeffTerms (hp : ∀ t, 0 ≤ p t) {a b c i j o : ℕ}
    (h : checkTerms p a b c i j o = true) :
    MultiQuadModel.realEmbedding p hp (ofTerms p (coeffTerms p a b c i j o)) =
      coeff a b c i j o := by
  simp only [checkTerms, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hL, hs⟩, hsq⟩ := h
  unfold coeffTerms coeff
  set R := racahSq a b c i j o with hR
  set B := bitProduct p (sqrtLabel p R) with hBdef
  set s := Rat.sqrt (R / B) with hsdef
  split_ifs with hc
  · rw [realEmbedding_ofTerms_single p hp hL, prod_sqrt_eq_sqrt_bitProduct p hp]
    have hR' : (R : ℝ) = (s : ℝ) * s * B := by exact_mod_cast hsq.symm
    rw [hR', Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (by exact_mod_cast hs)]
    push_cast
    ring
  · simp [ofTerms]

end CondonShortley

end OpenTanuki.RepresentationTheory
