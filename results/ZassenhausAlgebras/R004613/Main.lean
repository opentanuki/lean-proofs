import Catalogue.ZassenhausAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Data.Rat.Floor
import OpenTanuki.Border.Flattening
import OpenTanuki.Border.Transform
import Mathlib.FieldTheory.Finite.Basic

/-! The degree-one Koszul flattening of the bracket of `W(1; r)` restricted in the first factor to
`e_{-1}, e_0, e_1` is graded: the row `(a_u, e_β)` and the column `(a_i ∧ a_j, e_δ)` have the
weights `β - γ_u` and `δ - γ_i - γ_j`, where `γ = (-1, 0, 1)`, and the flattening preserves them.
In weight `w` its `3 × 3` block has determinant `4`, so the whole `3 q × 3 q` flattening is
invertible when `2 ≠ 0`, and the border rank, and so the tensor rank, is at least `3 q / 2`. -/

namespace ZassenhausAlgebras.R004613
open OpenTanuki Catalogue

/-- The weights `-1, 0, 1`. -/
def wt (K : Type*) [Field K] : Fin 3 → K := ![-1, 0, 1]

/-- The pairs `(0, 1)`, `(0, 2)`, `(1, 2)` of indices of the Koszul flattening. -/
def pr : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]

/-- The block of weight `w` of the Koszul flattening. -/
def Mk {K : Type*} [Field K] (w : K) (u P : Fin 3) : K :=
  (if u = (pr P).1 then w + wt K u - wt K (pr P).2 else 0) -
    (if u = (pr P).2 then w + wt K u - wt K (pr P).1 else 0)

/-- The cofactors of that block. -/
def cof {K : Type*} [Field K] (w : K) : Fin 3 → Fin 3 → K :=
  ![![(w - 1) * (w + 2), -(w + 1) ^ 2, (w + 1) * (w + 2)],
    ![(w - 2) * (w + 1), -((w - 1) * (w + 1)), (w - 1) * (w + 2)],
    ![(w - 2) * (w - 1), -(w - 1) ^ 2, (w - 2) * (w + 1)]]

/-- The block has determinant `4`. -/
theorem Mk_cof {K : Type*} [Field K] (w : K) (u u' : Fin 3) :
    ∑ P, Mk w u P * cof w u' P = if u = u' then 4 else 0 := by
  fin_cases u <;> fin_cases u' <;> simp [Fin.sum_univ_three, Mk, cof, pr, wt] <;> ring

theorem cond1 {K : Type*} [Field K] (a b w w' : K) : (w' + a + b = b + (w + a)) ↔ w' = w := by
  constructor <;> intro h <;> linear_combination h

theorem cond2 {K : Type*} [Field K] (a b w w' : K) : (w' + a + b = a + (w + b)) ↔ w' = w := by
  constructor <;> intro h <;> linear_combination h

section Koszul

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] {N : ℕ} (e : K ≃ Fin N) (F : Type)
  [Field F] [Algebra K F]

/-- The restriction of the first factor to `e_{-1}, e_0, e_1`. -/
noncomputable def T3 : Tensor 3 N N F :=
  Tensor.mapFirst (fun u x => if x = e (wt K u) then 1 else 0) (ZassenhausAlgebras.tensor e F)

omit [Fintype K] in
theorem T3_apply (u : Fin 3) (β δ : K) :
    T3 e F u (e β) (e δ) = if δ = wt K u + β then algebraMap K F (β - wt K u) else 0 := by
  simp only [T3, Tensor.mapFirst, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, ZassenhausAlgebras.tensor, Equiv.symm_apply_apply]

/-- The Koszul flattening with rows `(u, w)` and columns `(P, w')` read by weight. -/
noncomputable def KM : Matrix (Fin 3 × K) (Fin 3 × K) F := fun r c =>
  (T3 e F).koszulFirst (r.1, e (r.2 + wt K r.1))
    (pr c.1, e (c.2 + wt K (pr c.1).1 + wt K (pr c.1).2))

omit [Fintype K] in
theorem KM_apply (u : Fin 3) (w : K) (P : Fin 3) (w' : K) :
    KM e F (u, w) (P, w') = if w' = w then algebraMap K F (Mk w u P) else 0 := by
  have hlt : (pr P).1 < (pr P).2 := by fin_cases P <;> decide
  simp only [KM, Tensor.koszulFirst, ite_eq_left hlt, T3_apply, Mk]
  by_cases hi : u = (pr P).1
  · have hj : ¬ u = (pr P).2 := by rw [hi]; exact ne_of_lt hlt
    rw [ite_eq_left hi, ite_eq_right hj, ite_eq_left hi, ite_eq_right hj, hi]
    simp only [cond1]
    split_ifs <;> simp
  · by_cases hj : u = (pr P).2
    · rw [ite_eq_right hi, ite_eq_left hj, ite_eq_right hi, ite_eq_left hj, hj]
      simp only [cond2]
      split_ifs <;> simp
    · rw [ite_eq_right hi, ite_eq_right hj, ite_eq_right hi, ite_eq_right hj]
      simp

/-- The inverse of the Koszul flattening, block by block. -/
noncomputable def BM : Matrix (Fin 3 × K) (Fin 3 × K) F := fun c r =>
  if c.2 = r.2 then algebraMap K F (cof c.2 r.1 c.1 * 4⁻¹) else 0

theorem KM_mul_BM (h4 : (4 : K) ≠ 0) : KM e F * BM (K := K) F = 1 := by
  ext ⟨u, w⟩ ⟨u', w'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [KM_apply, BM, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Matrix.one_apply]
  by_cases hw : w = w'
  · subst hw
    simp only [↓reduceIte, ← map_mul, ← map_sum]
    rw [show ∑ P, Mk w u P * (cof w u' P * 4⁻¹) = (∑ P, Mk w u P * cof w u' P) * 4⁻¹ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun P _ => by ring, Mk_cof]
    by_cases hu : u = u' <;> simp [hu, h4]
  · simp [hw]

/-- The Koszul bound: `3 N ≤ 2 brank`. -/
theorem three_mul_le (h4 : (4 : K) ≠ 0) :
    3 * N ≤ 2 * borderRank (ZassenhausAlgebras.tensor e F) := by
  let eR : Fin (3 * N) ≃ Fin 3 × K :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) e.symm)
  have h := NaturalFlattening.koszulFirst.le_borderRank_of_mul_eq_one (T3 e F)
    (fun t => ((eR t).1, e ((eR t).2 + wt K (eR t).1)))
    (fun t => (pr (eR t).1, e ((eR t).2 + wt K (pr (eR t).1).1 + wt K (pr (eR t).1).2)))
    ((BM (K := K) F).submatrix eR eR) (by
      change (KM e F).submatrix eR eR * (BM (K := K) F).submatrix eR eR = 1
      rw [Matrix.submatrix_mul_equiv, KM_mul_BM e F h4, Matrix.submatrix_one_equiv])
  have h2 : borderRank (T3 e F) ≤ borderRank (ZassenhausAlgebras.tensor e F) :=
    borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapFirst _)
  have : (3 - 1 : ℕ) = 2 := rfl
  rw [this] at h
  omega

end Koszul

/-- A field with `p^r` elements, `p ≥ 5` prime, has `2 ≠ 0`. -/
theorem two_ne_zero_of_card {K : Type*} [Field K] (p r : ℕ) [hp : Fact p.Prime] (e : K ≃ Fin (p ^ r))
    (h_p : 5 ≤ p) : (2 : K) ≠ 0 := by
  intro h2
  have : Fintype K := Fintype.ofEquiv _ e.symm
  have hcard : Fintype.card K = p ^ r := by rw [Fintype.card_congr e, Fintype.card_fin]
  have : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by exact_mod_cast h2)
  obtain ⟨n, -, hn⟩ := FiniteField.card K 2
  rw [hcard] at hn
  have hdvd : 2 ∣ p ^ r := by
    rw [hn]
    exact dvd_pow_self 2 (PNat.ne_zero n)
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp (Nat.prime_two.dvd_of_dvd_pow hdvd)
  omega

theorem ceil_le_natCast {x : ℚ} {t : ℕ} (h : x ≤ (t : ℚ)) : ((⌈x⌉ : ℤ) : ℚ) ≤ ((t : ℕ) : ℚ) := by
  have : ⌈x⌉ ≤ (t : ℤ) := Int.ceil_le.mpr (by exact_mod_cast h)
  exact_mod_cast this

theorem main (p r : ℕ) [Fact p.Prime] {K : Type*} [Field K] [DecidableEq K] (e : K ≃ Fin (p ^ r)) (F : Type) [Field F] [Algebra K F] (h_p : 5 ≤ p) :
    ((⌈(((3 : ℚ) * ((p : ℚ) ^ r)) / (2 : ℚ))⌉ : ℤ) : ℚ) ≤ ((OpenTanuki.bilinearRank (Catalogue.zassenhausBracket p r e F) : ℕ) : ℚ) := by
  have h2 := two_ne_zero_of_card p r e h_p
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have : Fintype K := Fintype.ofEquiv _ e.symm
  have h := three_mul_le e F h4
  have hb : bilinearBorderRank (zassenhausBracket p r e F) =
      borderRank (ZassenhausAlgebras.tensor e F) := by
    rw [bilinearBorderRank_eq (ZassenhausAlgebras.basis p r e F) (ZassenhausAlgebras.basis p r e F)
      (ZassenhausAlgebras.basis p r e F)]
    exact congrArg borderRank (StructAlg.structureTensor_basis (T := ZassenhausAlgebras.tensor e F))
  have hr := bilinearBorderRank_le_bilinearRank (zassenhausBracket p r e F)
  rw [hb] at hr
  refine ceil_le_natCast ?_
  have h' : ((3 * p ^ r : ℕ) : ℚ) ≤ ((2 * borderRank (ZassenhausAlgebras.tensor e F) : ℕ) : ℚ) := by
    exact_mod_cast h
  have hr' : ((borderRank (ZassenhausAlgebras.tensor e F) : ℕ) : ℚ) ≤
      ((bilinearRank (zassenhausBracket p r e F) : ℕ) : ℚ) := by exact_mod_cast hr
  push_cast at h'
  linarith

end ZassenhausAlgebras.R004613