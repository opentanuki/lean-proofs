import Catalogue.TotalDegreeTruncatedPolynomialAlgebras
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Basic.Complex.Basic
import OpenTanuki.Border.Degeneration
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field

/-! Multiplication in `ℂ[x_1, …, x_r]/𝔪^2` has border rank `r + 1`. With weight `0` on the
monomial `1` and `1` on the variables, the `r + 1` products `(1 + x_s)(1 + x_s) x_s*` and
`1 · 1 · (1* - ∑ x_s*)` sum to a tensor that vanishes below the face of weight `0` and equals the
structure tensor on it, which gives the upper bound. The slice at the monomial `1` is the identity,
so the third flattening has full rank `r + 1`. -/

namespace TotalDegreeTruncatedPolynomialAlgebras.R003783
open OpenTanuki Catalogue Polynomial

theorem sum_of_mem : ∀ (r t : ℕ) (v : Fin r → ℕ), v ∈ vecsOfSum r t → ∑ l, v l = t := by
  intro r
  induction r with
  | zero =>
    intro t v hv
    simp only [vecsOfSum] at hv
    split_ifs at hv with h
    · simp [h]
    · simp at hv
  | succ r ih =>
    intro t v hv
    simp only [vecsOfSum, List.mem_flatMap, List.mem_range, List.mem_map] at hv
    obtain ⟨a, ha, w, hw, rfl⟩ := hv
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [ih _ w hw]
    omega

theorem vecsOfSum_zero : ∀ r, vecsOfSum r 0 = [0] := by
  intro r
  induction r with
  | zero => simp only [vecsOfSum, ite_true]; congr 1; funext i; exact i.elim0
  | succ r ih =>
    simp only [vecsOfSum, zero_add, List.range_one, List.flatMap_singleton, Nat.sub_self, ih,
      List.map_cons, List.map_nil]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem nodup_vecsOfSum : ∀ (r t : ℕ), (vecsOfSum r t).Nodup := by
  intro r
  induction r with
  | zero =>
    intro t
    simp only [vecsOfSum]
    split_ifs <;> simp
  | succ r ih =>
    intro t
    simp only [vecsOfSum]
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => (ih _).map (fun v w h => by simpa using congrArg Fin.tail h), ?_⟩
    refine (List.nodup_range).pairwise_of_forall_ne fun a _ b _ hab => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro v ⟨w, _, rfl⟩ ⟨w', _, h⟩
    have h0 := congrFun h 0
    simp only [Fin.cons_zero] at h0
    exact hab h0.symm

theorem length_vecsOfSum_one : ∀ r, (vecsOfSum r 1).length = r := by
  intro r
  induction r with
  | zero => simp [vecsOfSum]
  | succ r ih =>
    simp [vecsOfSum, List.range_succ, ih, vecsOfSum_zero]

theorem monomials_eq (r : ℕ) : totalDegreeMonomials r 1 = [0] ++ vecsOfSum r 1 := by
  simp [totalDegreeMonomials, List.range_succ, vecsOfSum_zero]

theorem length_monomials (r : ℕ) : (totalDegreeMonomials r 1).length = r + 1 := by
  rw [monomials_eq, List.length_append, length_vecsOfSum_one]
  simp [add_comm]

theorem nodup_monomials (r : ℕ) : (totalDegreeMonomials r 1).Nodup := by
  rw [monomials_eq, List.nodup_append]
  refine ⟨by simp, nodup_vecsOfSum r 1, ?_⟩
  intro a ha b hb hab
  simp only [List.mem_singleton] at ha
  have := sum_of_mem r 1 b hb
  subst ha hab
  simp at this

/-- The variable `t` in the field of rational functions over `F`. -/
noncomputable def tF (F : Type*) [Field F] : FractionRing F[X] := algebraMap F[X] _ X

theorem tF_ne_zero (F : Type*) [Field F] : tF F ≠ 0 := by
  intro h
  exact X_ne_zero (IsFractionRing.injective F[X] (FractionRing F[X]) (h.trans (map_zero _).symm))

theorem algebraMap_C_eq (F : Type*) [Field F] (c : F) :
    algebraMap F[X] (FractionRing F[X]) (Polynomial.C c) = algebraMap F (FractionRing F[X]) c := by
  rw [IsScalarTower.algebraMap_apply F F[X] (FractionRing F[X]), Polynomial.algebraMap_eq]

/-- A weighted degeneration. Let `M := ∑ t, A t ⊗ B t ⊗ C t` be an integer tensor of rank at most
`r`, and let `w₁, w₂, w₃` be weights on the three index sets such that `M` vanishes where
`w₁ i + w₂ j < w₃ o` and equals `D T` where `w₁ i + w₂ j = w₃ o`. If `T` vanishes off that face,
then `T` has border rank at most `r` over every field in which `D` is nonzero. -/
theorem borderRank_le_of_weighted {m n k r : ℕ} (F : Type*) [Field F] (T : Tensor m n k ℤ)
    (A : Fin r → Fin m → ℤ) (B : Fin r → Fin n → ℤ) (C : Fin r → Fin k → ℤ) (D : ℤ)
    (w₁ : Fin m → ℕ) (w₂ : Fin n → ℕ) (w₃ : Fin k → ℕ)
    (hlow : ∀ i j o, w₁ i + w₂ j < w₃ o → ∑ t, A t i * B t j * C t o = 0)
    (heq : ∀ i j o, w₁ i + w₂ j = w₃ o → ∑ t, A t i * B t j * C t o = D * T i j o)
    (hT : ∀ i j o, w₁ i + w₂ j ≠ w₃ o → T i j o = 0) (hD : (D : F) ≠ 0) :
    borderRank (fun i j o => (T i j o : F)) ≤ r := by
  classical
  have hτ := tF_ne_zero F
  let M : Tensor m n k ℤ := fun i j o => ∑ t, A t i * B t j * C t o
  let Q : Tensor m n k F[X] := fun i j o =>
    if w₃ o ≤ w₁ i + w₂ j then Polynomial.C ((M i j o : F) / D) * X ^ (w₁ i + w₂ j - w₃ o) else 0
  refine HasPolynomialDegeneration.borderRank_le ⟨Q, fun i j o => ?_, ⟨?_⟩⟩
  · simp only [Q]
    split_ifs with h
    · rw [eval_mul, eval_C, eval_pow, eval_X]
      rcases Nat.lt_or_eq_of_le h with h' | h'
      · rw [zero_pow (by omega), mul_zero, hT i j o (by omega), Int.cast_zero]
      · rw [h', Nat.sub_self, pow_zero, mul_one, show M i j o = D * T i j o from heq i j o h'.symm,
          Int.cast_mul, mul_div_cancel_left₀ _ hD]
    · rw [eval_zero, hT i j o (by omega), Int.cast_zero]
  · exact
    { a := fun t i => (A t i : FractionRing F[X]) * tF F ^ w₁ i
      b := fun t j => (B t j : FractionRing F[X]) * tF F ^ w₂ j
      c := fun t o => (C t o : FractionRing F[X]) / D * (tF F ^ w₃ o)⁻¹
      coefficients := fun i j o => by
        have hsum : ∑ t, (A t i : FractionRing F[X]) * tF F ^ w₁ i *
            ((B t j : FractionRing F[X]) * tF F ^ w₂ j) *
            ((C t o : FractionRing F[X]) / D * (tF F ^ w₃ o)⁻¹) =
            ((M i j o : ℤ) : FractionRing F[X]) / D * (tF F ^ (w₁ i + w₂ j) * (tF F ^ w₃ o)⁻¹) := by
          simp only [M, Int.cast_sum, Int.cast_mul, Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [pow_add]
          ring
        rw [hsum]
        simp only [Q]
        split_ifs with h
        · rw [map_mul, map_pow, algebraMap_C_eq, map_div₀, map_intCast, map_intCast,
            ← pow_sub₀ _ hτ h]
          rfl
        · rw [show M i j o = 0 from hlow i j o (by omega), map_zero]
          simp }

/-- The index of the monomial `1`. -/
def z (r : ℕ) : Fin (totalDegreeMonomials r 1).length := ⟨0, by rw [length_monomials]; omega⟩

theorem get_z (r : ℕ) : (totalDegreeMonomials r 1)[((z r : Fin _) : ℕ)] = 0 := by
  simp [z, monomials_eq]

theorem sum_get (r : ℕ) (i : Fin (totalDegreeMonomials r 1).length) :
    ∑ l, (totalDegreeMonomials r 1)[(i : ℕ)] l = if i = z r then 0 else 1 := by
  split_ifs with h
  · subst h; simp [get_z]
  · have hi : 0 < (i : ℕ) := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · exact absurd (Fin.ext h0) h
      · exact h0
    apply sum_of_mem r 1
    have e : (totalDegreeMonomials r 1)[(i : ℕ)] = ([0] ++ vecsOfSum r 1)[(i : ℕ)]'(by
        rw [← monomials_eq]; exact i.isLt) := by simp [monomials_eq]
    rw [e, List.getElem_append_right (by simp; omega)]
    exact List.getElem_mem _

theorem get_inj (r : ℕ) (i j : Fin (totalDegreeMonomials r 1).length) :
    (totalDegreeMonomials r 1)[(i : ℕ)] = (totalDegreeMonomials r 1)[(j : ℕ)] ↔ i = j := by
  constructor
  · intro h
    exact Fin.ext ((nodup_monomials r).getElem_inj_iff.mp h)
  · rintro rfl; rfl

theorem tensor_val (r : ℕ) (i j o : Fin (totalDegreeMonomials r 1).length) :
    TotalDegreeTruncatedPolynomialAlgebras.tensor r 1 ℤ i j o =
      if i = z r then (if j = o then 1 else 0) else if j = z r then (if i = o then 1 else 0) else 0 := by
  simp only [TotalDegreeTruncatedPolynomialAlgebras.tensor, Fin.getElem_fin]
  by_cases hi : i = z r
  · subst hi
    simp only [get_z, zero_add, get_inj, ite_true]
  · by_cases hj : j = z r
    · subst hj
      simp only [get_z, add_zero, get_inj, hi, ite_false, ite_true]
    · simp only [hi, hj, ite_false]
      split_ifs with h
      · have h1 := congrArg (fun v => ∑ l, v l) h
        simp only [Pi.add_apply, Finset.sum_add_distrib, sum_get, hi, hj, ite_false] at h1
        split_ifs at h1
        omega
      · rfl

theorem tensor_cast (r : ℕ) : TotalDegreeTruncatedPolynomialAlgebras.tensor r 1 ℂ =
    fun i j o => ((TotalDegreeTruncatedPolynomialAlgebras.tensor r 1 ℤ i j o : ℤ) : ℂ) := by
  funext i j o
  simp only [TotalDegreeTruncatedPolynomialAlgebras.tensor]
  split_ifs <;> simp

/-- The weight `0` of the monomial `1` and `1` of the variables. -/
def w (r : ℕ) (i : Fin (totalDegreeMonomials r 1).length) : ℕ := if i = z r then 0 else 1

/-- The products `(1 + x_s)(1 + x_s) x_s*` for the variables `x_s`, and `1 · 1 · (1* - ∑ x_s*)`. -/
def cA (r : ℕ) (t i : Fin (totalDegreeMonomials r 1).length) : ℤ :=
  if t = z r then (if i = z r then 1 else 0) else (if i = z r ∨ i = t then 1 else 0)

/-- The third factors of the products. -/
def cC (r : ℕ) (t o : Fin (totalDegreeMonomials r 1).length) : ℤ :=
  if t = z r then (if o = z r then 1 else -1) else (if o = t then 1 else 0)

theorem sum_eq (r : ℕ) (i j o : Fin (totalDegreeMonomials r 1).length) :
    ∑ t, cA r t i * cA r t j * cC r t o =
      (if o = z r then (if i = z r ∧ j = z r then 1 else 0) else
        (if (i = z r ∨ i = o) ∧ (j = z r ∨ j = o) then 1 else 0) -
          (if i = z r ∧ j = z r then 1 else 0)) := by
  have h : ∀ t, cA r t i * cA r t j * cC r t o =
      (if t = z r then (if i = z r ∧ j = z r then (if o = z r then 1 else -1) else 0) else 0) +
      (if t = o then (if o = z r then 0 else
        (if (i = z r ∨ i = o) ∧ (j = z r ∨ j = o) then 1 else 0)) else 0) := by
    intro t
    by_cases ht : t = z r
    · subst ht
      by_cases ho : o = z r
      · subst ho; simp [cA, cC]; split_ifs <;> simp_all
      · simp [cA, cC, ho, Ne.symm ho]; split_ifs <;> simp_all
    · by_cases hto : t = o
      · subst hto; simp [cA, cC, ht]; split_ifs <;> simp_all
      · simp [cA, cC, ht, hto, Ne.symm hto]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs <;> simp_all

theorem upper (r : ℕ) :
    borderRank (TotalDegreeTruncatedPolynomialAlgebras.tensor r 1 ℂ) ≤
      (totalDegreeMonomials r 1).length := by
  rw [tensor_cast]
  refine borderRank_le_of_weighted ℂ _ (cA r) (cA r) (cC r) 1 (w r) (w r) (w r) ?_ ?_ ?_ (by norm_num)
  · intro i j o h
    rw [sum_eq]
    simp only [w] at h
    split_ifs at h ⊢ <;> simp_all
  · intro i j o h
    rw [sum_eq, tensor_val]
    simp only [w] at h
    split_ifs at h ⊢ <;> simp_all
  · intro i j o h
    rw [tensor_val]
    simp only [w] at h
    split_ifs at h ⊢ <;> simp_all

theorem lower (r : ℕ) :
    (totalDegreeMonomials r 1).length ≤
      borderRank (TotalDegreeTruncatedPolynomialAlgebras.tensor r 1 ℂ) := by
  refine le_borderRank_of_selection_third _ (fun o => (z r, o)) fun o o' => ?_
  rw [tensor_cast]
  simp only [tensor_val, ite_true, eq_comm]
  split_ifs <;> simp

theorem main (r : ℕ) :
    OpenTanuki.bilinearBorderRank (Catalogue.totalDegreeTruncatedPolynomialMultiplication r 1 ℂ) =
      (r + 1) := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans ?_
  rw [← length_monomials r]
  exact le_antisymm (upper r) (lower r)

end TotalDegreeTruncatedPolynomialAlgebras.R003783