import Catalogue.TotalDegreeTruncatedPolynomialAlgebras
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.IntegerCertificate
import OpenTanuki.Border.Degeneration
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.Basic

/-! The algebra `ℂ[x_1, …, x_4]/𝔪^3` with `r = 4` and `d = 2` has border rank `15`, its
dimension. The first flattening contains the identity, from the products with `1`. The algebra of
functions on the `15` points `t v`, for the lattice points `v` with `|v| ≤ 2`, degenerates to it as
`t → 0`: evaluation at the points splits it into `15` products, and in the monomial basis
the weight `|α|` of each coordinate makes this a polynomial degeneration. -/

namespace TotalDegreeTruncatedPolynomialAlgebras.R004137
open OpenTanuki Catalogue Polynomial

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


/-- The lattice points `v` with `|v| ≤ 2`. -/
def points : List (List ℤ) := [[0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 2], [0, 0, 1, 1], [0, 0, 2, 0], [0, 1, 0, 1], [0, 1, 1, 0], [0, 2, 0, 0], [1, 0, 0, 1], [1, 0, 1, 0], [1, 1, 0, 0], [2, 0, 0, 0]]

/-- The value of the monomial of index `i` at the point of index `t`. -/
def evalMono (t : Fin 15) (i : Fin (totalDegreeMonomials 4 2).length) : ℤ :=
  ∏ l : Fin 4, ((points.getD t.val []).getD l.val 0) ^ ((totalDegreeMonomials 4 2)[i] l)

/-- `2` times the inverse of the matrix of values of the monomials at the points. -/
def dualTable : List (List ℤ) :=
  [[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-3, 4, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-3, 0, 4, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
    [-3, 0, 0, 4, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    [-3, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
    [1, -2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, -2, -2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, -2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    [2, -2, 0, -2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0],
    [2, 0, -2, -2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0],
    [1, 0, 0, -2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    [2, -2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
    [2, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
    [2, 0, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
    [1, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- `2` times the coefficients of the interpolation basis. -/
def dual (t : Fin 15) (o : Fin (totalDegreeMonomials 4 2).length) : ℤ :=
  (dualTable.getD o.val []).getD t.val 0

/-- The total degree of the monomial of index `i`. -/
def weight (i : Fin (totalDegreeMonomials 4 2).length) : ℕ :=
  ∑ l : Fin 4, (totalDegreeMonomials 4 2)[i] l

theorem tensor_cast : TotalDegreeTruncatedPolynomialAlgebras.tensor 4 2 ℂ =
    fun a b c => ((TotalDegreeTruncatedPolynomialAlgebras.tensor 4 2 ℤ a b c : ℤ) : ℂ) := by
  funext a b c
  simp only [TotalDegreeTruncatedPolynomialAlgebras.tensor]
  split_ifs <;> simp

theorem upper : borderRank (TotalDegreeTruncatedPolynomialAlgebras.tensor 4 2 ℂ) ≤ 15 := by
  rw [tensor_cast]
  exact borderRank_le_of_weighted ℂ _ evalMono evalMono dual 2 weight weight weight
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

theorem lower : 15 ≤ borderRank (TotalDegreeTruncatedPolynomialAlgebras.tensor 4 2 ℂ) := by
  rw [tensor_cast]
  have h := le_borderRank_of_int_first ℂ (TotalDegreeTruncatedPolynomialAlgebras.tensor 4 2 ℤ)
    (r := (totalDegreeMonomials 4 2).length) id
    (fun z => (⟨0, totalDegreeMonomials_length_pos 4 2⟩, z)) (fun x y => if x = y then 1 else 0) 1
    (by decide +kernel) (by norm_num)
  exact le_of_eq_of_le (by decide) h

theorem main  :
    OpenTanuki.bilinearBorderRank (Catalogue.totalDegreeTruncatedPolynomialMultiplication 4 2 ℂ) = 15 := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans ?_
  exact le_antisymm upper lower

end TotalDegreeTruncatedPolynomialAlgebras.R004137