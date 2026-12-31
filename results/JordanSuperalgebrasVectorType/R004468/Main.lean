import Catalogue.JordanSuperalgebrasVectorType
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Border.Degeneration
import OpenTanuki.Border.BaseChange
import Mathlib.LinearAlgebra.Vandermonde

/-! Over every field `F`, multiplication in `J(Z, δ)`, with `Z := F[t]/(t^p)` and `δ := d/dt`, has
border rank at most `5p`. Write `x = a + b x₁` and `y = c + d x₁` with `a, b, c, d ∈ Z`. Then
`xy = (ac + δ(b) d - b δ(d)) + (ad + bc) x₁`, so the product needs five products in `Z`, each
composed with linear maps on the inputs and the output. Multiplication in `Z` has border rank
`p` over every field: over `K := F(t)` the nodes `t^l`, `l < p`, are distinct, and interpolation
with the weights `i`, `j`, `k` gives a polynomial degeneration of length `p`. Degenerations add and
survive linear maps on the three modes, and border rank does not change from `F` to `K`. -/

namespace JordanSuperalgebrasVectorType.R004468
open OpenTanuki Catalogue Polynomial Module

/-- The variable `t` in the field of rational functions over `F`. -/
noncomputable def tF (F : Type*) [Field F] : FractionRing F[X] := algebraMap F[X] _ X

theorem tF_ne_zero (F : Type*) [Field F] : tF F ≠ 0 := by
  intro h
  exact X_ne_zero (IsFractionRing.injective F[X] (FractionRing F[X]) (h.trans (map_zero _).symm))

theorem algebraMap_C_eq (F : Type*) [Field F] (c : F) :
    algebraMap F[X] (FractionRing F[X]) (Polynomial.C c) = algebraMap F (FractionRing F[X]) c := by
  rw [IsScalarTower.algebraMap_apply F F[X] (FractionRing F[X]), Polynomial.algebraMap_eq]

/-- A weighted degeneration. Let `M := ∑ t, A t ⊗ B t ⊗ C t` have rank at most `r`, and let
`w₁, w₂, w₃` be weights on the three index sets such that `M` vanishes where `w₁ i + w₂ j < w₃ o` and
equals `T` where `w₁ i + w₂ j = w₃ o`. If `T` vanishes off that face, then `T` has a polynomial
degeneration of length `r`. -/
theorem hasDeg_of_weighted {m n k r : ℕ} (F : Type*) [Field F] (T : Tensor m n k F)
    (A : Fin r → Fin m → F) (B : Fin r → Fin n → F) (C : Fin r → Fin k → F)
    (w₁ : Fin m → ℕ) (w₂ : Fin n → ℕ) (w₃ : Fin k → ℕ)
    (hlow : ∀ i j o, w₁ i + w₂ j < w₃ o → ∑ t, A t i * B t j * C t o = 0)
    (heq : ∀ i j o, w₁ i + w₂ j = w₃ o → ∑ t, A t i * B t j * C t o = T i j o)
    (hT : ∀ i j o, w₁ i + w₂ j ≠ w₃ o → T i j o = 0) :
    HasPolynomialDegeneration T r := by
  classical
  have hτ := tF_ne_zero F
  let M : Tensor m n k F := fun i j o => ∑ t, A t i * B t j * C t o
  let Q : Tensor m n k F[X] := fun i j o =>
    if w₃ o ≤ w₁ i + w₂ j then Polynomial.C (M i j o) * X ^ (w₁ i + w₂ j - w₃ o) else 0
  refine ⟨Q, fun i j o => ?_, ⟨?_⟩⟩
  · simp only [Q]
    split_ifs with h
    · rw [eval_mul, eval_C, eval_pow, eval_X]
      rcases Nat.lt_or_eq_of_le h with h' | h'
      · rw [zero_pow (by omega), mul_zero, hT i j o (by omega)]
      · rw [h', Nat.sub_self, pow_zero, mul_one]
        exact heq i j o h'.symm
    · rw [eval_zero, hT i j o (by omega)]
  · exact
    { a := fun t i => algebraMap F (FractionRing F[X]) (A t i) * tF F ^ w₁ i
      b := fun t j => algebraMap F (FractionRing F[X]) (B t j) * tF F ^ w₂ j
      c := fun t o => algebraMap F (FractionRing F[X]) (C t o) * (tF F ^ w₃ o)⁻¹
      coefficients := fun i j o => by
        have hsum : ∑ t, algebraMap F (FractionRing F[X]) (A t i) * tF F ^ w₁ i *
            (algebraMap F (FractionRing F[X]) (B t j) * tF F ^ w₂ j) *
            (algebraMap F (FractionRing F[X]) (C t o) * (tF F ^ w₃ o)⁻¹) =
            algebraMap F (FractionRing F[X]) (M i j o) *
              (tF F ^ (w₁ i + w₂ j) * (tF F ^ w₃ o)⁻¹) := by
          simp only [M, map_sum, map_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [pow_add]
          ring
        rw [hsum]
        simp only [Q]
        split_ifs with h
        · rw [map_mul, map_pow, algebraMap_C_eq, ← pow_sub₀ _ hτ h]
          rfl
        · rw [show M i j o = 0 from hlow i j o (by omega), map_zero]
          simp }

/-- Distinct nodes have an invertible Vandermonde matrix. -/
theorem vand_inv (F : Type*) [Field F] {N : ℕ} (v : Fin N → F) (hv : Function.Injective v) :
    ∃ Cv : Matrix (Fin N) (Fin N) F,
      ∀ e' e : Fin N, ∑ l, Cv e' l * v l ^ (e : ℕ) = if e' = e then 1 else 0 := by
  have hdet : IsUnit (Matrix.vandermonde v).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hv)
  refine ⟨(Matrix.vandermonde v)⁻¹, fun e' e => ?_⟩
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ hdet) e') e
  rw [Matrix.mul_apply] at h
  simpa [Matrix.vandermonde_apply, Matrix.one_apply] using h

/-- The powers `t^l`, `l < n`, are distinct in `F(t)`. -/
theorem tF_pow_injective (F : Type*) [Field F] (n : ℕ) :
    Function.Injective (fun l : Fin n => tF F ^ (l : ℕ)) := by
  intro a b h
  simp only [tF, ← map_pow] at h
  have h' := congrArg natDegree (IsFractionRing.injective F[X] (FractionRing F[X]) h)
  simp only [natDegree_X_pow] at h'
  exact Fin.ext h'

/-- The structure tensor of `F[x]/(x^n)` in the basis `1, x, …, x^(n-1)`. -/
def truncT (n : ℕ) (F : Type*) [Field F] : Tensor n n n F :=
  fun i j k => if (i : ℕ) + j = k then 1 else 0

/-- Over `K := F(t)`, multiplication in `K[x]/(x^n)` has a polynomial degeneration of length `n`. -/
theorem truncT_hasDeg (n : ℕ) (F : Type*) [Field F] :
    HasPolynomialDegeneration (truncT n (FractionRing F[X])) n := by
  let K := FractionRing F[X]
  obtain ⟨Cv, hCv⟩ := vand_inv K _ (tF_pow_injective F n)
  have key : ∀ (i j o : Fin n) (h : (i : ℕ) + j < n),
      ∑ l : Fin n, (tF F ^ (l : ℕ)) ^ (i : ℕ) * (tF F ^ (l : ℕ)) ^ (j : ℕ) * Cv o l =
        if o = ⟨(i : ℕ) + j, h⟩ then 1 else 0 := by
    intro i j o h
    rw [← hCv o ⟨(i : ℕ) + j, h⟩]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← pow_add, mul_comm]
  refine hasDeg_of_weighted K (truncT n K) (fun l i => (tF F ^ (l : ℕ)) ^ (i : ℕ))
    (fun l j => (tF F ^ (l : ℕ)) ^ (j : ℕ)) (fun l o => Cv o l) (fun i => (i : ℕ))
    (fun j => (j : ℕ)) (fun o => (o : ℕ)) ?_ ?_ ?_
  · intro i j o h
    have ho : ¬ o = ⟨(i : ℕ) + j, by omega⟩ := fun h' => by
      rw [Fin.ext_iff] at h'
      simp only at h'
      omega
    rw [key i j o (by omega)]
    simp only [ho, ↓reduceIte]
  · intro i j o h
    have ho : o = ⟨(i : ℕ) + j, by omega⟩ := Fin.ext h.symm
    rw [key i j o (by omega)]
    simp [ho, truncT]
  · intro i j o h
    simp [truncT, h]

section Closure

variable {L : Type*} [Field L] {m n k m' n' k' : ℕ}

theorem hpd_zero : HasPolynomialDegeneration (0 : Tensor m n k L) 0 :=
  HasPolynomialDegeneration.of_decomposition Decomposition.zero

/-- Degenerations add. -/
theorem hpd_add {T T' : Tensor m n k L} {r s : ℕ} (h : HasPolynomialDegeneration T r)
    (h' : HasPolynomialDegeneration T' s) : HasPolynomialDegeneration (T + T') (r + s) := by
  obtain ⟨Q, hQ, ⟨d⟩⟩ := h
  obtain ⟨Q', hQ', ⟨d'⟩⟩ := h'
  refine ⟨Q + Q', fun i j o => ?_, ⟨?_⟩⟩
  · simp [hQ, hQ']
  · have e : (fun i j o => algebraMap L[X] (FractionRing L[X]) ((Q + Q') i j o)) =
        (fun i j o => algebraMap L[X] (FractionRing L[X]) (Q i j o)) +
          (fun i j o => algebraMap L[X] (FractionRing L[X]) (Q' i j o)) := by
      funext i j o
      simp
    rw [e]
    exact d.append d'

/-- Degenerations survive linear maps on the three modes. -/
theorem hpd_transform {T : Tensor m n k L} {r : ℕ} (h : HasPolynomialDegeneration T r)
    (P : Matrix (Fin m') (Fin m) L) (Q : Matrix (Fin n') (Fin n) L)
    (S : Matrix (Fin k') (Fin k) L) : HasPolynomialDegeneration (T.transform P Q S) r := by
  obtain ⟨U, hU, ⟨d⟩⟩ := h
  refine ⟨U.transform (P.map Polynomial.C) (Q.map Polynomial.C) (S.map Polynomial.C),
    fun i j o => ?_, ⟨?_⟩⟩
  · simp [Tensor.transform_apply, Polynomial.eval_finsetSum, hU]
  · have e : (fun i j o => algebraMap L[X] (FractionRing L[X])
        (U.transform (P.map Polynomial.C) (Q.map Polynomial.C) (S.map Polynomial.C) i j o)) =
        Tensor.transform (fun i j o => algebraMap L[X] (FractionRing L[X]) (U i j o))
          (P.map fun x => algebraMap L[X] (FractionRing L[X]) (Polynomial.C x))
          (Q.map fun x => algebraMap L[X] (FractionRing L[X]) (Polynomial.C x))
          (S.map fun x => algebraMap L[X] (FractionRing L[X]) (Polynomial.C x)) := by
      funext i j o
      simp [Tensor.transform_apply, map_sum, map_mul]
    rw [e]
    exact d.transform _ _ _

/-- Degenerations add over finite sums. -/
theorem hpd_sum {ι : Type*} (s : Finset ι) (U : ι → Tensor m n k L) (r : ι → ℕ)
    (h : ∀ x ∈ s, HasPolynomialDegeneration (U x) (r x)) :
    HasPolynomialDegeneration (∑ x ∈ s, U x) (∑ x ∈ s, r x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hpd_zero : HasPolynomialDegeneration (0 : Tensor m n k L) 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hpd_add (h a (Finset.mem_insert_self a s))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

end Closure

section Blocks

variable {L : Type*} [Field L]

/-- The map from `F[t]/(t^p)` onto the block `β` of `nb` such blocks, scaled by `c`. -/
def selS (nb p : ℕ) (β : Fin nb) (c : L) : Matrix (Fin (nb * p)) (Fin p) L :=
  fun a l => if (finProdFinEquiv.symm a).1 = β ∧ (finProdFinEquiv.symm a).2 = l then c else 0

/-- The derivation `t^(l+1) ↦ (l + 1) t^l` on the block `β`. -/
def selD (L : Type*) [Field L] (nb p : ℕ) (β : Fin nb) : Matrix (Fin (nb * p)) (Fin p) L :=
  fun a l => if (finProdFinEquiv.symm a).1 = β ∧ ((finProdFinEquiv.symm a).2 : ℕ) = l + 1 then
    ((l : ℕ) : L) + 1 else 0

theorem sum_selS {nb p : ℕ} (β b : Fin nb) (c : L) (l : Fin p) (g : Fin p → L) :
    ∑ o, selS nb p β c (finProdFinEquiv (b, l)) o * g o = if b = β then c * g l else 0 := by
  by_cases h : b = β <;> simp [selS, h]

theorem sum_selD {nb p : ℕ} (β b : Fin nb) (i : Fin p) (g : Fin p → L) :
    ∑ o, selD L nb p β (finProdFinEquiv (b, i)) o * g o =
      if b = β then ∑ o : Fin p, (if (i : ℕ) = o + 1 then ((o : ℕ) : L) + 1 else 0) * g o
      else 0 := by
  by_cases h : b = β <;> simp [selD, h]

/-- Summing the derivation against the structure tensor gives `δ(t^i) t^j`. -/
theorem deriv_sum {p : ℕ} (i j l : Fin p) :
    ∑ o : Fin p, (if (i : ℕ) = o + 1 then ((o : ℕ) : L) + 1 else 0) *
      (if (o : ℕ) + j = l then (1 : L) else 0) = truncDerivMulCoeff L i j l := by
  unfold truncDerivMulCoeff
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · rw [Finset.sum_eq_zero fun o _ => by rw [ite_eq_right (by omega), zero_mul], h0]
    simp
  · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
    · simp only
      rw [ite_eq_left (by omega)]
      have hc : (((i : ℕ) - 1 : ℕ) : L) + 1 = ((i : ℕ) : L) := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel hpos]
      rw [hc]
      by_cases h : (i : ℕ) - 1 + j = l
      · rw [ite_eq_left h, ite_eq_left (by omega), mul_one]
      · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero]
    · intro o _ ho
      rw [ite_eq_right, zero_mul]
      intro h
      exact ho (Fin.ext (by simp only; omega))
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem blockM_apply {nb p : ℕ} (β β' β'' b b' b'' : Fin nb) (c : L) (i j l : Fin p) :
    (truncT p L).transform (selS nb p β 1) (selS nb p β' 1) (selS nb p β'' c)
      (finProdFinEquiv (b, i)) (finProdFinEquiv (b', j)) (finProdFinEquiv (b'', l)) =
      if b = β ∧ b' = β' ∧ b'' = β'' then c * truncMulCoeff L i j l else 0 := by
  simp only [Tensor.transform_apply, sum_selS]
  by_cases h1 : b = β <;> by_cases h2 : b' = β' <;> by_cases h3 : b'' = β'' <;>
    simp [h1, h2, h3, truncT, truncMulCoeff, eq_comm]

theorem blockDL_apply {nb p : ℕ} (β β' β'' b b' b'' : Fin nb) (c : L) (i j l : Fin p) :
    (truncT p L).transform (selD L nb p β) (selS nb p β' 1) (selS nb p β'' c)
      (finProdFinEquiv (b, i)) (finProdFinEquiv (b', j)) (finProdFinEquiv (b'', l)) =
      if b = β ∧ b' = β' ∧ b'' = β'' then c * truncDerivMulCoeff L i j l else 0 := by
  simp only [Tensor.transform_apply, sum_selS, sum_selD]
  by_cases h1 : b = β <;> by_cases h2 : b' = β' <;> by_cases h3 : b'' = β'' <;>
    simp only [h1, h2, h3, ite_true, ite_false, one_mul, mul_zero, Finset.sum_const_zero,
      and_true, and_false]
  rw [← deriv_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp only [truncT]
  ring

theorem blockDR_apply {nb p : ℕ} (β β' β'' b b' b'' : Fin nb) (c : L) (i j l : Fin p) :
    (truncT p L).transform (selS nb p β 1) (selD L nb p β') (selS nb p β'' c)
      (finProdFinEquiv (b, i)) (finProdFinEquiv (b', j)) (finProdFinEquiv (b'', l)) =
      if b = β ∧ b' = β' ∧ b'' = β'' then c * truncDerivMulCoeff L j i l else 0 := by
  simp only [Tensor.transform_apply, sum_selS, sum_selD]
  by_cases h1 : b = β <;> by_cases h2 : b' = β' <;> by_cases h3 : b'' = β'' <;>
    simp only [h1, h2, h3, ite_true, ite_false, one_mul, mul_zero, Finset.sum_const_zero,
      and_true, and_false]
  rw [← deriv_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp only [truncT, add_comm (o : ℕ)]
  ring

/-- `1` for a nonzero integer and `0` for zero. -/
def nz (z : ℤ) : ℕ := if z = 0 then 0 else 1

theorem hpd_part {nb p : ℕ} (F : Type*) [Field F]
    (P Q : Matrix (Fin (nb * p)) (Fin p) (FractionRing F[X])) (β : Fin nb) (z : ℤ) :
    HasPolynomialDegeneration
      ((truncT p (FractionRing F[X])).transform P Q (selS nb p β (z : FractionRing F[X])))
      (p * nz z) := by
  by_cases hz : z = 0
  · have e : (truncT p (FractionRing F[X])).transform P Q
        (selS nb p β (z : FractionRing F[X])) = 0 := by
      funext a a' a''
      simp [Tensor.transform_apply, selS, hz]
    rw [e, nz, ite_eq_left hz, mul_zero]
    exact hpd_zero
  · rw [nz, ite_eq_right hz, mul_one]
    exact hpd_transform (truncT_hasDeg p F) _ _ _

theorem map_truncMulCoeff {F K : Type*} [Field F] [Field K] [Algebra F K] (i j l : ℕ) :
    algebraMap F K (truncMulCoeff F i j l) = truncMulCoeff K i j l := by
  unfold truncMulCoeff
  split_ifs <;> simp

theorem map_truncDerivMulCoeff {F K : Type*} [Field F] [Field K] [Algebra F K] (i j l : ℕ) :
    algebraMap F K (truncDerivMulCoeff F i j l) = truncDerivMulCoeff K i j l := by
  unfold truncDerivMulCoeff
  split_ifs <;> simp

/-- A tensor on `nb` blocks of size `p` whose block entries are integer combinations of the
products `t^i t^j`, `δ(t^i) t^j` and `t^i δ(t^j)` in `F[t]/(t^p)` has border rank at most `p`
times the number of nonzero coefficients. -/
theorem blockBound {nb p : ℕ} (F : Type*) [Field F] (T : Tensor (nb * p) (nb * p) (nb * p) F)
    (A B C : Fin nb → Fin nb → Fin nb → ℤ)
    (hT : ∀ (b b' b'' : Fin nb) (i j l : Fin p),
      T (finProdFinEquiv (b, i)) (finProdFinEquiv (b', j)) (finProdFinEquiv (b'', l)) =
        (A b b' b'' : F) * truncMulCoeff F i j l + (B b b' b'' : F) * truncDerivMulCoeff F i j l +
          (C b b' b'' : F) * truncDerivMulCoeff F j i l) :
    borderRank T ≤
      p * ∑ b, ∑ b', ∑ b'', (nz (A b b' b'') + nz (B b b' b'') + nz (C b b' b'')) := by
  let K := FractionRing F[X]
  rw [← borderRank_map (L := K)]
  let U : Fin nb → Fin nb → Fin nb → Tensor (nb * p) (nb * p) (nb * p) K := fun b b' b'' =>
    (truncT p K).transform (selS nb p b 1) (selS nb p b' 1) (selS nb p b'' (A b b' b'' : K)) +
    (truncT p K).transform (selD K nb p b) (selS nb p b' 1) (selS nb p b'' (B b b' b'' : K)) +
    (truncT p K).transform (selS nb p b 1) (selD K nb p b') (selS nb p b'' (C b b' b'' : K))
  have hU : ∀ b b' b'', HasPolynomialDegeneration (U b b' b'')
      (p * (nz (A b b' b'') + nz (B b b' b'') + nz (C b b' b''))) := by
    intro b b' b''
    rw [mul_add, mul_add]
    exact hpd_add (hpd_add (hpd_part F _ _ _ _) (hpd_part F _ _ _ _)) (hpd_part F _ _ _ _)
  have hsum : HasPolynomialDegeneration (∑ b, ∑ b', ∑ b'', U b b' b'')
      (p * ∑ b, ∑ b', ∑ b'', (nz (A b b' b'') + nz (B b b' b'') + nz (C b b' b''))) := by
    simp only [Finset.mul_sum]
    exact hpd_sum _ _ _ fun b _ => hpd_sum _ _ _ fun b' _ => hpd_sum _ _ _ fun b'' _ =>
      hU b b' b''
  have e : (fun a a' a'' => algebraMap F K (T a a' a'')) = ∑ b, ∑ b', ∑ b'', U b b' b'' := by
    funext a a' a''
    obtain ⟨⟨b0, i⟩, rfl⟩ := finProdFinEquiv.surjective a
    obtain ⟨⟨b0', j⟩, rfl⟩ := finProdFinEquiv.surjective a'
    obtain ⟨⟨b0'', l⟩, rfl⟩ := finProdFinEquiv.surjective a''
    simp only [Finset.sum_apply, U, Pi.add_apply, blockM_apply, blockDL_apply, blockDR_apply]
    rw [hT, Fintype.sum_eq_single b0, Fintype.sum_eq_single b0', Fintype.sum_eq_single b0'']
    · simp [map_truncMulCoeff, map_truncDerivMulCoeff]
    all_goals
      intro x hx
      simp [Ne.symm hx]
  rw [e]
  exact hsum.borderRank_le

end Blocks

/-- The coefficients of `t^i t^j`, `δ(t^i) t^j`, and `t^i δ(t^j)` in the products of `J(Z, δ)`. -/
def jvA (s s' s'' : Fin 2) : ℤ :=
  if s = 0 ∧ s' = 0 then (if s'' = 0 then 1 else 0)
  else if s ≠ s' then (if s'' = 1 then 1 else 0)
  else 0

def jvB (s s' s'' : Fin 2) : ℤ :=
  if s = 0 ∧ s' = 0 then 0 else if s ≠ s' then 0 else if s'' = 0 then 1 else 0

def jvC (s s' s'' : Fin 2) : ℤ :=
  if s = 0 ∧ s' = 0 then 0 else if s ≠ s' then 0 else if s'' = 0 then -1 else 0

theorem jv_coeff (F : Type*) [Field F] (s s' s'' : Fin 2) (i j l : ℕ) :
    JordanSuperalgebrasVectorType.coeff F s s' s'' i j l =
      (jvA s s' s'' : F) * truncMulCoeff F i j l + (jvB s s' s'' : F) * truncDerivMulCoeff F i j l +
        (jvC s s' s'' : F) * truncDerivMulCoeff F j i l := by
  unfold JordanSuperalgebrasVectorType.coeff jvA jvB jvC
  split_ifs <;> push_cast <;> ring

theorem main (p : ℕ) (F : Type) [Field F] :
    OpenTanuki.bilinearBorderRank (Catalogue.vectorTypeJordanSuperalgebraMultiplication p F) ≤ (5 * p) := by
  rw [Catalogue.vectorTypeJordanSuperalgebraMultiplication, Phase1.bilinearBorderRank_structAlg]
  have h := blockBound F (JordanSuperalgebrasVectorType.tensor p F) jvA jvB jvC
    (fun b b' b'' i j l => by
      simp only [JordanSuperalgebrasVectorType.tensor, Equiv.symm_apply_apply]
      exact jv_coeff F _ _ _ _ _ _)
  have hc : (∑ b, ∑ b', ∑ b'', (nz (jvA b b' b'') + nz (jvB b b' b'') + nz (jvC b b' b''))) = 5 := by
    decide
  rw [hc] at h
  omega

end JordanSuperalgebrasVectorType.R004468