import Catalogue.SymplecticBlockLieAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Border.Degeneration
import OpenTanuki.Border.BaseChange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Nat.Choose.Lucas

/-! Over every field `F` of characteristic `p`, the bracket of `L(𝔽_p^{2m}, ω)` has border rank at
most `2m p^{2m}`. Let `A := F[𝔽_p^{2m}]` be the group algebra with basis `e_α`, and let `D_i` act by
`D_i e_α := α_i e_α`. Then `[x, y] = ∑_{i ≤ m} (D_i x · D_{m+i} y - D_{m+i} x · D_i y)` on the span
of the `e_α` with `α ≠ 0`, so the bracket is a sum of `2m` products in `A` composed with linear
maps. In characteristic `p`, the substitution `u_s = 1 + x_s` identifies `A` with
`O := F[x_1, …, x_{2m}]/(x_1^p, …, x_{2m}^p)`: the element `e_α` is `∏_s (1 + x_s)^{α_s}`, and
`(1 + x_s)^p = 1`, so the coefficients of a product are binomial sums that Lucas's theorem reduces
modulo `p`. Over `K := F(t)` the grid of points `(t^{l_1}, …, t^{l_{2m}})` with `l_s < p` gives a
polynomial degeneration of `O` of length `p^{2m}` with the total degree as weight. Degenerations
add and survive linear maps on the three modes, and border rank does not change from `F` to `K`. -/

namespace SymplecticBlockLieAlgebras.R004588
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

/-- A weighted degeneration whose rank-one terms are indexed by any finite type. -/
theorem hasDeg_of_weighted' {m n k : ℕ} {ι : Type*} [Fintype ι] (F : Type*) [Field F]
    (T : Tensor m n k F) (A : ι → Fin m → F) (B : ι → Fin n → F) (C : ι → Fin k → F)
    (w₁ : Fin m → ℕ) (w₂ : Fin n → ℕ) (w₃ : Fin k → ℕ)
    (hlow : ∀ i j o, w₁ i + w₂ j < w₃ o → ∑ t, A t i * B t j * C t o = 0)
    (heq : ∀ i j o, w₁ i + w₂ j = w₃ o → ∑ t, A t i * B t j * C t o = T i j o)
    (hT : ∀ i j o, w₁ i + w₂ j ≠ w₃ o → T i j o = 0) :
    HasPolynomialDegeneration T (Fintype.card ι) := by
  let e := Fintype.equivFin ι
  refine hasDeg_of_weighted F T (fun t => A (e.symm t)) (fun t => B (e.symm t))
    (fun t => C (e.symm t)) w₁ w₂ w₃ (fun i j o h => ?_) (fun i j o h => ?_) hT
  · rw [Equiv.sum_comp e.symm (fun t => A t i * B t j * C t o)]
    exact hlow i j o h
  · rw [Equiv.sum_comp e.symm (fun t => A t i * B t j * C t o)]
    exact heq i j o h

section Grid

variable {K : Type*} [Field K]

/-- A sum over the grid of products of coordinatewise factors is the product of the sums. -/
theorem sum_grid {n p : ℕ} (f : Fin n → Fin p → K) :
    ∑ l : Fin n → Fin p, ∏ s, f s (l s) = ∏ s, ∑ x, f s x := by
  rw [Finset.prod_univ_sum]
  simp

/-- The coefficient of `x^k` that interpolation at the nodes `v` gives for `x^a x^b`, where
`Cv' k` is the row of the inverse Vandermonde matrix for `x^k`. -/
def Vc {p : ℕ} (v : Fin p → K) (Cv' : ℕ → Fin p → K) (a b k : ℕ) : K :=
  ∑ l, v l ^ a * v l ^ b * Cv' k l

/-- The value of a monomial `x^α` at the grid point `l`. -/
def mono {n p : ℕ} (v : Fin p → K) (l : Fin n → Fin p) (α : Fin n → ℕ) : K :=
  ∏ s, v (l s) ^ α s

/-- The interpolation weights of the grid point `l` for the coefficient of `x^γ`. -/
def cvec {n p : ℕ} (Cv' : ℕ → Fin p → K) (l : Fin n → Fin p) (γ : Fin n → ℕ) : K :=
  ∏ s, Cv' (γ s) (l s)

theorem sum_grid3 {N p : ℕ} (G : Fin N → Fin p → Fin p → Fin p → K) :
    ∑ g : Fin N → Fin p, ∑ h : Fin N → Fin p, ∑ e : Fin N → Fin p, ∏ s, G s (g s) (h s) (e s) =
      ∏ s, ∑ x, ∑ y, ∑ z, G s x y z := by
  calc _ = ∑ g : Fin N → Fin p, ∑ h : Fin N → Fin p, ∏ s, ∑ z, G s (g s) (h s) z :=
        Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ =>
          sum_grid (fun s z => G s (g s) (h s) z)
    _ = ∑ g : Fin N → Fin p, ∏ s, ∑ y, ∑ z, G s (g s) y z :=
        Finset.sum_congr rfl fun g _ => sum_grid (fun s y => ∑ z, G s (g s) y z)
    _ = _ := sum_grid (fun s x => ∑ y, ∑ z, G s x y z)

theorem sum3_comm {p : ℕ} (f : Fin p → Fin p → Fin p → K) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k :=
  calc ∑ i, ∑ j, ∑ k, f i j k = ∑ i, ∑ k, ∑ j, f i j k :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, f i j k := Finset.sum_comm

/-- The structure tensor of `O`, with the indices of `Fin (p^N)` read as exponent vectors. -/
def ON (N p : ℕ) (L : Type*) [Field L] : Tensor (p ^ N) (p ^ N) (p ^ N) L :=
  fun a b c => ∏ s, truncT p L (finFunctionFinEquiv.symm a s) (finFunctionFinEquiv.symm b s)
    (finFunctionFinEquiv.symm c s)

/-- The interpolated product of `x^α` and `x^β` along `x^γ`, compared with the product in `O` on
the three sides of the face `|α| + |β| = |γ|`. -/
theorem termO {N p : ℕ} (V : ℕ → ℕ → ℕ → K)
    (hV : ∀ x y k, k < p → x + y ≤ k → V x y k = if x + y = k then 1 else 0)
    (α β γ : Fin N → ℕ) (hγ : ∀ s, γ s < p) :
    (∑ s, α s + ∑ s, β s < ∑ s, γ s → ∏ s, V (α s) (β s) (γ s) = 0) ∧
    (∑ s, α s + ∑ s, β s = ∑ s, γ s →
      ∏ s, V (α s) (β s) (γ s) = ∏ s, (if α s + β s = γ s then (1 : K) else 0)) ∧
    (∑ s, α s + ∑ s, β s ≠ ∑ s, γ s → ∏ s, (if α s + β s = γ s then (1 : K) else 0) = 0) := by
  have hzero : (∃ s, α s + β s < γ s) → ∏ s, V (α s) (β s) (γ s) = 0 := by
    rintro ⟨s, hs⟩
    refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
    rw [hV _ _ _ (hγ s) hs.le, ite_eq_right (by omega)]
  have hzero' : (∃ s, α s + β s ≠ γ s) → ∏ s, (if α s + β s = γ s then (1 : K) else 0) = 0 := by
    rintro ⟨s, hs⟩
    exact Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' : ∑ s, (α s + β s) < ∑ s, γ s := by
      rw [Finset.sum_add_distrib]
      exact h
    obtain ⟨s, _, hs⟩ := Finset.exists_lt_of_sum_lt h'
    exact hzero ⟨s, hs⟩
  · have h' : ∑ s, (α s + β s) = ∑ s, γ s := by
      rw [Finset.sum_add_distrib]
      exact h
    by_cases hall : ∀ s, α s + β s = γ s
    · exact Finset.prod_congr rfl fun s _ => by rw [hV _ _ _ (hγ s) (hall s).le]
    · have hlt : ∃ s, α s + β s < γ s := by
        by_contra hne
        simp only [not_exists, not_lt] at hne
        exact hall fun s =>
          ((Finset.sum_eq_sum_iff_of_le fun s _ => hne s).mp h'.symm s (Finset.mem_univ s)).symm
      rw [hzero hlt, hzero' (not_forall.mp hall)]
  · refine hzero' ?_
    by_contra hne
    simp only [not_exists, not_not] at hne
    exact h (by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => hne s)

end Grid

/-- Over `K := F(t)`, multiplication in `K[x_1, …, x_N]/(x_1^p, …, x_N^p)` has a polynomial
degeneration of length `p^N`. -/
theorem ON_hasDeg (N p : ℕ) (F : Type*) [Field F] :
    HasPolynomialDegeneration (ON N p (FractionRing F[X])) (p ^ N) := by
  classical
  obtain ⟨Cv, hCv⟩ := vand_inv (FractionRing F[X]) _ (tF_pow_injective F p)
  let v : Fin p → FractionRing F[X] := fun x => tF F ^ (x : ℕ)
  let Cv' : ℕ → Fin p → FractionRing F[X] := fun k x => if h : k < p then Cv ⟨k, h⟩ x else 0
  have hV : ∀ x y k, k < p → x + y ≤ k → Vc v Cv' x y k = if x + y = k then 1 else 0 := by
    intro x y k hk hxy
    have e1 := hCv ⟨k, hk⟩ ⟨x + y, by omega⟩
    have e2 : Vc v Cv' x y k = ∑ l, Cv ⟨k, hk⟩ l * (tF F ^ (l : ℕ)) ^ (x + y) := by
      simp only [Vc, v, Cv', hk, ↓reduceDIte]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [pow_add]
      ring
    rw [e2, e1]
    by_cases h : x + y = k
    · simp [h]
    · rw [ite_eq_right fun e => h (by simpa using (congrArg Fin.val e).symm), ite_eq_right h]
  have hcard : Fintype.card (Fin N → Fin p) = p ^ N := by simp
  let d : Fin (p ^ N) → Fin N → ℕ := fun a s => (finFunctionFinEquiv.symm a s : ℕ)
  have hd : ∀ a s, d a s < p := fun a s => (finFunctionFinEquiv.symm a s).isLt
  have hM : ∀ a b c, ∑ l : Fin N → Fin p, mono v l (d a) * mono v l (d b) * cvec Cv' l (d c) =
      ∏ s, Vc v Cv' (d a s) (d b s) (d c s) := by
    intro a b c
    simp only [Vc, ← sum_grid, mono, cvec]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hON : ∀ a b c, ON N p (FractionRing F[X]) a b c =
      ∏ s, (if d a s + d b s = d c s then (1 : FractionRing F[X]) else 0) := fun a b c => rfl
  have h := hasDeg_of_weighted' _ (ON N p (FractionRing F[X])) (fun l a => mono v l (d a))
    (fun l b => mono v l (d b)) (fun l c => cvec Cv' l (d c)) (fun a => ∑ s, d a s)
    (fun b => ∑ s, d b s) (fun c => ∑ s, d c s)
    (fun a b c h => by rw [hM]; exact (termO _ hV _ _ _ (hd c)).1 h)
    (fun a b c h => by rw [hM, hON]; exact (termO _ hV _ _ _ (hd c)).2.1 h)
    (fun a b c h => by rw [hON]; exact (termO _ hV _ _ _ (hd c)).2.2 h)
  rw [hcard] at h
  exact h

section Binomial

variable {L : Type*} [Field L]

/-- The coefficient of `u^c` in `(u - 1)^k`. -/
def S1 (L : Type*) [Field L] (c k : ℕ) : L := (-1) ^ (k - c) * (k.choose c : L)

/-- The coefficients of `(u - 1)^k` invert the binomial coefficients of `u^n = ((u - 1) + 1)^n`. -/
theorem S1_inv (p n c : ℕ) (hn : n < p) :
    ∑ k : Fin p, S1 L c k * (n.choose k : L) = if c = n then 1 else 0 := by
  have hX : ((X : L[X]) ^ n).coeff c = if c = n then 1 else 0 := Polynomial.coeff_X_pow n c
  have h2 : (X : L[X]) = (X + C (-1)) + 1 := by
    rw [C_neg, C_1]
    ring
  rw [h2, add_pow, finsetSum_coeff] at hX
  simp only [one_pow, mul_one, coeff_mul_natCast, coeff_X_add_C_pow] at hX
  rw [← hX, Fin.sum_univ_eq_sum_range (fun k => S1 L c k * (n.choose k : L)) p]
  simp only [S1]
  symm
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun k _ hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [Nat.choose_eq_zero_of_lt (by omega : n < k), Nat.cast_zero, mul_zero]

/-- In characteristic `p`, the truncated product of the binomial rows of `(1 + x)^a` and
`(1 + x)^b` is the binomial row of `(1 + x)^((a + b) mod p)`. -/
theorem binom_trunc (p : ℕ) [Fact p.Prime] [CharP L p] (a b k : ℕ) (ha : a < p) (hb : b < p)
    (hk : k < p) :
    ∑ i : Fin p, ∑ j : Fin p, (if (i : ℕ) + j = k then (a.choose i : L) * (b.choose j : L) else 0) =
      (((a + b) % p).choose k : L) := by
  have hpa : ∀ a' < p, ((X + 1 : L[X])) ^ a' = ∑ i : Fin p, C (a'.choose i : L) * X ^ (i : ℕ) := by
    intro a' ha'
    ext m
    rw [coeff_X_add_one_pow, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Fin.sum_univ_eq_sum_range (fun i => if m = i then (a'.choose i : L) else 0) p,
      Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · rw [Finset.mem_range, not_lt] at hm
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have hcoeff : ((X + 1 : L[X]) ^ (a + b)).coeff k = ∑ i : Fin p, ∑ j : Fin p,
      (if (i : ℕ) + j = k then (a.choose i : L) * (b.choose j : L) else 0) := by
    rw [pow_add, hpa a ha, hpa b hb, Finset.sum_mul_sum, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show C (a.choose i : L) * X ^ (i : ℕ) * (C (b.choose j : L) * X ^ (j : ℕ)) =
        C ((a.choose i : L) * (b.choose j : L)) * X ^ ((i : ℕ) + j) by
      rw [C_mul, pow_add]
      ring, coeff_C_mul_X_pow]
    by_cases h : (i : ℕ) + j = k
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  rw [← hcoeff, coeff_X_add_one_pow]
  apply CharP.natCast_eq_natCast' (R := L) (p := p)
  have := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := a + b) (k := k)
  rwa [Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk, Nat.choose_zero_right, mul_one] at this

/-- The cyclic group algebra `F[ℤ/p]` in characteristic `p` is the truncated polynomial algebra
in the basis `x^i = (u - 1)^i`. -/
theorem cyc_identity (p : ℕ) [Fact p.Prime] [CharP L p] (a b c : ℕ) (ha : a < p) (hb : b < p) :
    ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p,
      (a.choose i : L) * ((b.choose j : L) * (S1 L c k * truncT p L i j k)) =
        if c = (a + b) % p then 1 else 0 := by
  rw [← S1_inv p ((a + b) % p) c (Nat.mod_lt _ (Fact.out : p.Prime).pos), sum3_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← binom_trunc p a b k ha hb k.isLt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [truncT]
  split_ifs <;> ring

theorem sum_fin_pow {N p : ℕ} (f : Fin (p ^ N) → L) :
    ∑ γ, f γ = ∑ g : Fin N → Fin p, f (finFunctionFinEquiv g) :=
  (Equiv.sum_comp finFunctionFinEquiv f).symm

/-- A product of the group algebra of `(ℤ/p)^N` scaled by `lam` and `mu`, written as a transform
of the structure tensor of `O`; the vectors `φ a` are the exponent vectors. -/
def grpT (N p M : ℕ) (L : Type*) [Field L] (φ : Fin M → Fin N → ℕ) (lam mu : Fin M → L) :
    Tensor M M M L :=
  (ON N p L).transform
    (Matrix.of fun a γ => lam a * ∏ s, ((φ a s).choose (finFunctionFinEquiv.symm γ s) : L))
    (Matrix.of fun b δ => mu b * ∏ s, ((φ b s).choose (finFunctionFinEquiv.symm δ s) : L))
    (Matrix.of fun c ε => ∏ s, S1 L (φ c s) (finFunctionFinEquiv.symm ε s))

theorem grpT_apply (N p M : ℕ) [Fact p.Prime] [CharP L p] (φ : Fin M → Fin N → ℕ)
    (hφ : ∀ a s, φ a s < p) (lam mu : Fin M → L) (a b c : Fin M) :
    grpT N p M L φ lam mu a b c =
      lam a * mu b * ∏ s, (if φ c s = (φ a s + φ b s) % p then (1 : L) else 0) := by
  calc grpT N p M L φ lam mu a b c = ∑ g : Fin N → Fin p, ∑ h : Fin N → Fin p,
        ∑ e : Fin N → Fin p, lam a * mu b * ∏ s, (((φ a s).choose (g s) : L) *
          (((φ b s).choose (h s) : L) * (S1 L (φ c s) (e s) * truncT p L (g s) (h s) (e s)))) := by
        rw [grpT, Tensor.transform_apply]
        simp only [Matrix.of_apply, sum_fin_pow (N := N) (p := p), Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ =>
          Finset.sum_congr rfl fun e _ => ?_
        simp only [ON, Equiv.symm_apply_apply]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        ring
    _ = lam a * mu b * ∏ s, ∑ x : Fin p, ∑ y : Fin p, ∑ z : Fin p, (((φ a s).choose x : L) *
          (((φ b s).choose y : L) * (S1 L (φ c s) z * truncT p L x y z))) := by
        rw [← sum_grid3]
        simp only [Finset.mul_sum]
    _ = _ := by
        congr 1
        exact Finset.prod_congr rfl fun s _ => cyc_identity p _ _ _ (hφ a s) (hφ b s)

end Binomial

theorem grpT_hasDeg (N p M : ℕ) (F : Type*) [Field F] (φ : Fin M → Fin N → ℕ)
    (lam mu : Fin M → FractionRing F[X]) :
    HasPolynomialDegeneration (grpT N p M (FractionRing F[X]) φ lam mu) (p ^ N) :=
  hpd_transform (ON_hasDeg N p F) _ _ _

open SymplecticBlockLieAlgebras in
theorem block_upper (m p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    borderRank (tensor m p F) ≤ 2 * m * p ^ (2 * m) := by
  classical
  have : CharP (FractionRing F[X]) p :=
    charP_of_injective_algebraMap (algebraMap F (FractionRing F[X])).injective p
  let φ : Fin (p ^ (2 * m) - 1) → Fin (2 * m) → ℕ := fun a s => (vec m p a s).val
  have hφ : ∀ a s, φ a s < p := fun a s => ZMod.val_lt _
  let X1 : Fin m → Tensor (p ^ (2 * m) - 1) (p ^ (2 * m) - 1) (p ^ (2 * m) - 1)
      (FractionRing F[X]) := fun i => grpT (2 * m) p _ _ φ
    (fun a => ((vec m p a ⟨i, by omega⟩).val : FractionRing F[X]))
    (fun b => ((vec m p b ⟨m + i, by omega⟩).val : FractionRing F[X]))
  let X2 : Fin m → Tensor (p ^ (2 * m) - 1) (p ^ (2 * m) - 1) (p ^ (2 * m) - 1)
      (FractionRing F[X]) := fun i => grpT (2 * m) p _ _ φ
    (fun a => -((vec m p a ⟨m + i, by omega⟩).val : FractionRing F[X]))
    (fun b => ((vec m p b ⟨i, by omega⟩).val : FractionRing F[X]))
  have e : (fun a b c => algebraMap F (FractionRing F[X]) (tensor m p F a b c)) =
      ∑ i : Fin m, (X1 i + X2 i) := by
    funext a b c
    simp only [Finset.sum_apply, Pi.add_apply, X1, X2, grpT_apply (2 * m) p _ φ hφ]
    have hG : (∏ s, (if φ c s = (φ a s + φ b s) % p then (1 : FractionRing F[X]) else 0)) =
        if vec m p c = vec m p a + vec m p b then 1 else 0 := by
      rw [Fintype.prod_boole]
      congr 1
      apply propext
      simp only [φ, funext_iff, Pi.add_apply, ← ZMod.val_add]
      exact forall_congr' fun s => ZMod.val_injective p |>.eq_iff
    rw [hG, tensor]
    split_ifs
    · simp only [omega, map_sum, map_sub, map_mul, ZMod.castHom_apply, ZMod.cast_eq_val,
        map_natCast, mul_one]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · simp
  rw [← borderRank_map (L := FractionRing F[X]), e]
  have h : HasPolynomialDegeneration (∑ i : Fin m, (X1 i + X2 i))
      (∑ _i : Fin m, (p ^ (2 * m) + p ^ (2 * m))) :=
    hpd_sum _ _ _ fun i _ => hpd_add (grpT_hasDeg _ _ _ F _ _ _) (grpT_hasDeg _ _ _ F _ _ _)
  refine h.borderRank_le.trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem main (m p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP F p] (h_p : 5 ≤ p) :
    OpenTanuki.bilinearBorderRank (Catalogue.symplecticBlockLieBracket m p F) ≤ (2 * m * p ^ (2 * m)) := by
  have _ := h_p
  rw [Catalogue.symplecticBlockLieBracket, Phase1.bilinearBorderRank_structAlg]
  exact block_upper m p F

end SymplecticBlockLieAlgebras.R004588