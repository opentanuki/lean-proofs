import Catalogue.JacobsonWittAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Border.Degeneration
import OpenTanuki.Border.BaseChange
import Mathlib.LinearAlgebra.Vandermonde

/-! Over every field `F`, the bracket of `W(n; 1)` has border rank at most `2 n^2 p^n`. Let
`O := F[x_1, …, x_n]/(x_1^p, …, x_n^p)`. The bracket `[f ∂_i, g ∂_j] = f ∂_i(g) ∂_j - g ∂_j(f) ∂_i`
needs, for each pair `(i, j)`, the two products `f ∂_i(g)` and `g ∂_j(f)` in `O`. Over `K := F(t)`
the grid of points `(t^{l_1}, …, t^{l_n})`, `l_s < p`, has distinct coordinates in each direction,
so a function on the grid determines a reduced polynomial by interpolation. Evaluating `x^α` and
`∂_i(x^β)` at the `p^n` points, multiplying, and interpolating gives `2 n^2 p^n` products whose sum
agrees with the bracket on the face where the total degrees satisfy `|α| + |β| = |γ| + 1` and
vanishes below it. With the total degree as weight this is a polynomial degeneration over `K`, and
border rank does not change from `F` to `K`. -/

namespace JacobsonWittAlgebras.R004493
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

section JW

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

/-- One term of the bracket: the product of `x^α` and `∂_i(x^β)` read off along `x^γ`, compared
with its interpolated value `β_i ∏_s V(α_s, (β - ε_i)_s, γ_s)` on the three sides of the face
`|α| + |β| = |γ| + 1`. -/
theorem termA {n p : ℕ} (V : ℕ → ℕ → ℕ → K)
    (hV : ∀ x y k, k < p → x + y ≤ k → V x y k = if x + y = k then 1 else 0)
    (α β γ : Fin n → ℕ) (hγ : ∀ s, γ s < p) (i : Fin n) :
    (∑ s, α s + ∑ s, β s < ∑ s, γ s + 1 →
      (β i : K) * ∏ s, V (α s) (β s - if s = i then 1 else 0) (γ s) = 0) ∧
    (∑ s, α s + ∑ s, β s = ∑ s, γ s + 1 →
      (β i : K) * ∏ s, V (α s) (β s - if s = i then 1 else 0) (γ s) =
        if 1 ≤ β i ∧ ∀ s, γ s + (if s = i then 1 else 0) = α s + β s then (β i : K) else 0) ∧
    (∑ s, α s + ∑ s, β s ≠ ∑ s, γ s + 1 →
      (if 1 ≤ β i ∧ ∀ s, γ s + (if s = i then 1 else 0) = α s + β s then (β i : K) else 0) =
        0) := by
  classical
  rcases Nat.eq_zero_or_pos (β i) with hb | hb
  · simp [hb]
  obtain ⟨β', hβ'⟩ : ∃ β' : Fin n → ℕ, ∀ s, β' s = β s - if s = i then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  simp only [← hβ']
  have hβ : ∀ s, β s = β' s + if s = i then 1 else 0 := by
    intro s
    rw [hβ' s]
    by_cases h : s = i
    · subst h
      simp only [ite_true]
      omega
    · simp [h]
  have hsum : ∑ s, β s = ∑ s, β' s + 1 := by
    rw [Finset.sum_congr rfl fun s _ => hβ s, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hC : (∀ s, γ s + (if s = i then 1 else 0) = α s + β s) ↔ ∀ s, α s + β' s = γ s := by
    refine forall_congr' fun s => ?_
    rw [hβ s]
    omega
  have hzero : (∃ s, α s + β' s < γ s) → ∏ s, V (α s) (β' s) (γ s) = 0 := by
    rintro ⟨s, hs⟩
    refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
    rw [hV _ _ _ (hγ s) hs.le, ite_eq_right (by omega)]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' : ∑ s, (α s + β' s) < ∑ s, γ s := by
      rw [Finset.sum_add_distrib]
      omega
    obtain ⟨s, _, hs⟩ := Finset.exists_lt_of_sum_lt h'
    rw [hzero ⟨s, hs⟩, mul_zero]
  · have h' : ∑ s, (α s + β' s) = ∑ s, γ s := by
      rw [Finset.sum_add_distrib]
      omega
    by_cases hall : ∀ s, α s + β' s = γ s
    · rw [Finset.prod_eq_one fun s _ => by rw [hV _ _ _ (hγ s) (hall s).le, ite_eq_left (hall s)],
        mul_one, ite_eq_left ⟨hb, hC.mpr hall⟩]
    · have hlt : ∃ s, α s + β' s < γ s := by
        by_contra hne
        simp only [not_exists, not_lt] at hne
        exact hall fun s =>
          ((Finset.sum_eq_sum_iff_of_le fun s _ => hne s).mp h'.symm s (Finset.mem_univ s)).symm
      rw [hzero hlt, mul_zero, ite_eq_right fun hc => hall (hC.mp hc.2)]
  · refine ite_eq_right fun hc => absurd ?_ h
    have := Finset.sum_congr rfl fun s (_ : s ∈ Finset.univ) => hc.2 s
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq'] at this
    simp only [Finset.mem_univ, ite_true] at this
    omega

/-- The value of a monomial `x^α` at the grid point `l`. -/
def mono {n p : ℕ} (v : Fin p → K) (l : Fin n → Fin p) (α : Fin n → ℕ) : K :=
  ∏ s, v (l s) ^ α s

/-- The value of `∂_i(x^α)` at the grid point `l`. -/
def monoD {n p : ℕ} (v : Fin p → K) (l : Fin n → Fin p) (α : Fin n → ℕ) (i : Fin n) : K :=
  (α i : K) * ∏ s, v (l s) ^ (α s - if s = i then 1 else 0)

/-- The interpolation weights of the grid point `l` for the coefficient of `x^γ`. -/
def cvec {n p : ℕ} (Cv' : ℕ → Fin p → K) (l : Fin n → Fin p) (γ : Fin n → ℕ) : K :=
  ∏ s, Cv' (γ s) (l s)

theorem sum_mono_monoD {n p : ℕ} (v : Fin p → K) (Cv' : ℕ → Fin p → K) (α β γ : Fin n → ℕ)
    (i : Fin n) :
    ∑ l, mono v l α * monoD v l β i * cvec Cv' l γ =
      (β i : K) * ∏ s, Vc v Cv' (α s) (β s - if s = i then 1 else 0) (γ s) := by
  simp only [Vc, ← sum_grid, mono, monoD, cvec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

theorem sum_monoD_mono {n p : ℕ} (v : Fin p → K) (Cv' : ℕ → Fin p → K) (α β γ : Fin n → ℕ)
    (j : Fin n) :
    ∑ l, monoD v l α j * mono v l β * (-cvec Cv' l γ) =
      -((α j : K) * ∏ s, Vc v Cv' (β s) (α s - if s = j then 1 else 0) (γ s)) := by
  simp only [Vc, ← sum_grid, mono, monoD, cvec, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

open JacobsonWittAlgebras in
/-- The coefficient of `x^γ ∂_l` in `x^α ∂_i(x^β) ∂_j`, for an index `i₀` of `∂_i`. -/
theorem part_eq (n : ℕ) (R : Type*) [CommRing R] (i₀ : Fin n) (j l : ℕ) (α β γ : Fin n → ℕ) :
    part n R i₀ j l α β γ =
      if l = j ∧ 1 ≤ β i₀ ∧ ∀ s, γ s + (if s = i₀ then 1 else 0) = α s + β s then (β i₀ : R)
      else 0 := by
  simp only [part, Fin.val_inj, exists_eq_left, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The rank-one terms: for `t = (i, j, τ, l)`, the first (`τ` false) or second (`τ` true)
product of the pair `(i, j)` at the grid point `l`. -/
def jwA {n p : ℕ} (v : Fin p → K) (t : Fin n × Fin n × Bool × (Fin n → Fin p))
    (a : Fin (n * p ^ n)) : K :=
  if JacobsonWittAlgebras.der n p a = t.1 then
    (if t.2.2.1 then monoD v t.2.2.2 (JacobsonWittAlgebras.expo n p a) t.2.1
      else mono v t.2.2.2 (JacobsonWittAlgebras.expo n p a))
  else 0

def jwB {n p : ℕ} (v : Fin p → K) (t : Fin n × Fin n × Bool × (Fin n → Fin p))
    (b : Fin (n * p ^ n)) : K :=
  if JacobsonWittAlgebras.der n p b = t.2.1 then
    (if t.2.2.1 then mono v t.2.2.2 (JacobsonWittAlgebras.expo n p b)
      else monoD v t.2.2.2 (JacobsonWittAlgebras.expo n p b) t.1)
  else 0

def jwC {n p : ℕ} (Cv' : ℕ → Fin p → K) (t : Fin n × Fin n × Bool × (Fin n → Fin p))
    (c : Fin (n * p ^ n)) : K :=
  if t.2.2.1 then
    (if JacobsonWittAlgebras.der n p c = t.1 then -cvec Cv' t.2.2.2 (JacobsonWittAlgebras.expo n p c)
      else 0)
  else
    (if JacobsonWittAlgebras.der n p c = t.2.1 then cvec Cv' t.2.2.2 (JacobsonWittAlgebras.expo n p c)
      else 0)

open JacobsonWittAlgebras in
theorem jw_sum_terms {n p : ℕ} (v : Fin p → K) (Cv' : ℕ → Fin p → K) (a b c : Fin (n * p ^ n)) :
    ∑ t, jwA v t a * jwB v t b * jwC Cv' t c =
      ∑ i : Fin n, ∑ j : Fin n,
        ((if der n p a = i ∧ der n p b = j ∧ der n p c = i then
            -((expo n p a j : K) * ∏ s, Vc v Cv' (expo n p b s)
              (expo n p a s - if s = j then 1 else 0) (expo n p c s)) else 0) +
          (if der n p a = i ∧ der n p b = j ∧ der n p c = j then
            (expo n p b i : K) * ∏ s, Vc v Cv' (expo n p a s)
              (expo n p b s - if s = i then 1 else 0) (expo n p c s) else 0)) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← sum_monoD_mono, ← sum_mono_monoD]
  simp only [jwA, jwB, jwC, ite_true, Bool.false_eq_true, ite_false]
  by_cases h1 : der n p a = i <;> by_cases h2 : der n p b = j <;>
    by_cases h3 : der n p c = i <;> by_cases h4 : der n p c = j <;>
    simp [h1, h2, h3, h4]

theorem der_lt {n p : ℕ} (a : Fin (n * p ^ n)) : JacobsonWittAlgebras.der n p a < n := by
  unfold JacobsonWittAlgebras.der
  exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq a.isLt (Nat.mul_comm _ _))

theorem expo_lt {n p : ℕ} (hp : 0 < p) (a : ℕ) (s : Fin n) :
    JacobsonWittAlgebras.expo n p a s < p := by
  unfold JacobsonWittAlgebras.expo digitsVec
  exact Nat.mod_lt _ hp

theorem ite_and_sub {R : Type*} [Ring R] (P Q P' Q' : Prop) [Decidable P] [Decidable Q]
    [Decidable P'] [Decidable Q'] (x y : R) :
    ((if P ∧ Q then y else 0) - if P' ∧ Q' then x else 0) =
      (if P' then -(if Q' then x else 0) else 0) + (if P then (if Q then y else 0) else 0) := by
  split_ifs <;> simp_all [sub_eq_neg_add]

open JacobsonWittAlgebras in
theorem jw_tensor_terms {n p : ℕ} (a b c : Fin (n * p ^ n)) :
    tensor n p K a b c =
      ∑ i : Fin n, ∑ j : Fin n,
        ((if der n p a = i ∧ der n p b = j ∧ der n p c = i then
            -(if 1 ≤ expo n p a j ∧ ∀ s, expo n p c s + (if s = j then 1 else 0) =
              expo n p b s + expo n p a s then (expo n p a j : K) else 0) else 0) +
          (if der n p a = i ∧ der n p b = j ∧ der n p c = j then
            (if 1 ≤ expo n p b i ∧ ∀ s, expo n p c s + (if s = i then 1 else 0) =
              expo n p a s + expo n p b s then (expo n p b i : K) else 0) else 0)) := by
  rw [Fintype.sum_eq_single ⟨der n p a, der_lt a⟩, Fintype.sum_eq_single ⟨der n p b, der_lt b⟩]
  · unfold tensor
    rw [part_eq n K ⟨der n p a, der_lt a⟩, part_eq n K ⟨der n p b, der_lt b⟩, ite_and_sub]
    simp only [true_and]
  · intro j hj
    have : der n p b ≠ j := fun h => hj (Fin.ext h.symm)
    simp [this]
  · intro i hi
    have : der n p a ≠ i := fun h => hi (Fin.ext h.symm)
    simp [this]

end JW

theorem jw_upper (n p : ℕ) (hp : 0 < p) (F : Type*) [Field F] :
    borderRank (JacobsonWittAlgebras.tensor n p F) ≤ 2 * n ^ 2 * p ^ n := by
  classical
  have eK : (fun a b c => algebraMap F (FractionRing F[X]) (JacobsonWittAlgebras.tensor n p F a b c)) =
      JacobsonWittAlgebras.tensor n p (FractionRing F[X]) := by
    funext a b c
    simp only [JacobsonWittAlgebras.tensor, JacobsonWittAlgebras.part, map_sub]
    congr 1 <;> split_ifs <;> simp [apply_ite (algebraMap F (FractionRing F[X]))]
  rw [← borderRank_map (L := FractionRing F[X]), eK]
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
  have hcard : Fintype.card (Fin n × Fin n × Bool × (Fin n → Fin p)) = 2 * n ^ 2 * p ^ n := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun]
    ring
  rw [← hcard]
  refine HasPolynomialDegeneration.borderRank_le (hasDeg_of_weighted' (FractionRing F[X])
    (JacobsonWittAlgebras.tensor n p (FractionRing F[X])) (jwA v) (jwB v) (jwC Cv')
    (fun a => ∑ s, JacobsonWittAlgebras.expo n p a s)
    (fun b => ∑ s, JacobsonWittAlgebras.expo n p b s)
    (fun c => ∑ s, JacobsonWittAlgebras.expo n p c s + 1) ?_ ?_ ?_)
  · intro a b c h
    rw [jw_sum_terms]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have h1 := (termA (Vc v Cv') hV (JacobsonWittAlgebras.expo n p a)
      (JacobsonWittAlgebras.expo n p b) _ (expo_lt hp c) i).1 h
    have h2 := (termA (Vc v Cv') hV (JacobsonWittAlgebras.expo n p b)
      (JacobsonWittAlgebras.expo n p a) _ (expo_lt hp c) j).1 (by omega)
    rw [h1, h2]
    simp
  · intro a b c h
    rw [jw_sum_terms, jw_tensor_terms]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 := (termA (Vc v Cv') hV (JacobsonWittAlgebras.expo n p a)
      (JacobsonWittAlgebras.expo n p b) _ (expo_lt hp c) i).2.1 h
    have h2 := (termA (Vc v Cv') hV (JacobsonWittAlgebras.expo n p b)
      (JacobsonWittAlgebras.expo n p a) _ (expo_lt hp c) j).2.1 (by omega)
    rw [h1, h2]
  · intro a b c h
    rw [jw_tensor_terms]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have h1 := (termA (Vc v Cv') hV (JacobsonWittAlgebras.expo n p a)
      (JacobsonWittAlgebras.expo n p b) _ (expo_lt hp c) i).2.2 h
    have h2 := (termA (Vc v Cv') hV (JacobsonWittAlgebras.expo n p b)
      (JacobsonWittAlgebras.expo n p a) _ (expo_lt hp c) j).2.2 (by omega)
    rw [h1, h2]
    simp

theorem main (n p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP F p] (h_n : 2 ≤ n) (h_p : 5 ≤ p) :
    OpenTanuki.bilinearBorderRank (Catalogue.jacobsonWittBracket n p F) ≤ (2 * n ^ 2 * p ^ n) := by
  have _ := h_n
  rw [Catalogue.jacobsonWittBracket, Phase1.bilinearBorderRank_structAlg]
  exact jw_upper n p (by omega) F

end JacobsonWittAlgebras.R004493