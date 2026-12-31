import Catalogue.TaftAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import OpenTanuki.Bilinear.NaiveBounds

/-! Write each factor as a sum of a_j(g) x^j with a_j in the span of the powers of g. The product (g^i x^j)(g^k x^l) = ζ^(jk) g^(i+k) x^(j+l) splits into one twisted cyclic convolution for each pair j + l < n, and each convolution has rank n by the discrete Fourier transform with the primitive root ζ: n · n(n+1)/2 products. -/

namespace TaftAlgebras.R004595
open OpenTanuki Catalogue Finset

/-- The sum of the powers `w^s`, `s < n`, of an `n`-th root of unity `w` is `n` when `w = 1` and
`0` otherwise. -/
theorem sum_pow_root {n : ℕ} (w : ℂ) (hw : w ^ n = 1) :
    ∑ s : Fin n, w ^ (s : ℕ) = if w = 1 then (n : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun s => w ^ s)]
  split_ifs with h
  · simp [h]
  · have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr h
    have := geom_sum_mul w n
    rw [hw, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right hw1

/-- For a primitive `n`-th root of unity `ζ`, `ζ^(i + k) (ζ^m)⁻¹ = 1` exactly when
`(i + k) mod n = m`, for `m < n`. -/
theorem root_eq_one_iff {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (i k m : ℕ) (hm : m < n) :
    ζ ^ (i + k) * (ζ ^ m)⁻¹ = 1 ↔ (i + k) % n = m := by
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  rw [mul_inv_eq_one₀ (pow_ne_zero _ hz)]
  have hn : 0 < n := by omega
  rw [← pow_mod_orderOf ζ (i + k), hζ.eq_orderOf.symm]
  constructor
  · intro h
    exact hζ.pow_inj (Nat.mod_lt _ hn) hm h
  · intro h; rw [h]

/-- The character sum behind the discrete Fourier transform of the cyclic group. -/
theorem fourier_sum {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (hn : 2 ≤ n) (m : Fin n)
    (a b : Fin n → ℂ) :
    ∑ s : Fin n, (∑ i : Fin n, (ζ ^ (i : ℕ)) ^ (s : ℕ) * a i) *
        (∑ k : Fin n, (ζ ^ (k : ℕ)) ^ (s : ℕ) * b k) * ((n : ℂ)⁻¹ * ((ζ ^ (m : ℕ))⁻¹) ^ (s : ℕ)) =
      ∑ i : Fin n, ∑ k : Fin n, if ((i : ℕ) + k) % n = m then a i * b k else 0 := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have e1 : ∀ s : Fin n, (∑ i : Fin n, (ζ ^ (i : ℕ)) ^ (s : ℕ) * a i) *
      (∑ k : Fin n, (ζ ^ (k : ℕ)) ^ (s : ℕ) * b k) * ((n : ℂ)⁻¹ * ((ζ ^ (m : ℕ))⁻¹) ^ (s : ℕ)) =
      ∑ i : Fin n, ∑ k : Fin n, (a i * b k * (n : ℂ)⁻¹) *
        (ζ ^ ((i : ℕ) + k) * (ζ ^ (m : ℕ))⁻¹) ^ (s : ℕ) := by
    intro s
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, pow_add, mul_pow]
    ring
  rw [Finset.sum_congr rfl fun s _ => e1 s, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, sum_pow_root]
  · by_cases h : ((i : ℕ) + k) % n = m
    · have hw := (root_eq_one_iff hζ i k m m.isLt).mpr h
      simp only [hw, h, ite_true]
      field_simp
    · have hw : ¬ (ζ ^ ((i : ℕ) + k) * (ζ ^ (m : ℕ))⁻¹ = 1) :=
        fun h' => h ((root_eq_one_iff hζ i k m m.isLt).mp h')
      simp only [hw, h, ite_false, mul_zero]
  · rw [mul_pow, ← pow_mul, mul_comm (i + k : ℕ) n, pow_mul, hζ.pow_eq_one, one_pow, inv_pow,
      ← pow_mul, mul_comm (m : ℕ) n, pow_mul, hζ.pow_eq_one, one_pow, inv_one, mul_one]

theorem tensor_apply (n : ℕ) (ζ : ℂ) (i j k l m o : Fin n) :
    TaftAlgebras.tensor n ℂ ζ (finProdFinEquiv (i, j)) (finProdFinEquiv (k, l))
      (finProdFinEquiv (m, o)) =
      if ((i : ℕ) + k) % n = m ∧ (j : ℕ) + l = o then ζ ^ ((j : ℕ) * k) else 0 := by
  simp [TaftAlgebras.tensor, HopfQuiverLocal.numbered, HopfQuiverLocal.relTensor]

/-- A coordinate of an algebra given by structure constants, as a linear form. -/
def coordL {d : ℕ} (T : Tensor d d d ℂ) (a : Fin d) : StructAlg ℂ T →ₗ[ℂ] ℂ where
  toFun x := x a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordL_apply {d : ℕ} (T : Tensor d d d ℂ) (a : Fin d) (x : StructAlg ℂ T) :
    coordL T a x = x a := rfl

theorem sum_apply' {d : ℕ} {T : Tensor d d d ℂ} {ι : Type*} (s : Finset ι)
    (v : ι → StructAlg ℂ T) (a : Fin d) : (∑ t ∈ s, v t) a = ∑ t ∈ s, v t a := by
  exact map_sum (coordL T a) v s

/-- A sum over `l < n - j` of terms selected by `j + l = o` is a sum over `l < n`. -/
theorem sum_sel_shift {n : ℕ} (j o : Fin n) (G : Fin n → ℂ) :
    ∑ l : Fin (n - j), (if (o : ℕ) = j + l then G ⟨l, by omega⟩ else 0) =
      ∑ l : Fin n, (if (o : ℕ) = j + l then G l else 0) := by
  have ho := o.isLt
  have hj := j.isLt
  by_cases hjo : (j : ℕ) ≤ o
  · have h1 : ∑ l : Fin (n - j), (if (o : ℕ) = j + l then G ⟨l, by omega⟩ else 0) =
        G ⟨o - j, by omega⟩ := by
      rw [Finset.sum_eq_single (⟨o - j, by omega⟩ : Fin (n - j))]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp; omega))]
      · intro l _ hl
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hl (Fin.ext (by simp; omega))))]
      · simp
    have h2 : ∑ l : Fin n, (if (o : ℕ) = j + l then G l else 0) = G ⟨o - j, by omega⟩ := by
      rw [Finset.sum_eq_single (⟨o - j, by omega⟩ : Fin n)]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp; omega))]
      · intro l _ hl
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hl (Fin.ext (by simp; omega))))]
      · simp
    rw [h1, h2]
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro l _; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    · intro l _; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem sum_fpf {n : ℕ} (f : Fin (n * n) → ℂ) :
    ∑ a, f a = ∑ i : Fin n, ∑ j : Fin n, f (finProdFinEquiv (i, j)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

/-- The products of the decomposition: a pair `j + l < n` of exponents of `x` and a frequency. -/
abbrev TI (n : ℕ) := (Σ j : Fin n, Fin (n - j)) × Fin n

theorem two_mul_sum_sub (n : ℕ) : 2 * ∑ j ∈ range n, (n - j) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', Nat.sub_zero, mul_add]
    have : ∑ j ∈ range n, (n + 1 - (j + 1)) = ∑ j ∈ range n, (n - j) :=
      Finset.sum_congr rfl fun j _ => by omega
    rw [this, ih]
    ring

theorem card_TI (n : ℕ) : 2 * Fintype.card (TI n) = n * n * (n + 1) := by
  rw [Fintype.card_prod, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => n - j), ← mul_assoc, two_mul_sum_sub]
  ring

theorem rank_le (n : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ n) (hn : 2 ≤ n) :
    bilinearRank (taftMultiplication n ℂ ζ hζ) ≤ Fintype.card (TI n) := by
  classical
  let T := TaftAlgebras.tensor n ℂ ζ
  let lN : (Σ j : Fin n, Fin (n - j)) → Fin n := fun jl => ⟨jl.2, by have := jl.2.isLt; omega⟩
  rw [← Finset.card_univ]
  refine bilinearRank_le_card_of_eq_sum (Finset.univ : Finset (TI n))
    (fun t => ∑ i : Fin n, ((ζ ^ (i : ℕ)) ^ (t.2 : ℕ)) • coordL T (finProdFinEquiv (i, t.1.1)))
    (fun t => ∑ k : Fin n, ((ζ ^ (k : ℕ)) ^ (t.2 : ℕ)) •
      ((ζ ^ ((t.1.1 : ℕ) * k)) • coordL T (finProdFinEquiv (k, lN t.1))))
    (fun t => ((fun c => if ((finProdFinEquiv.symm c).2 : ℕ) = t.1.1 + t.1.2 then
      (n : ℂ)⁻¹ * ((ζ ^ ((finProdFinEquiv.symm c).1 : ℕ))⁻¹) ^ (t.2 : ℕ) else 0 :
        Fin (n * n) → ℂ) : StructAlg ℂ T)) (fun x y => ?_)
  apply StructAlg.ext
  intro c
  obtain ⟨⟨m, o⟩, rfl⟩ := finProdFinEquiv.surjective c
  show (x * y) (finProdFinEquiv (m, o)) = _
  rw [StructAlg.mul_apply, sum_apply']
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, coordL_apply,
    smul_eq_mul]
  -- the common form
  let G : Fin n → Fin n → ℂ := fun j l => ∑ i : Fin n, ∑ k : Fin n,
    if ((i : ℕ) + k) % n = m then x (finProdFinEquiv (i, j)) *
      (ζ ^ ((j : ℕ) * k) * y (finProdFinEquiv (k, l))) else 0
  have hL : ∑ a, ∑ b, T a b (finProdFinEquiv (m, o)) * x a * y b =
      ∑ j : Fin n, ∑ l : Fin n, if (o : ℕ) = j + l then G j l else 0 := by
    have e : ∀ a, ∑ b, T a b (finProdFinEquiv (m, o)) * x a * y b = ∑ k : Fin n, ∑ l : Fin n,
        T a (finProdFinEquiv (k, l)) (finProdFinEquiv (m, o)) * x a * y (finProdFinEquiv (k, l)) :=
      fun a => sum_fpf _
    rw [Finset.sum_congr rfl fun a _ => e a, sum_fpf]
    simp only [T, tensor_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : (o : ℕ) = j + l
    · simp only [h, ite_true, G]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      by_cases h2 : ((i : ℕ) + k) % n = m
      · simp only [h2, true_and, ite_true]; ring
      · simp only [h2, false_and, ite_false, zero_mul]
    · have h' : ¬ ((j : ℕ) + l = o) := fun e => h e.symm
      simp only [h, h', and_false, ite_false, zero_mul, Finset.sum_const_zero]
  have hR : ∑ t : TI n, (∑ i : Fin n, (ζ ^ (i : ℕ)) ^ (t.2 : ℕ) * x (finProdFinEquiv (i, t.1.1))) *
      (∑ k : Fin n, (ζ ^ (k : ℕ)) ^ (t.2 : ℕ) * (ζ ^ ((t.1.1 : ℕ) * k) *
        y (finProdFinEquiv (k, lN t.1)))) *
      (if (o : ℕ) = t.1.1 + t.1.2 then (n : ℂ)⁻¹ * ((ζ ^ (m : ℕ))⁻¹) ^ (t.2 : ℕ) else 0) =
      ∑ j : Fin n, ∑ l : Fin n, if (o : ℕ) = j + l then G j l else 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sum_sel_shift j o (G j)]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : (o : ℕ) = j + l
    · simp only [h, ite_true]
      exact fourier_sum hζ hn m _ _
    · simp only [h, ite_false, mul_zero, Finset.sum_const_zero]
  rw [hL, ← hR]
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Eq.trans ?_ (StructAlg.smul_apply _ _ _).symm
  simp only [Equiv.symm_apply_apply]

theorem card_cast (n : ℕ) :
    ((Fintype.card (TI n) : ℕ) : ℚ) = (n : ℚ) ^ 2 * ((n : ℚ) + 1) / 2 := by
  have h := card_TI n
  have h' : (2 : ℚ) * (Fintype.card (TI n) : ℚ) = (n : ℚ) * n * (n + 1) := by exact_mod_cast h
  linarith

theorem main (n : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ n) (h_n : 2 ≤ n) :
    ((OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.taftMultiplication n ℂ ζ hζ)) : ℕ) : ℚ) ≤ ((((n : ℚ) ^ 2) * ((n : ℚ) + (1 : ℚ))) / (2 : ℚ)) := by
  rw [← card_cast, Nat.cast_le]
  exact (quadraticComplexity_bilinearPolynomials_le_bilinearRank _).trans (rank_le n ζ hζ h_n)

end TaftAlgebras.R004595