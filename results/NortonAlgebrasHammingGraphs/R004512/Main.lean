import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Complex.Basic
import Catalogue.NortonAlgebrasHammingGraphs
import Catalogue.CyclicGroupAlgebras
import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Algebra.Wedderburn
import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Standard.Strassen
import OpenTanuki.Bilinear.UniformSubstitution
import OpenTanuki.Tensor.Transform
import OpenTanuki.Tensor.KroneckerTransform
import Mathlib.RepresentationTheory.Maschke
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Over the complex numbers, the Norton algebra `N(H(1, q), V_1)`, `q ≥ 4`, has multiplication of
tensor rank `q`. In the basis of characters `χ_1, …, χ_{q-1}` the product is
`χ_a ⋆ χ_b = χ_{a+b}` when `a + b ≢ 0 (mod q)` and `0` otherwise, so the algebra is a restriction
of the group algebra `ℂ[C_q]`, which is commutative and semisimple and has rank `q`. When the
coefficient of `χ_1` in `x` is nonzero, `x ⋆ χ_1` and `x ⋆ χ_2` are linearly independent, as their
coefficients at `χ_2, χ_3` form a triangular matrix with diagonal `x_1, x_1`; so a slice of rank `2`
survives the substitution of `q - 2` first factors, and the rank is at least `q`. -/

namespace NortonAlgebrasHammingGraphs.R004512
open OpenTanuki Catalogue Module

/-- In a commutative algebra isomorphic to a product of matrix algebras, every block has size
one: two matrix units `E_01` and `E_10` of a block of size at least two do not commute. -/
theorem blocks_eq_one {A : Type*} [CommRing A] [Algebra ℂ A] {t : ℕ} {d : Fin t → ℕ}
    (e : A ≃ₐ[ℂ] (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)) (i : Fin t) (hd : NeZero (d i)) :
    d i = 1 := by
  by_contra h
  have h2 : 2 ≤ d i := by have := hd.ne; omega
  let a : Fin (d i) := ⟨0, by omega⟩
  let b : Fin (d i) := ⟨1, by omega⟩
  let X : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ := Pi.single i (Matrix.single a b 1)
  let Y : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ := Pi.single i (Matrix.single b a 1)
  have hc : X * Y = Y * X := by
    have := congrArg e (mul_comm (e.symm X) (e.symm Y))
    simpa only [map_mul, AlgEquiv.apply_symm_apply] using this
  have hi := congrFun (congrFun (congrFun hc i) a) a
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  simp [X, Y, Pi.mul_apply, hab] at hi

/-- A commutative semisimple finite-dimensional algebra over `ℂ` has multiplication rank at most
its dimension. -/
theorem algebraRank_le_finrank_of_comm (A : Type) [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
    [IsSemisimpleRing A] : algebraRank ℂ A ≤ finrank ℂ A := by
  obtain ⟨t, d, hd, ⟨e⟩, -, hle⟩ := algebraRank_wedderburn_isAlgClosed ℂ A
  have h1 : ∀ i, d i = 1 := fun i => blocks_eq_one e i (hd i)
  have hdim : finrank ℂ A = t := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    simp [h1, Module.finrank_matrix]
  refine hle.trans ?_
  rw [hdim]
  calc ∑ i, tensorRank (Tensor.matMul (d i) (d i) (d i) : Tensor _ _ _ ℂ) ≤ ∑ _i : Fin t, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [h1 i]
        simpa using tensorRank_matMul_two_pow_le (R := ℂ) 0
    _ = t := by simp

/-- Cyclic convolution of length `n` over `ℂ` has tensor rank at most `n`. -/
theorem cyc_le (n : ℕ) [NeZero n] : tensorRank (Tensor.cyclicConvolution n : Tensor n n n ℂ) ≤ n := by
  have : NeZero (Nat.card (Multiplicative (Fin n)) : ℂ) := ⟨by simp [NeZero.ne n]⟩
  have hdim := finrank_eq_of_basis (CyclicGroupAlgebras.basis n ℂ)
  rw [← CyclicGroupAlgebras.structureTensor_basis n ℂ, ← algebraRank_eq]
  exact (algebraRank_le_finrank_of_comm (CyclicGroupAlgebras n ℂ)).trans hdim.le

/-- For `n < 2m`, `n mod m` is `n` or `n - m`. -/
theorem mod_of_lt_two_mul (n m : ℕ) (h : n < 2 * m) : n % m = if n < m then n else n - m := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The sum of the characters `χ_{a+1}` and `χ_{b+1}`, `a, b < p`, is `χ_{c+1}` exactly when
`a + b + 1 = c` or `a + b = c + p`. -/
theorem sum_cond (p a b c : ℕ) (ha : a < p) (hb : b < p) (hc : c < p) :
    (a + 1 + (b + 1)) % (p + 1) = c + 1 ↔ (a + b + 1 = c ∨ a + b = c + p) := by
  rw [mod_of_lt_two_mul _ _ (by omega)]
  split_ifs <;> omega

/-- The multiplication table of `N(H(1, p + 1), V_1)` with the characters `χ_1, …, χ_p` at the
indices `0, …, p - 1`. -/
def M (p : ℕ) : Tensor p p p ℂ :=
  fun a b c => if (a : ℕ) + b + 1 = c ∨ (a : ℕ) + b = c + p then 1 else 0

theorem M_le (p : ℕ) : tensorRank (M p) ≤ p + 1 := by
  have h : (Tensor.cyclicConvolution (p + 1) : Tensor (p + 1) (p + 1) (p + 1) ℂ).reindex
      Fin.succ Fin.succ Fin.succ = M p := by
    funext a b c
    simp only [Tensor.reindex, Tensor.cyclicConvolution, M, Fin.val_succ]
    exact if_congr (sum_cond p a b c a.2 b.2 c.2) rfl rfl
  rw [← h]
  exact (tensorRank_reindex_le _ _ _ _).trans (cyc_le (p + 1))

theorem words_one (p : ℕ) :
    NortonAlgebrasHammingGraphs.words (p + 1) 1 1 = (List.range' 1 p).map fun a => [a] := by
  simp only [NortonAlgebrasHammingGraphs.words, List.map_nil, List.nil_append,
    Nat.add_sub_cancel]
  induction (List.range' 1 p) with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.singleton_append] at ih ⊢; rw [ih]

theorem word_one (p c : ℕ) (hc : c < p) :
    NortonAlgebrasHammingGraphs.word 1 (p + 1) 1 c = [c + 1] := by
  rw [NortonAlgebrasHammingGraphs.word, words_one]
  rw [List.getD_eq_getElem _ _ (by simpa using hc)]
  simp [List.getElem_range']
  omega

theorem norton_eq (p : ℕ) (h : Nat.choose 1 1 * (p + 1 - 1) ^ 1 = p) :
    (NortonAlgebrasHammingGraphs.tensor 1 (p + 1) 1 ℂ).reindex (finCongr h).symm (finCongr h).symm
      (finCongr h).symm = M p := by
  funext a b c
  simp only [Tensor.reindex, NortonAlgebrasHammingGraphs.tensor, M, finCongr_symm, finCongr_apply,
    Fin.val_cast]
  rw [word_one p a a.2, word_one p b b.2, word_one p c c.2]
  simp only [NortonAlgebrasHammingGraphs.add, NortonAlgebrasHammingGraphs.weight, List.zipWith_cons_cons,
    List.zipWith_nil_left, List.cons.injEq, and_true]
  refine if_congr ?_ rfl rfl
  rw [← sum_cond p a b c a.2 b.2 c.2]
  constructor
  · exact fun h => h.2
  · intro hs
    refine ⟨?_, hs⟩
    rw [hs]
    simp

theorem M_eval_single (p : ℕ) (x : Fin p → ℂ) (b c : Fin p) :
    tensorBilin (M p) x (Pi.single b 1) c = ∑ a, M p a b c * x a := by
  rw [tensorBilin_apply]
  simp only [Tensor.eval]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b]
  · simp only [Pi.single_eq_same, mul_one]
  · intro b' _ hb'
    simp [hb']
  · simp

theorem M_sum (p : ℕ) (x : Fin p → ℂ) (b c a₀ : Fin p)
    (h : ∀ a : Fin p, ((a : ℕ) + b + 1 = c ∨ (a : ℕ) + b = c + p) ↔ a = a₀) :
    ∑ a, M p a b c * x a = x a₀ := by
  rw [Finset.sum_eq_single a₀]
  · simp [M, (h a₀).mpr rfl]
  · intro a _ ha
    have : ¬((a : ℕ) + b + 1 = c ∨ (a : ℕ) + b = c + p) := fun hc => ha ((h a).mp hc)
    simp [M, this]
  · simp

theorem M_sum_zero (p : ℕ) (x : Fin p → ℂ) (b c : Fin p)
    (h : ∀ a : Fin p, ¬((a : ℕ) + b + 1 = c ∨ (a : ℕ) + b = c + p)) :
    ∑ a, M p a b c * x a = 0 :=
  Finset.sum_eq_zero fun a _ => by simp [M, h a]

theorem M_lower (p : ℕ) (hp : 3 ≤ p) : p + 1 ≤ bilinearRank (tensorBilin (M p)) := by
  let f := tensorBilin (M p)
  let i0 : Fin p := ⟨0, by omega⟩
  let i1 : Fin p := ⟨1, by omega⟩
  let i2 : Fin p := ⟨2, by omega⟩
  have hf : ∀ x, f x = 0 → x = 0 := by
    intro x hx
    funext a
    by_cases ha : (a : ℕ) + 1 < p
    · have h := congrFun (LinearMap.congr_fun hx (Pi.single i0 1)) ⟨a + 1, ha⟩
      change tensorBilin (M p) x (Pi.single i0 1) ⟨a + 1, ha⟩ = 0 at h
      rw [M_eval_single, M_sum p x i0 ⟨a + 1, ha⟩ a (fun a' => by
        simp only [i0, Fin.ext_iff]; omega)] at h
      exact h
    · have h := congrFun (LinearMap.congr_fun hx (Pi.single i1 1)) i0
      change tensorBilin (M p) x (Pi.single i1 1) i0 = 0 at h
      rw [M_eval_single, M_sum p x i1 i0 a (fun a' => by
        simp only [i0, i1, Fin.ext_iff]; omega)] at h
      exact h
  let φ : (Fin p → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i0
  have hφ : φ ≠ 0 := by
    intro h
    have := LinearMap.congr_fun h (Pi.single i0 1)
    simp [φ] at this
  have hslice : ∀ x, φ x ≠ 0 → 2 ≤ finrank ℂ (LinearMap.range (f x)) := by
    intro x hx
    have hx0 : x i0 ≠ 0 := hx
    have e01 : f x (Pi.single i0 1) i1 = x i0 := by
      change tensorBilin (M p) x (Pi.single i0 1) i1 = _
      rw [M_eval_single, M_sum p x i0 i1 i0 (fun a' => by simp only [i0, i1, Fin.ext_iff]; omega)]
    have e02 : f x (Pi.single i0 1) i2 = x i1 := by
      change tensorBilin (M p) x (Pi.single i0 1) i2 = _
      rw [M_eval_single, M_sum p x i0 i2 i1 (fun a' => by
        simp only [i0, i1, i2, Fin.ext_iff]; omega)]
    have e11 : f x (Pi.single i1 1) i1 = 0 := by
      change tensorBilin (M p) x (Pi.single i1 1) i1 = _
      rw [M_eval_single, M_sum_zero p x i1 i1 (fun a' => by simp only [i1]; omega)]
    have e12 : f x (Pi.single i1 1) i2 = x i0 := by
      change tensorBilin (M p) x (Pi.single i1 1) i2 = _
      rw [M_eval_single, M_sum p x i1 i2 i0 (fun a' => by
        simp only [i0, i1, i2, Fin.ext_iff]; omega)]
    have hli : LinearIndependent ℂ ![f x (Pi.single i0 1), f x (Pi.single i1 1)] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have h1 := congrFun hst i1
      have h2 := congrFun hst i2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, e01, e02, e11, e12] at h1 h2
      have hs : s = 0 := by
        have h1' : s = 0 ∨ x i0 = 0 := by simpa using h1
        exact h1'.resolve_right hx0
      subst hs
      refine ⟨rfl, ?_⟩
      have h2' : t = 0 ∨ x i0 = 0 := by simpa using h2
      exact h2'.resolve_right hx0
    have hspan : Submodule.span ℂ (Set.range ![f x (Pi.single i0 1), f x (Pi.single i1 1)]) ≤
        LinearMap.range (f x) := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      fin_cases t <;> exact LinearMap.mem_range_self _ _
    have := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hli, Fintype.card_fin] at this
    exact this
  have h := le_bilinearRank_of_slice f hf φ hφ (q := p - 1) (s := 2)
    (by rw [Module.finrank_fin_fun]; omega) hslice
  have e : bilinearRank f = bilinearRank (tensorBilin (M p)) := rfl
  omega

theorem main (q : ℕ) (h_q : 4 ≤ q) :
    OpenTanuki.bilinearRank (Catalogue.nortonHammingProduct 1 q 1 ℂ) = (q) := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have hd : Nat.choose 1 1 * (p + 1 - 1) ^ 1 = p := by simp
  have hrank : OpenTanuki.bilinearRank (Catalogue.nortonHammingProduct 1 (p + 1) 1 ℂ) =
      tensorRank (M p) := by
    rw [nortonHammingProduct, ← algebraRank, Phase1.algebraRank_structAlg, ← norton_eq p hd,
      tensorRank_reindex_eq]
  rw [hrank]
  refine le_antisymm (M_le p) ?_
  rw [← Phase1.bilinearRank_tensorBilin]
  exact M_lower p (by omega)

end NortonAlgebrasHammingGraphs.R004512