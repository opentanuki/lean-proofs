import Catalogue.GreenAlgebrasCyclicPrimeOrder
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Standard.Quotient
import OpenTanuki.Catalogue.UpperTriangular
import OpenTanuki.Algebra.NaiveBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Catalogue.RankHelpers.GreenAlgebrasCyclicPrimeOrder
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.SelectionFlattening
import OpenTanuki.Border.Transform

/-! Over the complex numbers, multiplication in the Green algebra `ℂ[x]/((x - 2) U_{p-1}(x/2))` of the
cyclic group of prime order `p` has border rank `p`. The algebra is unital of dimension `p`, and
multiplying by the unit gives an identity slice of the structure tensor, so the border rank is at
least `p`. Border rank is at most tensor rank, which is at most `p`: since
`U_{p-1}(cos θ) sin θ = sin(pθ)`, the modulus has the `p` distinct roots `2` and `2 cos(kπ/p)`,
`1 ≤ k ≤ p - 1`, so it is the product of the coprime linear factors `x - r`, and by the Chinese
remainder theorem the algebra is `ℂ^p`. -/

namespace GreenAlgebrasCyclicPrimeOrder.R003610
open OpenTanuki Catalogue Module Polynomial

/-- A unital algebra of dimension `d` has border rank at least `d`: multiplying by the unit gives an
identity slice of the structure tensor. -/
theorem le_bilinearBorderRank_of_unit {F : Type*} [Field F] {A : Type*} [Ring A] [Algebra F A]
    [Module.Finite F A] {d : ℕ} (b : Basis (Fin d) F A) :
    d ≤ OpenTanuki.bilinearBorderRank (LinearMap.mul F A) := by
  rw [OpenTanuki.bilinearBorderRank_mul_eq b]
  let c : Matrix (Fin 1) (Fin d) F := fun _ j => b.repr 1 j
  have hT : ∀ i o, Tensor.mapSecond c (structureTensor b) i 0 o = if i = o then 1 else 0 := by
    intro i o
    simp only [Tensor.mapSecond, c, structureTensor_apply]
    have h1 : b i * 1 = ∑ j, b.repr 1 j • (b i * b j) := by
      conv_lhs => rw [← b.sum_repr 1]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm]
    have h2 := congrArg (fun x => b.repr x o) h1
    simp only [mul_one, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_apply] at h2
    rw [← h2]
  have hsel := le_borderRank_of_selection_first (Tensor.mapSecond c (structureTensor b))
    (fun i => (0, i)) (fun i i' => by rw [hT])
  exact hsel.trans (borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapSecond _))

/-- The roots `2` and `2 cos(kπ/p)`, `1 ≤ k ≤ p - 1`, of `(x - 2) U_{p-1}(x/2)`. -/
noncomputable def root (p : ℕ) (k : Fin p) : ℂ :=
  if (k : ℕ) = 0 then 2 else ((2 * Real.cos ((k : ℕ) * Real.pi / p) : ℝ) : ℂ)

theorem angle_bounds (p : ℕ) (k : Fin p) (hk : (k : ℕ) ≠ 0) :
    0 < (k : ℕ) * Real.pi / p ∧ (k : ℕ) * Real.pi / p < Real.pi := by
  have hp : (0 : ℝ) < p := by have := k.isLt; exact_mod_cast (by omega : 0 < p)
  have hk1 : (1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast (by omega : 1 ≤ (k : ℕ))
  have hkp : ((k : ℕ) : ℝ) < p := by exact_mod_cast k.isLt
  constructor
  · positivity
  · rw [div_lt_iff₀ hp]; nlinarith [Real.pi_pos]

theorem root_injective (p : ℕ) : Function.Injective (root p) := by
  intro k l h
  unfold root at h
  by_cases hk : (k : ℕ) = 0 <;> by_cases hl : (l : ℕ) = 0
  · exact Fin.ext (by omega)
  · exfalso
    simp only [hk, hl, ite_true, ite_false] at h
    have h' : (2 : ℝ) = 2 * Real.cos ((l : ℕ) * Real.pi / p) := by exact_mod_cast h
    obtain ⟨h1, h2⟩ := angle_bounds p l hl
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) h2.le h1
    rw [Real.cos_zero] at this
    linarith
  · exfalso
    simp only [hk, hl, ite_true, ite_false] at h
    have h' : 2 * Real.cos ((k : ℕ) * Real.pi / p) = (2 : ℝ) := by exact_mod_cast h
    obtain ⟨h1, h2⟩ := angle_bounds p k hk
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) h2.le h1
    rw [Real.cos_zero] at this
    linarith
  · simp only [hk, hl, ite_false] at h
    have h' : Real.cos ((k : ℕ) * Real.pi / p) = Real.cos ((l : ℕ) * Real.pi / p) := by
      have := Complex.ofReal_injective h
      linarith
    obtain ⟨hk1, hk2⟩ := angle_bounds p k hk
    obtain ⟨hl1, hl2⟩ := angle_bounds p l hl
    have := Real.injOn_cos ⟨hk1.le, hk2.le⟩ ⟨hl1.le, hl2.le⟩ h'
    have hp : (p : ℝ) ≠ 0 := by have := k.isLt; exact_mod_cast (by omega : p ≠ 0)
    have : ((k : ℕ) : ℝ) = (l : ℕ) := by
      field_simp at this
      nlinarith [Real.pi_pos]
    exact Fin.ext (by exact_mod_cast this)

theorem root_isRoot (p : ℕ) [Fact p.Prime] (k : Fin p) :
    (GreenAlgebrasCyclicPrimeOrder.modulus p ℂ).IsRoot (root p k) := by
  unfold GreenAlgebrasCyclicPrimeOrder.modulus root
  by_cases hk : (k : ℕ) = 0
  · simp [hk]
  · simp only [hk, ite_false, IsRoot, eval_mul, eval_sub, eval_X, eval_C]
    apply mul_eq_zero_of_right
    set θ : ℝ := (k : ℕ) * Real.pi / p with hθ
    have hS := Chebyshev.S_two_mul_complex_cos (θ := (θ : ℂ)) (((p - 1 : ℕ) : ℤ))
    have hp1 : ((((p - 1 : ℕ) : ℤ) : ℂ) + 1) * (θ : ℂ) = (((k : ℕ) * Real.pi : ℝ) : ℂ) := by
      have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
      have hpR : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
      rw [hθ]
      push_cast
      rw [Nat.cast_sub hp]
      push_cast
      field_simp
      ring
    rw [hp1] at hS
    have hsin0 : Complex.sin (((k : ℕ) * Real.pi : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_sin, Real.sin_nat_mul_pi]; simp
    have hsinθ : Complex.sin (θ : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sin]
      obtain ⟨h1, h2⟩ := angle_bounds p k hk
      exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
    rw [hsin0] at hS
    have := (mul_eq_zero.mp hS).resolve_right hsinθ
    have e : ((2 * Real.cos θ : ℝ) : ℂ) = 2 * Complex.cos (θ : ℂ) := by push_cast; ring
    rw [e]
    exact this

theorem modulus_natDegree (p : ℕ) [Fact p.Prime] :
    (GreenAlgebrasCyclicPrimeOrder.modulus p ℂ).natDegree = p :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_of_degree_le (GreenAlgebrasCyclicPrimeOrder.modulus_degree_le p ℂ))
    (by rw [GreenAlgebrasCyclicPrimeOrder.modulus_coeff]; exact one_ne_zero)

theorem modulus_monic (p : ℕ) [Fact p.Prime] : (GreenAlgebrasCyclicPrimeOrder.modulus p ℂ).Monic := by
  rw [Monic, leadingCoeff, modulus_natDegree, GreenAlgebrasCyclicPrimeOrder.modulus_coeff]

theorem modulus_eq (p : ℕ) [Fact p.Prime] :
    GreenAlgebrasCyclicPrimeOrder.modulus p ℂ = ∏ k : Fin p, (X - C (root p k)) := by
  have hg : (∏ k : Fin p, (X - C (root p k))).Monic :=
    monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _
  have hgdeg : (∏ k : Fin p, (X - C (root p k))).natDegree = p := by
    rw [natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]
    simp
  have hdvd : (∏ k : Fin p, (X - C (root p k))) ∣ GreenAlgebrasCyclicPrimeOrder.modulus p ℂ := by
    refine Finset.prod_dvd_of_coprime ?_ fun k _ => dvd_iff_isRoot.mpr (root_isRoot p k)
    exact (pairwise_coprime_X_sub_C (root_injective p)).set_pairwise _
  exact eq_of_monic_of_dvd_of_natDegree_le hg (modulus_monic p) hdvd
    (by rw [modulus_natDegree, hgdeg])

theorem rank_le_of_eq (p : ℕ) [Fact p.Prime] (g : ℂ[X]) (hg : g.Monic)
    (heq : g = ∏ k : Fin p, (X - C (root p k))) : tensorRank (quotientTensor g hg) ≤ p := by
  subst heq
  have h := (quotientTensor_prod_rank_bounds (fun k : Fin p => X - C (root p k))
    (fun k => monic_X_sub_C _) (pairwise_coprime_X_sub_C (root_injective p))).2
  refine h.trans ?_
  calc ∑ k : Fin p, tensorRank (quotientTensor (X - C (root p k)) (monic_X_sub_C _))
      ≤ ∑ _k : Fin p, 1 := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine (tensorRank_le_card_of_support (Finset.univ) (fun i j o h => absurd (Finset.mem_univ _) h)).trans ?_
        simp
    _ = p := by simp

theorem rank_main (p : ℕ) [Fact p.Prime] :
    OpenTanuki.bilinearRank (Catalogue.greenAlgebraMultiplication p ℂ) = (p) := by
  apply le_antisymm
  · change algebraRank ℂ (GreenAlgebrasCyclicPrimeOrder p ℂ) ≤ p
    rw [algebraRank_eq (AdjoinRoot.powerBasis' (modulus_monic p)).basis]
    exact rank_le_of_eq p _ (modulus_monic p) (modulus_eq p)
  · have h := finrank_le_algebraRank ℂ (GreenAlgebrasCyclicPrimeOrder p ℂ)
    rw [finrank_eq_of_basis (GreenAlgebrasCyclicPrimeOrder.basis p ℂ)] at h
    exact h

theorem main (p : ℕ) [Fact p.Prime] :
    OpenTanuki.bilinearBorderRank (Catalogue.greenAlgebraMultiplication p ℂ) = (p) := by
  refine le_antisymm ((OpenTanuki.bilinearBorderRank_le_bilinearRank _).trans (rank_main p).le) ?_
  exact le_bilinearBorderRank_of_unit (GreenAlgebrasCyclicPrimeOrder.basis p ℂ)

end GreenAlgebrasCyclicPrimeOrder.R003610