import Catalogue.NortonAlgebrasBilinearFormsGraphs
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Tensor.Substitution
import OpenTanuki.Bilinear.Quantities
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

namespace NortonAlgebrasBilinearFormsGraphs.R004511
open OpenTanuki Catalogue

/-- Every basis matrix of the Norton algebra has rank `i`. -/
theorem norton_matrix_rank (d e i q : ℕ) {K : Type*} [Field K] (σ : Fin q ≃ K)
    (c : Fin (NortonAlgebrasBilinearFormsGraphs.dim d e i q σ)) :
    (NortonAlgebrasBilinearFormsGraphs.matrix d e i q σ c).rank = i := by
  have hc : (c : ℕ) < (NortonAlgebrasBilinearFormsGraphs.rankMatrices d e i q σ).length := c.2
  unfold NortonAlgebrasBilinearFormsGraphs.matrix
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
  have hmem := List.getElem_mem hc
  exact of_decide_eq_true (List.mem_filter.mp hmem).2

/-- Orthogonality of the characters of a finite abelian group `G`:
`(1/|G|) ∑_ψ ψ(a) ψ(b) ψ(-c)` is `1` when `a + b = c` and `0` otherwise. -/
theorem char_sum {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (a b c : G) :
    ∑ ψ : AddChar G ℂ, ψ a * ψ b * (((Fintype.card G : ℂ))⁻¹ * ψ (-c)) =
      if a + b = c then 1 else 0 := by
  have hψ : ∀ ψ : AddChar G ℂ, ψ a * ψ b * (((Fintype.card G : ℂ))⁻¹ * ψ (-c)) =
      ((Fintype.card G : ℂ))⁻¹ * ψ (a + b + -c) := by
    intro ψ
    rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  simp_rw [hψ, ← Finset.mul_sum, AddChar.sum_apply_eq_ite]
  have hN : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases h : a + b = c
  · simp [h, hN]
  · have h' : ¬a + b + -c = 0 := fun h' => h (by
      have := congrArg (· + c) h'
      simpa using this)
    simp [h, h']

/-- The structure tensor of the Norton algebra is a sum of `q^(de)` pure tensors, one for each
character `ψ` of the additive group of `d × e` matrices over `𝔽_q`. -/
theorem norton_tensor_eq (d e i q : ℕ) (K : Type*) [Field K] [DecidableEq K] [Fintype K]
    (σ : Fin q ≃ K) :
    NortonAlgebrasBilinearFormsGraphs.tensor d e i q K σ ℂ =
      ∑ ψ ∈ (Finset.univ : Finset (AddChar (Matrix (Fin d) (Fin e) K) ℂ)),
        Tensor.pure (fun a => ψ (NortonAlgebrasBilinearFormsGraphs.matrix d e i q σ a))
          (fun b => ψ (NortonAlgebrasBilinearFormsGraphs.matrix d e i q σ b))
          (fun c => ((Fintype.card (Matrix (Fin d) (Fin e) K) : ℂ))⁻¹ *
            ψ (-NortonAlgebrasBilinearFormsGraphs.matrix d e i q σ c)) := by
  funext a b c
  simp only [Finset.sum_apply, Tensor.pure]
  rw [char_sum]
  unfold NortonAlgebrasBilinearFormsGraphs.tensor
  by_cases h : NortonAlgebrasBilinearFormsGraphs.matrix d e i q σ a +
      NortonAlgebrasBilinearFormsGraphs.matrix d e i q σ b =
        NortonAlgebrasBilinearFormsGraphs.matrix d e i q σ c
  · have hr := norton_matrix_rank d e i q σ c
    simp [h, hr]
  · simp [h]

theorem main (d e i q : ℕ) (K : Type*) [Field K] [DecidableEq K] (σ : Fin q ≃ K) (h_q : 3 ≤ q) :
    OpenTanuki.bilinearBorderRank (Catalogue.nortonBilinearFormsProduct d e i q K σ ℂ) ≤ (q ^ (d * e)) := by
  have _ := h_q
  let _ : Fintype K := Fintype.ofEquiv (Fin q) σ
  have hK : Fintype.card K = q := (Fintype.card_congr σ.symm).trans (Fintype.card_fin q)
  have hG : Fintype.card (Matrix (Fin d) (Fin e) K) = q ^ (d * e) := by
    rw [show Fintype.card (Matrix (Fin d) (Fin e) K) = Fintype.card (Fin d → Fin e → K) from
      Fintype.card_congr (Equiv.refl _), Fintype.card_fun, Fintype.card_fun, hK, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul, mul_comm]
  unfold nortonBilinearFormsProduct
  rw [Phase1.bilinearBorderRank_structAlg]
  refine (borderRank_le_tensorRank _).trans ?_
  rw [tensorRank_le_iff]
  have hcard : (Finset.univ : Finset (AddChar (Matrix (Fin d) (Fin e) K) ℂ)).card = q ^ (d * e) := by
    rw [Finset.card_univ, AddChar.card_eq, hG]
  rw [← hcard]
  exact hasDecomposition_of_finsetSum _ _ _ _ (norton_tensor_eq d e i q K σ)

end NortonAlgebrasBilinearFormsGraphs.R004511