import Mathlib.Basic.Complex.Basic
import Catalogue.HeisenbergLieAlgebras
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.SignedPattern

namespace HeisenbergLieAlgebras.R004443
open OpenTanuki Catalogue

theorem heis_mem (m : ℕ) (o : Fin (2 * m + 1)) (q : Fin (2 * m + 1) × Fin (2 * m + 1)) :
    q ∈ signSupport (heisenbergSigns m) o ↔
      ((o : ℕ) = 2 * m ∧ (q.1 : ℕ) < m ∧ (q.2 : ℕ) = q.1 + m) ∨
      ((o : ℕ) = 2 * m ∧ (q.2 : ℕ) < m ∧ (q.1 : ℕ) = q.2 + m) := by
  unfold signSupport heisenbergSigns
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  split_ifs with h1 h2 <;> simp_all

theorem main (m : ℕ) :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.HeisenbergLieAlgebras.basis m ℂ) (Catalogue.HeisenbergLieAlgebras.basis m ℂ) (Catalogue.HeisenbergLieAlgebras.basis m ℂ) (Catalogue.heisenbergLieBracket m ℂ)) ≤ (4 * m - 1) := by
  rw [Catalogue.heisenbergLieBracket, HeisenbergLieAlgebras.basis, coordinatePolynomialsIn_mul,
    StructAlg.structureTensor_basis]
  have hT : HeisenbergLieAlgebras.tensor m ℂ = Tensor.ofSigns (heisenbergSigns m) := by
    funext i j o
    simp only [HeisenbergLieAlgebras.tensor, Tensor.ofSigns, heisenbergSigns]
    split_ifs <;> rfl
  rw [hT]
  refine totalComplexity_ofSigns_le _ (fun o ho => ?_) _ ?_
  · obtain ⟨q, hq⟩ := ho
    rw [heis_mem] at hq
    have hm : 0 < m ∧ (o : ℕ) = 2 * m := by omega
    refine ⟨(⟨0, by omega⟩, ⟨m, by omega⟩), ?_⟩
    simp [heisenbergSigns, hm.1, hm.2]
  · unfold signCost
    rw [Fin.sum_univ_castSucc]
    have h0 : ∀ o : Fin (2 * m), signSupport (heisenbergSigns m) (Fin.castSucc o) = ∅ := by
      intro o
      refine Finset.eq_empty_of_forall_notMem fun q hq => ?_
      rw [heis_mem] at hq
      have := o.isLt
      simp only [Fin.val_castSucc] at hq
      omega
    have hl : (signSupport (heisenbergSigns m) (Fin.last _)).card ≤ 2 * m := by
      calc _ ≤ (Finset.univ.map (Fin.castSuccEmb : Fin (2 * m) ↪ Fin (2 * m + 1))).card := by
            refine Finset.card_le_card_of_injOn Prod.fst (fun q hq => ?_) (fun q hq q' hq' hqq => ?_)
            · rw [Finset.mem_coe, heis_mem] at hq
              simp only [Finset.coe_map, Set.mem_image, Finset.coe_univ, Set.mem_univ, true_and,
                Fin.coe_castSuccEmb]
              have h2 := q.2.isLt
              exact ⟨⟨q.1, by omega⟩, Fin.ext rfl⟩
            · rw [Finset.mem_coe, heis_mem] at hq hq'
              refine Prod.ext hqq (Fin.ext ?_)
              have := congrArg Fin.val hqq
              omega
        _ = 2 * m := by simp
    simp only [h0, Finset.card_empty, mul_zero, Nat.zero_sub, Finset.sum_const_zero, zero_add]
    omega

end HeisenbergLieAlgebras.R004443