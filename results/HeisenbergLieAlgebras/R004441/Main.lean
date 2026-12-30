import Catalogue.HeisenbergLieAlgebras
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import Mathlib.Basic.Complex.Basic

namespace HeisenbergLieAlgebras.R004441
open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- The `2 m` pairs `(x_i, y_i)` and `(y_i, x_i)` with a nonzero bracket bound the rank. -/
theorem bilinearRank_le (m : ℕ) (F : Type*) [Field F] :
    bilinearRank (heisenbergLieBracket m F) ≤ 2 * m := by
  let c : Fin (2 * m) → Fin (2 * m + 1) × Fin (2 * m + 1) := fun a =>
    (⟨a, by have := a.isLt; omega⟩, if h : (a : ℕ) < m then ⟨a + m, by omega⟩
      else ⟨a - m, by have := a.isLt; omega⟩)
  have hinj : Function.Injective c := fun a b hab =>
    Fin.ext (by simpa only [c, Prod.mk.injEq, Fin.mk.injEq] using (Prod.ext_iff.mp hab).1)
  have h := tensorRank_le_card_support_pairs (HeisenbergLieAlgebras.tensor m F)
    (Finset.univ.image c) (fun i j hij o => by
      have hi := i.isLt
      simp only [HeisenbergLieAlgebras.tensor]
      split_ifs with h1 h2
      · refine absurd (Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _, ?_⟩) hij
        simp only [c, h1.2.1, ↓reduceDIte]
        exact Prod.ext rfl (Fin.ext (by simp only; omega))
      · have hm : ¬ (i : ℕ) < m := by omega
        refine absurd (Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _, ?_⟩) hij
        simp only [c, hm, ↓reduceDIte]
        exact Prod.ext rfl (Fin.ext (by simp only; omega))
      · rfl)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h
  exact le_of_eq_of_le (algebraRank_structAlg _) h


/-- The partner of a basis index among `x_1, …, x_m, y_1, …, y_m`: `x_i ↔ y_i`. -/
def partner (m : ℕ) (a : Fin (2 * m)) : Fin (2 * m + 1) :=
  ⟨if (a : ℕ) < m then a + m else a - m, by have := a.isLt; split_ifs <;> omega⟩

/-- The value of the bracket form at a basis index and the partner of another. -/
theorem heisenberg_partner (m : ℕ) (a b : Fin (2 * m)) :
    Tensor.heisenberg ℤ m a.castSucc (partner m b) (Fin.last (2 * m)) =
      if a = b then (if (a : ℕ) < m then 1 else -1) else 0 := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [Tensor.heisenberg, partner, Fin.val_castSucc, Fin.val_last, Fin.ext_iff]
  split_ifs <;> omega

/-- The same with the inputs swapped. -/
theorem heisenberg_partner' (m : ℕ) (a b : Fin (2 * m)) :
    Tensor.heisenberg ℤ m (partner m b) a.castSucc (Fin.last (2 * m)) =
      if a = b then (if (a : ℕ) < m then -1 else 1) else 0 := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [Tensor.heisenberg, partner, Fin.val_castSucc, Fin.val_last, Fin.ext_iff]
  split_ifs <;> omega

/-- The Hessian of the bracket form has rank `4 m`, so every program uses `2 m` products. -/
theorem four_mul_le (m : ℕ) :
    2 * m + 2 * m ≤ 2 * StraightLine.multiplicativeComplexity (Tensor.heisenberg ℂ m).bilinearPolynomial := by
  refine Tensor.le_twice_multiplicativeComplexity_of_pairWitnesses ℂ (Tensor.heisenberg ℤ m) _
    (Tensor.heisenberg_eq_cast ℂ m) (Pi.single (Fin.last (2 * m)) 1)
    (Fin.append (fun a => Fin.castAdd (2 * m + 1) a.castSucc)
      (fun a => Fin.natAdd (2 * m + 1) a.castSucc))
    (Fin.append (fun a => Fin.natAdd (2 * m + 1) (partner m a))
      (fun a => Fin.castAdd (2 * m + 1) (partner m a))) ?_ ?_ ?_
  · intro a
    induction a using Fin.addCases with
    | left a =>
      simp only [Fin.append_left]
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    | right a =>
      simp only [Fin.append_right]
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
  · intro a b hab
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b =>
        have hab' : a ≠ b := fun h => hab (by rw [h])
        simp only [Fin.append_left, Tensor.pairCoeff, Fin.addCases_left, Fin.addCases_right,
          heisenberg_partner, hab', ite_false]
      | right b =>
        simp only [Fin.append_left, Fin.append_right, Tensor.pairCoeff, Fin.addCases_left]
    | right a =>
      induction b using Fin.addCases with
      | left b =>
        simp only [Fin.append_left, Fin.append_right, Tensor.pairCoeff, Fin.addCases_right]
      | right b =>
        have hab' : a ≠ b := fun h => hab (by rw [h])
        simp only [Fin.append_right, Tensor.pairCoeff, Fin.addCases_left, Fin.addCases_right,
          heisenberg_partner', hab', ite_false]
  · intro a
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    induction a using Fin.addCases with
    | left a =>
      simp only [Fin.append_left, Tensor.pairCoeff, Fin.addCases_left, Fin.addCases_right,
        heisenberg_partner, ite_true]
      split_ifs <;> simp
    | right a =>
      simp only [Fin.append_right, Tensor.pairCoeff, Fin.addCases_left, Fin.addCases_right,
        heisenberg_partner', ite_true]
      split_ifs <;> simp


theorem main (m : ℕ) :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.heisenbergLieBracket m ℂ)) = (2 * m) := by
  apply le_antisymm
  · exact (quadraticComplexity_bilinearPolynomials_le_bilinearRank _).trans (bilinearRank_le m ℂ)
  · have hb : StraightLine.quadraticComplexity (bilinearPolynomials (heisenbergLieBracket m ℂ)) =
        StraightLine.quadraticComplexity (Tensor.heisenberg ℂ m).bilinearPolynomial := by
      rw [← HeisenbergLieAlgebras.tensor_eq_heisenberg]
      exact Phase1.quadraticComplexity_bilinearPolynomials_structAlg _
    rw [hb]
    have hl := four_mul_le m
    have hm := Tensor.multiplicativeComplexity_le_quadraticComplexity (Tensor.heisenberg ℂ m)
    omega

end HeisenbergLieAlgebras.R004441