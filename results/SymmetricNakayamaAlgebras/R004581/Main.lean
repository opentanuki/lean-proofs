import Catalogue.SymmetricNakayamaAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Bilinear.NaiveBounds

namespace SymmetricNakayamaAlgebras.R004581
open OpenTanuki Catalogue

/-! In the basis of paths `(i, l)` of `N(r, m)`, with `L := mr + 1`, two paths multiply to zero
unless the second starts where the first ends and their lengths add up to less than `L`. For each
of the `rL` paths `(i, l)` there are `L - l` such second factors, so one product for each of the
`r L (L + 1)/2` such pairs suffices. -/

/-- `∑_{l < L} (L - l) = L(L+1)/2`. -/
theorem sum_sub (L : ℕ) : ∑ l ∈ Finset.range L, ((L : ℚ) - l) = (L : ℚ) * ((L : ℚ) + 1) / 2 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((L : ℚ) - (i : ℚ)) = n * L - n * (n - 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [h]
  ring

theorem card_inner (L : ℕ) (l : Fin L) :
    (∑ l' : Fin L, if (l : ℕ) + l' < L then (1 : ℚ) else 0) = (L : ℚ) - l := by
  rw [Fin.sum_univ_eq_sum_range (fun l' => if (l : ℕ) + l' < L then (1 : ℚ) else 0) L,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [show (Finset.range L).filter (fun l' => (l : ℕ) + l' < L) = Finset.range (L - l) by
    ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  rw [Finset.card_range, Nat.cast_sub l.isLt.le]

theorem card_pairs (r L : ℕ) (hr : 1 ≤ r) :
    (((Finset.univ : Finset (Fin (r * L) × Fin (r * L))).filter
      (fun x => ((finProdFinEquiv.symm x.2 : Fin r × Fin L).1 : ℕ) =
          (((finProdFinEquiv.symm x.1 : Fin r × Fin L).1 : ℕ) +
            (finProdFinEquiv.symm x.1 : Fin r × Fin L).2) % r ∧
        ((finProdFinEquiv.symm x.1 : Fin r × Fin L).2 : ℕ) +
          (finProdFinEquiv.symm x.2 : Fin r × Fin L).2 < L)).card : ℚ) =
      (r : ℚ) * ((L : ℚ) * ((L : ℚ) + 1) / 2) := by
  rw [Finset.natCast_card_filter]
  rw [← (Equiv.prodCongr (finProdFinEquiv.symm : Fin (r * L) ≃ Fin r × Fin L)
    finProdFinEquiv.symm).symm.sum_comp]
  simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map, Equiv.symm_symm,
    Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h1 : ∀ (i : Fin r) (l : Fin L), (∑ q : Fin r × Fin L,
      if (q.1 : ℕ) = ((i : ℕ) + l) % r ∧ (l : ℕ) + q.2 < L then (1 : ℚ) else 0) = (L : ℚ) - l := by
    intro i l
    rw [Fintype.sum_prod_type]
    have hc : ((i : ℕ) + l) % r < r := Nat.mod_lt _ (by omega)
    rw [Finset.sum_eq_single (⟨((i : ℕ) + l) % r, hc⟩ : Fin r)]
    · simp only [true_and]
      exact card_inner L l
    · intro j _ hj
      refine Finset.sum_eq_zero fun l' _ => ?_
      rw [ite_eq_right_iff]
      intro h
      exact absurd (Fin.ext h.1) hj
    · simp
  simp only [h1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fin.sum_univ_eq_sum_range (fun l => (L : ℚ) - (l : ℚ)) L, sum_sub]

theorem main (r m : ℕ) (h_r : 2 ≤ r) :
    ((OpenTanuki.bilinearRank (Catalogue.symmetricNakayamaMultiplication r m ℂ) : ℕ) : ℚ) ≤ ((((r : ℚ) * (((m : ℚ) * (r : ℚ)) + (1 : ℚ))) * (((m : ℚ) * (r : ℚ)) + (2 : ℚ))) / (2 : ℚ)) := by
  classical
  have h := tensorRank_le_card_support_pairs (SymmetricNakayamaAlgebras.tensor r m ℂ)
    ((Finset.univ : Finset (Fin (r * (m * r + 1)) × Fin (r * (m * r + 1)))).filter
      (fun x => ((finProdFinEquiv.symm x.2 : Fin r × Fin (m * r + 1)).1 : ℕ) =
          (((finProdFinEquiv.symm x.1 : Fin r × Fin (m * r + 1)).1 : ℕ) +
            (finProdFinEquiv.symm x.1 : Fin r × Fin (m * r + 1)).2) % r ∧
        ((finProdFinEquiv.symm x.1 : Fin r × Fin (m * r + 1)).2 : ℕ) +
          (finProdFinEquiv.symm x.2 : Fin r × Fin (m * r + 1)).2 < m * r + 1))
    (fun a b hab c => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
      simp only [SymmetricNakayamaAlgebras.tensor, HopfQuiverLocal.numbered,
        HopfQuiverLocal.relTensor]
      rw [ite_eq_right_iff]
      rintro ⟨h1, -, h3⟩
      exact absurd ⟨h1.symm, h3 ▸ (finProdFinEquiv.symm c : Fin r × Fin (m * r + 1)).2.isLt⟩ hab)
  change ((algebraRank ℂ (SymmetricNakayamaAlgebras r m ℂ) : ℕ) : ℚ) ≤ _
  rw [OpenTanuki.Phase1.algebraRank_structAlg]
  calc ((tensorRank (SymmetricNakayamaAlgebras.tensor r m ℂ) : ℕ) : ℚ) ≤ _ := by exact_mod_cast h
    _ = _ := card_pairs r (m * r + 1) (by omega)
    _ = _ := by push_cast; ring

end SymmetricNakayamaAlgebras.R004581