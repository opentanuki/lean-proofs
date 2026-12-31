import Mathlib.Basic.Complex.Basic
import Catalogue.TruncatedFreePreLieAlgebras
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.ProgramBuilder

namespace TruncatedFreePreLieAlgebras.R004249
open OpenTanuki Catalogue

/-- The integer grafting coefficients of the trees with at most four vertices. -/
def plTbl : Fin 8 → Fin 8 → Fin 8 → ℤ :=
  ![![![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1, 1, 0], ![0, 0, 0, 0, 0, 0, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]]

theorem preLie_len : (TruncatedFreePreLieAlgebras.basisTrees 4).length = 8 := by decide +kernel

theorem pl_entries : ∀ i j k : Fin (TruncatedFreePreLieAlgebras.basisTrees 4).length,
    TruncatedFreePreLieAlgebras.tensor 4 ℤ i j k =
      plTbl (Fin.cast preLie_len i) (Fin.cast preLie_len j) (Fin.cast preLie_len k) := by
  decide +kernel

-- one list of simp arguments serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- A program with fifteen operations for the grafting product with table `plTbl`. -/
theorem pl_key (T : Tensor 8 8 8 ℂ) (hT : ∀ i j k, T i j k = (plTbl i j k : ℂ)) :
    StraightLine.totalComplexity T.bilinearPolynomial ≤ 15 := by
  have h0 := StraightLine.Reaches.inputs (F := ℂ) (n := 16) StraightLine.Costs.total
  have h1 := h0.mul (Set.mem_range_self (0 : Fin 16)) (Set.mem_range_self (8 : Fin 16))
  have h2 := h1.mul (Set.mem_insert_of_mem _ (Set.mem_range_self (0 : Fin 16))) (Set.mem_insert_of_mem _ (Set.mem_range_self (9 : Fin 16)))
  have h3 := h2.mul (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (1 : Fin 16)))) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (8 : Fin 16))))
  have h4 := h3.add (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)
  have h5 := h4.mul (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (0 : Fin 16)))))) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (10 : Fin 16))))))
  have h6 := h5.mul (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (1 : Fin 16))))))) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (9 : Fin 16)))))))
  have h7 := h6.add (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)
  have h8 := h7.mul (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (2 : Fin 16))))))))) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (8 : Fin 16)))))))))
  have h9 := h8.add (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)
  have h10 := h9.mul (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (3 : Fin 16))))))))))) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (8 : Fin 16)))))))))))
  have h11 := h10.add (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))) (Set.mem_insert _ _)
  have h12 := h11.mul (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (0 : Fin 16))))))))))))) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (11 : Fin 16)))))))))))))
  have h13 := h12.add (Set.mem_insert _ _) (Set.mem_insert _ _)
  have h14 := h13.add (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))) (Set.mem_insert _ _)
  have h15 := h14.sub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))))))))))) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))))))))))
  have hc := h15.computableWithin (f := T.bilinearPolynomial) (fun k => by
    fin_cases k
    · convert (Set.mem_insert _ _) using 1
      rw [Tensor.bilinearPolynomial_eq_sum]; simp [Fin.sum_univ_succ, hT, plTbl, MvPolynomial.smul_eq_C_mul, map_ofNat] <;> ring
    · convert (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))))))))))) using 1
      rw [Tensor.bilinearPolynomial_eq_sum]; simp [Fin.sum_univ_succ, hT, plTbl, MvPolynomial.smul_eq_C_mul, map_ofNat] <;> ring
    · convert (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))))))))) using 1
      rw [Tensor.bilinearPolynomial_eq_sum]; simp [Fin.sum_univ_succ, hT, plTbl, MvPolynomial.smul_eq_C_mul, map_ofNat] <;> ring
    · convert (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))))))))))) using 1
      rw [Tensor.bilinearPolynomial_eq_sum]; simp [Fin.sum_univ_succ, hT, plTbl, MvPolynomial.smul_eq_C_mul, map_ofNat] <;> ring
    · convert (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))) using 1
      rw [Tensor.bilinearPolynomial_eq_sum]; simp [Fin.sum_univ_succ, hT, plTbl, MvPolynomial.smul_eq_C_mul, map_ofNat] <;> ring
    · convert (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))) using 1
      rw [Tensor.bilinearPolynomial_eq_sum]; simp [Fin.sum_univ_succ, hT, plTbl, MvPolynomial.smul_eq_C_mul, map_ofNat] <;> ring
    · convert (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) using 1
      rw [Tensor.bilinearPolynomial_eq_sum]; simp [Fin.sum_univ_succ, hT, plTbl, MvPolynomial.smul_eq_C_mul, map_ofNat] <;> ring
    · convert (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))) using 1
      rw [Tensor.bilinearPolynomial_eq_sum]; simp [Fin.sum_univ_succ, hT, plTbl, MvPolynomial.smul_eq_C_mul, map_ofNat] <;> ring
    )
  exact (Nat.sInf_le hc).trans (by simp [StraightLine.Costs.total])

theorem pl_gen : ∀ (L : ℕ) (T : Tensor L L L ℂ) (hL : L = 8),
    (∀ i j k, T i j k = (plTbl (Fin.cast hL i) (Fin.cast hL j) (Fin.cast hL k) : ℂ)) →
    StraightLine.totalComplexity T.bilinearPolynomial ≤ 15 := by
  intro L T hL hT
  subst hL
  exact pl_key T (fun i j k => by simpa using hT i j k)

theorem main  :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.TruncatedFreePreLieAlgebras.basis 4 ℂ) (Catalogue.TruncatedFreePreLieAlgebras.basis 4 ℂ) (Catalogue.TruncatedFreePreLieAlgebras.basis 4 ℂ) (Catalogue.truncatedPreLieGrafting 4 ℂ)) ≤ 15 := by
  rw [Catalogue.truncatedPreLieGrafting, TruncatedFreePreLieAlgebras.basis,
    coordinatePolynomialsIn_mul, StructAlg.structureTensor_basis]
  refine pl_gen _ _ preLie_len (fun i j k => ?_)
  rw [← pl_entries]
  simp [TruncatedFreePreLieAlgebras.tensor]

end TruncatedFreePreLieAlgebras.R004249