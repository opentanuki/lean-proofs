import Mathlib.Basic.Complex.Basic
import Catalogue.KaplanskyJordanSuperalgebraK3
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.ProgramBuilder

namespace KaplanskyJordanSuperalgebraK3.R004199
open OpenTanuki Catalogue

theorem main [Invertible (2 : ℂ)] :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.KaplanskyJordanSuperalgebraK3.basis ℂ) (Catalogue.KaplanskyJordanSuperalgebraK3.basis ℂ) (Catalogue.KaplanskyJordanSuperalgebraK3.basis ℂ) (Catalogue.kaplanskySuperalgebraMultiplication ℂ)) ≤ 13 := by
  rw [Catalogue.kaplanskySuperalgebraMultiplication, KaplanskyJordanSuperalgebraK3.basis,
    coordinatePolynomialsIn_mul, StructAlg.structureTensor_basis]
  have h0 := StraightLine.Reaches.inputs (F := ℂ) (n := 6) StraightLine.Costs.total
  have h1 := h0.mul (Set.mem_range_self (0 : Fin 6)) (Set.mem_range_self (3 : Fin 6))
  have h2 := h1.mul (Set.mem_insert_of_mem _ (Set.mem_range_self (1 : Fin 6))) (Set.mem_insert_of_mem _ (Set.mem_range_self (5 : Fin 6)))
  have h3 := h2.mul (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (2 : Fin 6)))) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (4 : Fin 6))))
  have h4 := h3.mul (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (0 : Fin 6))))) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (4 : Fin 6)))))
  have h5 := h4.mul (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (1 : Fin 6)))))) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (3 : Fin 6))))))
  have h6 := h5.mul (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (0 : Fin 6))))))) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (5 : Fin 6)))))))
  have h7 := h6.mul (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (2 : Fin 6)))))))) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (3 : Fin 6))))))))
  have h8 := h7.add (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))
  have h9 := h8.sub (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))
  have h10 := h9.add (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
  have h11 := h10.add (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  have h12 := h11.smul ((1 : ℂ) / 2) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h13 := h12.smul ((1 : ℂ) / 2) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hc := h13.computableWithin (f := (KaplanskyJordanSuperalgebraK3.tensor ℂ).bilinearPolynomial) (fun k => by
    fin_cases k
    · convert (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))) using 1
      rw [Tensor.bilinearPolynomial_eq_sum]; simp [Fin.sum_univ_succ, KaplanskyJordanSuperalgebraK3.tensor, MvPolynomial.smul_eq_C_mul]; ring
    · convert (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) using 1
      rw [Tensor.bilinearPolynomial_eq_sum]; simp [Fin.sum_univ_succ, KaplanskyJordanSuperalgebraK3.tensor, MvPolynomial.smul_eq_C_mul]; ring
    · convert (Set.mem_insert _ _) using 1
      rw [Tensor.bilinearPolynomial_eq_sum]; simp [Fin.sum_univ_succ, KaplanskyJordanSuperalgebraK3.tensor, MvPolynomial.smul_eq_C_mul]; ring
    )
  exact (Nat.sInf_le hc).trans (by simp [StraightLine.Costs.total])

end KaplanskyJordanSuperalgebraK3.R004199