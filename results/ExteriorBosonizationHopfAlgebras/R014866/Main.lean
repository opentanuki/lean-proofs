import Catalogue.ExteriorBosonizationHopfAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.MoreInstances
import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field, squaring in `E(1)`, with basis `1, x_1, g, gx_1`, takes
`a + b x_1 + c g + d gx_1` to `(a^2 + c^2) + 2ab x_1 + 2ac g + 2ad gx_1`. A straight-line program
computes these four coordinates with seven operations: `t := a + a`, `s := a + c`, `p := s^2`, the
products `t b`, `t c`, `t d`, and `p - t c = a^2 + c^2`. -/

namespace ExteriorBosonizationHopfAlgebras.R014866
open Catalogue OpenTanuki MvPolynomial Module HopfQuiverLocal ExteriorBosonizationHopfAlgebras

/-- The coordinates of the square of `a + b x_1 + c g + d gx_1` in `E(1)`. -/
theorem squaring_eq (F : Type) [Field F] :
    exteriorBosonizationSquaring 1 F =
      ![X 0 ^ 2 + X 2 ^ 2, 2 * X 0 * X 1, 2 * X 0 * X 2, 2 * X 0 * X 3] := by
  funext o
  simp only [exteriorBosonizationSquaring, ExteriorBosonizationHopfAlgebras.basis,
    diagonalPolynomial_structAlg]
  have hs : ∀ f : Fin (2 ^ (1 + 1)) → MvPolynomial (Fin (2 ^ (1 + 1))) F,
      ∑ i, f i = ∑ i : Fin 4, f (finCongr (by norm_num) i) :=
    fun f => ((finCongr (by norm_num)).sum_comp f).symm
  simp only [hs, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases o <;> simp (config := { decide := true }) [ExteriorBosonizationHopfAlgebras.tensor, numbered,
    relTensor, indexEquiv, finProdFinEquiv, card, sign] <;> ring

theorem main (F : Type) [Field F] :
    OpenTanuki.StraightLine.totalComplexity (Catalogue.exteriorBosonizationSquaring 1 F) ≤ 7 := by
  rw [squaring_eq]
  have h0 := StraightLine.Reaches.inputs (F := F) (n := 2 ^ (1 + 1)) StraightLine.Costs.total
  have h1 := h0.add (Set.mem_range_self (0 : Fin (2 ^ (1 + 1))))
    (Set.mem_range_self (0 : Fin (2 ^ (1 + 1))))
  have h2 := h1.add (Set.mem_insert_of_mem _ (Set.mem_range_self (0 : Fin (2 ^ (1 + 1)))))
    (Set.mem_insert_of_mem _ (Set.mem_range_self (2 : Fin (2 ^ (1 + 1)))))
  have h3 := h2.mul (Set.mem_insert _ _) (Set.mem_insert _ _)
  have h4 := h3.mul (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_range_self (1 : Fin (2 ^ (1 + 1)))))))
  have h5 := h4.mul (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert _ _))))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_range_self (2 : Fin (2 ^ (1 + 1))))))))
  have h6 := h5.mul (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_range_self (3 : Fin (2 ^ (1 + 1)))))))))
  have h7 := h6.sub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert _ _))))
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hc := h7.computableWithin
    (f := ![X 0 ^ 2 + X 2 ^ 2, 2 * X 0 * X 1, 2 * X 0 * X 2, 2 * X 0 * X 3]) (fun k => by
    fin_cases k
    · show X 0 ^ 2 + X 2 ^ 2 ∈ _
      convert (Set.mem_insert _ _) using 1
      ring
    · show 2 * X 0 * X 1 ∈ _
      convert (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert _ _)))) using 1
      ring
    · show 2 * X 0 * X 2 ∈ _
      convert (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) using 1
      ring
    · show 2 * X 0 * X 3 ∈ _
      convert (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) using 1
      ring)
  exact (Nat.sInf_le hc).trans (by simp [StraightLine.Costs.total])

end ExteriorBosonizationHopfAlgebras.R014866