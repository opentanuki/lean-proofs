import Catalogue.ExteriorBosonizationHopfAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.MoreInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field, the commutator `[u, v] := uv - vu` of `E(1)`, with basis `1, x_1, g, gx_1`,
has the coordinates `0`, `2(a_2 b_3 - a_3 b_2)`, `0`, `2(a_2 b_1 - a_1 b_2)` for
`u = a_0 + a_1 x_1 + a_2 g + a_3 gx_1` and `v = b_0 + b_1 x_1 + b_2 g + b_3 gx_1`, since `g` commutes
with `1`, `[x_1, g] = -2 gx_1` and `[g, gx_1] = 2 x_1`. A straight-line program computes them with
nine operations: `s := a_2 + a_2`, `t := b_2 + b_2`, the four products `s b_3`, `a_3 t`, `s b_1`,
`a_1 t`, the two differences, and one difference `s b_3 - s b_3` for the zero coordinates. -/

namespace ExteriorBosonizationHopfAlgebras.R015204
open Catalogue OpenTanuki MvPolynomial Module HopfQuiverLocal ExteriorBosonizationHopfAlgebras

/-- The coordinate polynomials of the commutator of `E(1)`. -/
theorem comm_eq (F : Type) [Field F] :
    OpenTanuki.coordinatePolynomialsIn (Catalogue.ExteriorBosonizationHopfAlgebras.basis 1 F)
      (Catalogue.ExteriorBosonizationHopfAlgebras.basis 1 F)
      (Catalogue.ExteriorBosonizationHopfAlgebras.basis 1 F) (Catalogue.exteriorBosonizationCommutator 1 F) =
      ![0, 2 * X 2 * X 7 - 2 * X 3 * X 6, 0, 2 * X 2 * X 5 - 2 * X 1 * X 6] := by
  funext o
  rw [coordinatePolynomialsIn, Tensor.bilinearPolynomial_eq_sum]
  simp only [bilinearTensor, exteriorBosonizationCommutator, LinearMap.sub_apply, LinearMap.mul_apply',
    LinearMap.flip_apply, ExteriorBosonizationHopfAlgebras.basis, StructAlg.basis_repr,
    StructAlg.sub_apply, StructAlg.basis_mul_basis_apply]
  have hs : ∀ f : Fin (2 ^ (1 + 1)) → MvPolynomial (Fin (2 ^ (1 + 1) + 2 ^ (1 + 1))) F,
      ∑ i, f i = ∑ i : Fin 4, f (finCongr (by norm_num) i) :=
    fun f => ((finCongr (by norm_num)).sum_comp f).symm
  simp only [hs, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases o <;> simp (config := { decide := true }) [ExteriorBosonizationHopfAlgebras.tensor, numbered,
    relTensor, indexEquiv, finProdFinEquiv, card, sign, smul_eq_C_mul] <;> ring

theorem main (F : Type) [Field F] :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.ExteriorBosonizationHopfAlgebras.basis 1 F) (Catalogue.ExteriorBosonizationHopfAlgebras.basis 1 F) (Catalogue.ExteriorBosonizationHopfAlgebras.basis 1 F) (Catalogue.exteriorBosonizationCommutator 1 F)) ≤ 9 := by
  rw [comm_eq]
  have h0 := StraightLine.Reaches.inputs (F := F) (n := 2 ^ (1 + 1) + 2 ^ (1 + 1)) StraightLine.Costs.total
  have h1 := h0.add
    (Set.mem_range_self (2 : Fin (2 ^ (1 + 1) + 2 ^ (1 + 1))))
    (Set.mem_range_self (2 : Fin (2 ^ (1 + 1) + 2 ^ (1 + 1))))
  have h2 := h1.add
    (Set.mem_insert_of_mem _ (Set.mem_range_self (6 : Fin (2 ^ (1 + 1) + 2 ^ (1 + 1)))))
    (Set.mem_insert_of_mem _ (Set.mem_range_self (6 : Fin (2 ^ (1 + 1) + 2 ^ (1 + 1)))))
  have h3 := h2.mul
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (7 : Fin (2 ^ (1 + 1) + 2 ^ (1 + 1))))))
  have h4 := h3.mul
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (3 : Fin (2 ^ (1 + 1) + 2 ^ (1 + 1)))))))
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h5 := h4.mul
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (5 : Fin (2 ^ (1 + 1) + 2 ^ (1 + 1))))))))
  have h6 := h5.mul
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (1 : Fin (2 ^ (1 + 1) + 2 ^ (1 + 1)))))))))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  have h7 := h6.sub
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have h8 := h7.sub
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h9 := h8.sub
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))
  have hc := h9.computableWithin
    (f := ![0, 2 * X 2 * X 7 - 2 * X 3 * X 6, 0, 2 * X 2 * X 5 - 2 * X 1 * X 6]) (fun k => by
    fin_cases k
    · show (0 : MvPolynomial (Fin (2 ^ (1 + 1) + 2 ^ (1 + 1))) F) ∈ _
      convert (Set.mem_insert _ _) using 1
      ring
    · show (2 * X 2 * X 7 - 2 * X 3 * X 6 : MvPolynomial (Fin (2 ^ (1 + 1) + 2 ^ (1 + 1))) F) ∈ _
      convert (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) using 1
      ring
    · show (0 : MvPolynomial (Fin (2 ^ (1 + 1) + 2 ^ (1 + 1))) F) ∈ _
      convert (Set.mem_insert _ _) using 1
      ring
    · show (2 * X 2 * X 5 - 2 * X 1 * X 6 : MvPolynomial (Fin (2 ^ (1 + 1) + 2 ^ (1 + 1))) F) ∈ _
      convert (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) using 1
      ring)
  exact (Nat.sInf_le hc).trans (by simp [StraightLine.Costs.total])

end ExteriorBosonizationHopfAlgebras.R015204