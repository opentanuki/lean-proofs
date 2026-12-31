import Catalogue.CliffordAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Complexity.StraightLine
import OpenTanuki.Catalogue.ProgramBuilder
import OpenTanuki.Bilinear.Coordinates

/-! The coordinates of the blades of `Cl_{1,1}` are a signed permutation of those of the split quaternions, and squaring is carried along. Moving the inputs and outputs of an eleven-operation program for split-quaternion squaring by this permutation, with signs absorbed into its subtractions, gives a program of the same cost for squaring in `Cl_{1,1}`. -/

namespace CliffordAlgebras.R013511
open OpenTanuki Catalogue MvPolynomial StraightLine

/-- The structure constants of `Cl_{1,1}` in the basis of blades. -/
def clTable : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]], ![![0, 0, 1, 0], ![0, 0, 0, -1], ![-1, 0, 0, 0], ![0, 1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, -1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0]]]

/-- The structure constants of `Cl_{p,q}` over a commutative ring are the casts of the integer
ones. -/
theorem tensor_cast (p q : ℕ) (R : Type) [CommRing R] :
    CliffordAlgebras.tensor p q R =
      fun a b c => ((CliffordAlgebras.tensor p q ℤ a b c : ℤ) : R) := by
  funext a b c
  simp only [CliffordAlgebras.tensor, CliffordAlgebras.sign]
  split_ifs <;> simp

theorem cl_eq (R : Type) [CommRing R] :
    CliffordAlgebras.tensor 1 1 R = fun a b c => ((clTable a b c : ℤ) : R) := by
  have h : ∀ a b c, CliffordAlgebras.tensor 1 1 ℤ a b c = clTable a b c := by decide +kernel
  rw [tensor_cast]
  funext a b c
  rw [h]

theorem squaring_apply (R : Type) [CommRing R] (o : Fin 4) :
    cliffordSquaring 1 1 R o = ∑ i, ∑ j, C (((clTable i j o : ℤ) : R)) * X i * X j := by
  simp only [cliffordSquaring, diagonalPolynomial]
  simp only [show bilinearTensor (CliffordAlgebras.basis 1 1 R) (CliffordAlgebras.basis 1 1 R)
      (CliffordAlgebras.basis 1 1 R) (LinearMap.mul R (CliffordAlgebras 1 1 R)) =
      CliffordAlgebras.tensor 1 1 R from StructAlg.structureTensor_basis, cl_eq]
  rfl

-- one list of simp lemmas serves every output, and not every output needs all of them
set_option linter.unusedSimpArgs false in
theorem main (R : Type) [CommRing R] :
    OpenTanuki.StraightLine.totalComplexity (Catalogue.cliffordSquaring 1 1 R) ≤ 11 := by
  have h1 := (Reaches.inputs (F := R) (n := 4) Costs.total).smul (2 : R) ⟨0, rfl⟩
  have h2 := h1.sub (Set.mem_insert_of_mem _ ⟨0, rfl⟩) (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
  have h3 := h2.add (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨3, rfl⟩)) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨2, rfl⟩))
  have h4 := h3.sub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨3, rfl⟩))) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨2, rfl⟩)))
  have h5 := h4.mul (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨2, rfl⟩))))
  have h6 := h5.mul (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩)))))
  have h7 := h6.mul (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨3, rfl⟩))))))
  have h8 := h7.mul (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))
  have h9 := h8.mul (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
  have h10 := h9.add (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)
  have h11 := h10.add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
  refine Nat.sInf_le (h11.computableWithin fun k => ?_) |>.trans (le_of_eq rfl)
  fin_cases k
  · convert (Set.mem_insert _ _) using 1
    simp [squaring_apply, Fin.sum_univ_succ, clTable, smul_eq_C_mul, map_ofNat, map_neg]
    ring
  · convert (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))) using 1
    simp [squaring_apply, Fin.sum_univ_succ, clTable, smul_eq_C_mul, map_ofNat, map_neg]
    ring
  · convert (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))) using 1
    simp [squaring_apply, Fin.sum_univ_succ, clTable, smul_eq_C_mul, map_ofNat, map_neg]
    ring
  · convert (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))) using 1
    simp [squaring_apply, Fin.sum_univ_succ, clTable, smul_eq_C_mul, map_ofNat, map_neg]
    ring

end CliffordAlgebras.R013511