import Catalogue.MatrixAlgebras
import OpenTanuki.Bilinear.Quantities

namespace MatrixAlgebras.R000152
open OpenTanuki Catalogue

theorem main (R : Type) [Field R] (m p : ℕ) (hchar2 : (2 : R) ≠ 0) :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.matrixMultiplication R m 2 p)) ≤ (m * p + m + p - 1) := by
  rw [quadraticComplexity_bilinearPolynomials_of_eval _ _ fun _ _ => rfl]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (StraightLine.quadraticComplexity_le ⟨Fin.elim0, Fin.elim0, fun t => t.elim0,
      fun t => t.elim0, fun k => by simp at k; exact k.elim0⟩).trans (Nat.zero_le _)
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact (StraightLine.quadraticComplexity_le ⟨Fin.elim0, Fin.elim0, fun t => t.elim0,
      fun t => t.elim0, fun k => by simp at k; exact k.elim0⟩).trans (Nat.zero_le _)
  let _ : Invertible (2 : R) := invertibleOfNonzero hchar2
  exact StraightLine.quadraticComplexity_matMul_waksman_le R m 2 p _ hm hp rfl (by simp)

end MatrixAlgebras.R000152