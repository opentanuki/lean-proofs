import Catalogue.MatrixAlgebras
import OpenTanuki.Bilinear.Quantities

namespace MatrixAlgebras.R000159
open OpenTanuki Catalogue

theorem main (R : Type) [Field R] (p : ℕ) (hchar2 : (2 : R) ≠ 0) :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.matrixMultiplication R 2 2 p)) ≤ (3 * p + 1) := by
  rw [quadraticComplexity_bilinearPolynomials_of_eval _ _ fun _ _ => rfl]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact (StraightLine.quadraticComplexity_le ⟨Fin.elim0, Fin.elim0, fun t => t.elim0,
      fun t => t.elim0, fun k => by simp at k; exact k.elim0⟩).trans (Nat.zero_le _)
  let _ : Invertible (2 : R) := invertibleOfNonzero hchar2
  exact StraightLine.quadraticComplexity_matMul_waksman_le R 2 2 p _ (by norm_num) hp rfl
    (by omega)

end MatrixAlgebras.R000159