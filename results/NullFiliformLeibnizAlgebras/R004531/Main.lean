import Mathlib.Basic.Complex.Basic
import Catalogue.NullFiliformLeibnizAlgebras
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.IntTables

namespace NullFiliformLeibnizAlgebras.R004531
open OpenTanuki Catalogue

/-- Outputs with private monomials give a lower bound. -/
theorem priv_le {F : Type} [Field F] {m n k : ℕ} (T : Tensor m n k F) {d : ℕ} (s : Fin d → Fin k)
    (i : Fin d → Fin m) (j : Fin d → Fin n) (hz : ∀ a b, a ≠ b → T (i a) (j a) (s b) = 0)
    (hnz : ∀ a, T (i a) (j a) (s a) ≠ 0) : d ≤ StraightLine.totalComplexity T.bilinearPolynomial :=
  T.le_totalComplexity_of_linearIndependent s (T.linearIndependent_bilinearPolynomial s i j hz hnz)

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    (n - 1) ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.NullFiliformLeibnizAlgebras.basis n ℂ) (Catalogue.NullFiliformLeibnizAlgebras.basis n ℂ) (Catalogue.NullFiliformLeibnizAlgebras.basis n ℂ) (Catalogue.nullFiliformLeibnizMultiplication n ℂ)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [Catalogue.nullFiliformLeibnizMultiplication, NullFiliformLeibnizAlgebras.basis,
    coordinatePolynomialsIn_mul, StructAlg.structureTensor_basis,
    NullFiliformLeibnizAlgebras.tensor_eq_nullFiliform]
  have h := priv_le (Tensor.nullFiliform ℂ (k + 2)) (d := k + 1) (fun a => a.succ)
    (fun a => a.castSucc) (fun _ => 0) (fun a b hab => ?_) (fun a => ?_)
  · omega
  · simp only [Tensor.nullFiliform, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, true_and,
      add_left_inj, ite_eq_right_iff, one_ne_zero, imp_false]
    exact fun h => hab (Fin.ext h.symm)
  · simp [Tensor.nullFiliform]

end NullFiliformLeibnizAlgebras.R004531