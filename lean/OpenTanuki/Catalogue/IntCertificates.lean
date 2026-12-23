import OpenTanuki.Catalogue.IntTables
import OpenTanuki.Catalogue.StructuredProducts

/-! Independence of selected outputs of a bilinear map with integer coefficients, certified by an
integer matrix. Selected outputs `s a` and monomials `(i b, j b)` give a square matrix of
coefficients `M a b`. An integer matrix `N` with `M N = D · 1` shows that the selected outputs
are linearly independent over every field in which `D` is nonzero, and so bounds the number of
products and of operations from below. -/

namespace OpenTanuki

open Finset StraightLine

namespace Tensor

variable {m n k : ℕ}

/-- Over every field in which `D` is nonzero, `d` selected outputs of a bilinear map with integer
coefficients are linearly independent when their coefficient matrix at `d` monomials has a right
inverse up to the factor `D`. -/
theorem linearIndependent_of_intCertificate (F : Type*) [Field F] (Tz : Tensor m n k ℤ)
    (T : Tensor m n k F) (hT : ∀ i j o, T i j o = (Tz i j o : F)) {d : ℕ} (s : Fin d → Fin k)
    (i : Fin d → Fin m) (j : Fin d → Fin n) (N : Matrix (Fin d) (Fin d) ℤ) (D : ℤ)
    (hD : (D : F) ≠ 0)
    (hMN : ∀ a c, ∑ b, Tz (i b) (j b) (s a) * N b c = if a = c then D else 0) :
    LinearIndependent F fun a => T.bilinearPolynomial (s a) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcol (b : Fin d) : ∑ a, g a * (Tz (i b) (j b) (s a) : F) = 0 := by
    have he := congrArg
      (MvPolynomial.aeval (Fin.append (Pi.single (i b) (1 : F)) (Pi.single (j b) (1 : F)))) hg
    simp only [map_sum, map_smul, aeval_bilinearPolynomial, map_zero] at he
    rw [← he]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Tensor.eval, Pi.single_apply, hT, smul_eq_mul]
  intro c
  have hsum : ∑ b, (∑ a, g a * (Tz (i b) (j b) (s a) : F)) * (N b c : F) = 0 := by
    simp only [hcol, zero_mul, Finset.sum_const_zero]
  simp only [Finset.sum_mul] at hsum
  rw [Finset.sum_comm] at hsum
  have hrow (a : Fin d) : ∑ b, g a * (Tz (i b) (j b) (s a) : F) * (N b c : F) =
      g a * (if a = c then (D : F) else 0) := by
    have h := congrArg (fun z : ℤ => (z : F)) (hMN a c)
    simp only [Int.cast_sum, Int.cast_mul, apply_ite (Int.cast : ℤ → F), Int.cast_zero] at h
    rw [← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp only [hrow, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  exact (mul_eq_zero.mp hsum).resolve_right hD

end Tensor

namespace Structured

/-- Over every field in which `D` is nonzero, a product of structured matrices needs at least
`d` operations when the coefficient matrix of `d` selected outputs at `d` monomials has an integer
right inverse up to the factor `D`. -/
theorem le_totalComplexity_productTensor_of_certificate (F : Type*) [Field F] {n q p : ℕ}
    (P : List (Fin n × Fin q)) (σ : ℤ) (Q : List (Fin q × Fin p)) (τ : ℤ)
    (O : List (Fin n × Fin p)) {d : ℕ} (s i j : Fin d → ℕ)
    (hr : ∀ a, i a < P.length ∧ j a < Q.length ∧ s a < O.length)
    (N : Matrix (Fin d) (Fin d) ℤ) (D : ℤ) (hD : (D : F) ≠ 0)
    (hMN : ∀ a c, ∑ b, productEntry P σ Q τ O (i b) (j b) (s a) * N b c =
      if a = c then D else 0) :
    d ≤ StraightLine.totalComplexity (productTensor F P σ Q τ O).bilinearPolynomial := by
  refine Tensor.le_totalComplexity_of_linearIndependent _ (fun a => ⟨s a, (hr a).2.2⟩)
    (Tensor.linearIndependent_of_intCertificate F (productTensor ℤ P σ Q τ O) _
      (productTensor_apply_eq_cast F P σ Q τ O) _ (fun a => ⟨i a, (hr a).1⟩)
      (fun a => ⟨j a, (hr a).2.1⟩) N D hD fun a c => ?_)
  rw [← hMN a c]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← productEntry_eq]

end Structured

end OpenTanuki
