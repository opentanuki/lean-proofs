import Mathlib.Basic.Real.Basic
import Catalogue.JordanAlgebrasComplexHermitianMatrices
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import Catalogue.Properties.JordanAlgebrasComplexHermitianMatrices

namespace JordanAlgebrasComplexHermitianMatrices.R004557
open OpenTanuki Catalogue

/-- In an algebra with a two-sided identity the coordinates of the product are linearly
independent, so every program performs at least one operation per coordinate. -/
theorem unital_le {F : Type} [Field F] {A : Type} [NonUnitalNonAssocRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] {d : ℕ} (b : Module.Basis (Fin d) F A)
    (h : _root_.IsUnital A) :
    d ≤ StraightLine.totalComplexity (coordinatePolynomialsIn b b b (LinearMap.mul F A)) := by
  obtain ⟨e, he⟩ := @IsUnital.isUnital A _ h
  have hli : LinearIndependent F fun k => (structureTensor b).bilinearPolynomial (id k) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h1 := congrArg (MvPolynomial.eval (Fin.append (b.repr e) (Finsupp.single j (1 : F)))) hg
    have h2 : ∀ k, MvPolynomial.eval (Fin.append (b.repr e) (Finsupp.single j (1 : F)))
        ((structureTensor b).bilinearPolynomial k) = if j = k then 1 else 0 := by
      intro k
      have h3 := eval_coordinatePolynomialsIn b b b (LinearMap.mul F A) e (b j) k
      rw [Module.Basis.repr_self, LinearMap.mul_apply', (he (b j)).1, Module.Basis.repr_self,
        Finsupp.single_apply] at h3
      exact h3
    simp only [map_sum, MvPolynomial.smul_eval, map_zero, id, h2] at h1
    simpa using h1
  rw [coordinatePolynomialsIn_mul]
  exact Tensor.le_totalComplexity_of_linearIndependent _ id hli


theorem main (n : ℕ) (h_n : 4 ≤ n) :
    (n ^ 2) ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.JordanAlgebrasComplexHermitianMatrices.basis n ℝ) (Catalogue.JordanAlgebrasComplexHermitianMatrices.basis n ℝ) (Catalogue.JordanAlgebrasComplexHermitianMatrices.basis n ℝ) (Catalogue.hermitianMatrixJordanProduct n ℝ)) := by
  have _hn := h_n
  rw [Catalogue.hermitianMatrixJordanProduct, sq]
  exact unital_le _ (JordanAlgebrasComplexHermitianMatrices.isUnital n ℝ two_ne_zero)

end JordanAlgebrasComplexHermitianMatrices.R004557