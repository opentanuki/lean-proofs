import Catalogue.SplitQuaternions

/-! Checks of the split-quaternion definitions against the records O000310, M001045, M001046,
M001047, M001048, and M001049. The expected values come from the multiplication table of the record
(`i^2 = -1`, `j^2 = k^2 = 1`, `ij = k`, `jk = -i`, `ki = j`, reversed products negated), written out
outside Lean, a product at a sample point, the formula of the square, the conjugation at a sample
point and on `i`, `q q̄ = N(q)`, and `q q⁻¹ = 1` for the generic element. -/

namespace Catalogue.Tests.SplitQuaternions

open Catalogue OpenTanuki MvPolynomial Quaternion

/-! The structure constants in the basis `1, i, j, k`. -/

example (R : Type*) [CommRing R] : structureTensor (SplitQuaternions.basis R) = fun a b c =>
    ((![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 1, 0, 0],
      ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]], ![![0, 0, 1, 0], ![0, 0, 0, -1],
      ![1, 0, 0, 0], ![0, -1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0],
      ![1, 0, 0, 0]]] : Fin 4 → Fin 4 → Fin 4 → ℤ) a b c : R) := by
  funext i j k
  rw [structureTensor_apply, SplitQuaternions.basis, QuaternionAlgebra.coe_basisOneIJK_repr]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [QuaternionAlgebra.basisOneIJK]

/-! A product at a sample point. -/

example : splitQuaternionMultiplication ℤ ⟨2, -1, 3, 1⟩ ⟨1, 2, -1, 4⟩ = ⟨5, -10, 7, 4⟩ := by
  ext <;> simp [splitQuaternionMultiplication]

/-! Squaring is `(a^2 - b^2 + c^2 + d^2) + 2ab i + 2ac j + 2ad k`. -/

example (R : Type*) [CommRing R] : splitQuaternionSquaring R =
    ![X 0 ^ 2 - X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2, 2 * X 0 * X 1, 2 * X 0 * X 2, 2 * X 0 * X 3] := by
  funext k
  fin_cases k <;>
    simp [splitQuaternionSquaring, diagonalPolynomial, bilinearTensor, Fin.sum_univ_four,
      SplitQuaternions.basis, QuaternionAlgebra.basisOneIJK] <;> ring

/-! Conjugation negates the imaginary coordinates, at a sample point and on the basis element `i`. -/

example : splitQuaternionConjugation ℤ ⟨2, -1, 3, 1⟩ = ⟨2, 1, -3, -1⟩ := by
  ext <;> simp [splitQuaternionConjugation]

example (R : Type*) [CommRing R] :
    splitQuaternionConjugation R (SplitQuaternions.basis R 1) = -SplitQuaternions.basis R 1 := by
  ext <;> simp [splitQuaternionConjugation, SplitQuaternions.basis, QuaternionAlgebra.basisOneIJK]

/-! Conjugation and the norm: `q q̄ = N(q) = a^2 + b^2 - c^2 - d^2`. -/

example (R : Type*) [CommRing R] (a b c d : R) :
    (⟨a, b, c, d⟩ * splitQuaternionConjugation R ⟨a, b, c, d⟩ : SplitQuaternions R) =
      ⟨eval ![a, b, c, d] (splitQuaternionNorm R 0), 0, 0, 0⟩ := by
  ext <;> simp [splitQuaternionConjugation, splitQuaternionNorm] <;> ring

example : eval ![2, -1, 3, 1] (splitQuaternionNorm ℤ 0) = -5 := by
  simp [splitQuaternionNorm]

/-! The inverse: `q q⁻¹ = 1` for the generic split quaternion over the rational functions. -/

open StraightLine.Division (vars RatFun) in
example (F : Type*) [Field F] :
    (⟨vars 4 F 0, vars 4 F 1, vars 4 F 2, vars 4 F 3⟩ *
        ⟨splitQuaternionInverse F 0, splitQuaternionInverse F 1, splitQuaternionInverse F 2,
          splitQuaternionInverse F 3⟩ : SplitQuaternions (RatFun 4 F)) = 1 := by
  have hN : vars 4 F 0 ^ 2 + vars 4 F 1 ^ 2 - vars 4 F 2 ^ 2 - vars 4 F 3 ^ 2 ≠ 0 := by
    intro h
    have h' : (X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2 - X 3 ^ 2 : MvPolynomial (Fin 4) F) = 0 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 4) F) (RatFun 4 F)
      simpa [StraightLine.Division.vars] using h
    have := congrArg (eval ![1, 0, 0, 0]) h'
    simp at this
  ext <;> simp [splitQuaternionInverse] <;> field_simp <;> ring

end Catalogue.Tests.SplitQuaternions
