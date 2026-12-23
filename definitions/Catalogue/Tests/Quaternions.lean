import Catalogue.Quaternions
import Mathlib.LinearAlgebra.CrossProduct

/-! Checks of the quaternion definitions against the records O000004, M000001, M000002, M000004,
M000005, M000006, M000007, M000008, M000009, M000010, M000012, M000035, and M000036. The
expected values come from the multiplication table of the object's page and from the records'
formulas, evaluated outside Lean. -/

namespace Catalogue.Tests.Quaternions

open Catalogue OpenTanuki MvPolynomial Quaternion


/-! The products of the basis elements `1, i, j, k`, against the multiplication table. -/

example (R : Type*) [CommRing R] :
    Quaternions.basis R 0 * Quaternions.basis R 0 = Quaternions.basis R 0 := by
  ext <;> simp [Quaternions.basis, QuaternionAlgebra.basisOneIJK]

example (R : Type*) [CommRing R] :
    Quaternions.basis R 0 * Quaternions.basis R 1 = Quaternions.basis R 1 := by
  ext <;> simp [Quaternions.basis, QuaternionAlgebra.basisOneIJK]

example (R : Type*) [CommRing R] :
    Quaternions.basis R 0 * Quaternions.basis R 2 = Quaternions.basis R 2 := by
  ext <;> simp [Quaternions.basis, QuaternionAlgebra.basisOneIJK]

example (R : Type*) [CommRing R] :
    Quaternions.basis R 0 * Quaternions.basis R 3 = Quaternions.basis R 3 := by
  ext <;> simp [Quaternions.basis, QuaternionAlgebra.basisOneIJK]

example (R : Type*) [CommRing R] :
    Quaternions.basis R 1 * Quaternions.basis R 0 = Quaternions.basis R 1 := by
  ext <;> simp [Quaternions.basis, QuaternionAlgebra.basisOneIJK]

example (R : Type*) [CommRing R] :
    Quaternions.basis R 1 * Quaternions.basis R 1 = -Quaternions.basis R 0 := by
  ext <;> simp [Quaternions.basis, QuaternionAlgebra.basisOneIJK]

example (R : Type*) [CommRing R] :
    Quaternions.basis R 1 * Quaternions.basis R 2 = Quaternions.basis R 3 := by
  ext <;> simp [Quaternions.basis, QuaternionAlgebra.basisOneIJK]

example (R : Type*) [CommRing R] :
    Quaternions.basis R 1 * Quaternions.basis R 3 = -Quaternions.basis R 2 := by
  ext <;> simp [Quaternions.basis, QuaternionAlgebra.basisOneIJK]

example (R : Type*) [CommRing R] :
    Quaternions.basis R 2 * Quaternions.basis R 0 = Quaternions.basis R 2 := by
  ext <;> simp [Quaternions.basis, QuaternionAlgebra.basisOneIJK]

example (R : Type*) [CommRing R] :
    Quaternions.basis R 2 * Quaternions.basis R 1 = -Quaternions.basis R 3 := by
  ext <;> simp [Quaternions.basis, QuaternionAlgebra.basisOneIJK]

example (R : Type*) [CommRing R] :
    Quaternions.basis R 2 * Quaternions.basis R 2 = -Quaternions.basis R 0 := by
  ext <;> simp [Quaternions.basis, QuaternionAlgebra.basisOneIJK]

example (R : Type*) [CommRing R] :
    Quaternions.basis R 2 * Quaternions.basis R 3 = Quaternions.basis R 1 := by
  ext <;> simp [Quaternions.basis, QuaternionAlgebra.basisOneIJK]

example (R : Type*) [CommRing R] :
    Quaternions.basis R 3 * Quaternions.basis R 0 = Quaternions.basis R 3 := by
  ext <;> simp [Quaternions.basis, QuaternionAlgebra.basisOneIJK]

example (R : Type*) [CommRing R] :
    Quaternions.basis R 3 * Quaternions.basis R 1 = Quaternions.basis R 2 := by
  ext <;> simp [Quaternions.basis, QuaternionAlgebra.basisOneIJK]

example (R : Type*) [CommRing R] :
    Quaternions.basis R 3 * Quaternions.basis R 2 = -Quaternions.basis R 1 := by
  ext <;> simp [Quaternions.basis, QuaternionAlgebra.basisOneIJK]

example (R : Type*) [CommRing R] :
    Quaternions.basis R 3 * Quaternions.basis R 3 = -Quaternions.basis R 0 := by
  ext <;> simp [Quaternions.basis, QuaternionAlgebra.basisOneIJK]

/-! Squaring: the record's formula `(a^2 - b^2 - c^2 - d^2) + 2ab i + 2ac j + 2ad k`. -/

example (R : Type*) [CommRing R] : quaternionSquaring R =
    ![X 0 ^ 2 - X 1 ^ 2 - X 2 ^ 2 - X 3 ^ 2, 2 * X 0 * X 1, 2 * X 0 * X 2, 2 * X 0 * X 3] := by
  funext k
  fin_cases k <;>
    simp [quaternionSquaring, diagonalPolynomial, bilinearTensor, Fin.sum_univ_four,
      Quaternions.basis, QuaternionAlgebra.basisOneIJK] <;> ring

/-- Squaring `1 + 2i + 3j + 4k` gives `-28 + 4i + 6j + 8k`. -/
example : (fun k => eval ![1, 2, 3, 4] (quaternionSquaring ℤ k)) = ![-28, 4, 6, 8] := by
  funext k
  fin_cases k <;>
    simp [quaternionSquaring, diagonalPolynomial, bilinearTensor, Fin.sum_univ_four,
      Quaternions.basis, QuaternionAlgebra.basisOneIJK]

/-! Conjugation negates the imaginary coordinates. -/

example (R : Type*) [CommRing R] (a b c d : R) :
    quaternionConjugation R ⟨a, b, c, d⟩ = ⟨a, -b, -c, -d⟩ := rfl

example (R : Type*) [CommRing R] (x : Quaternions R) : quaternionConjugation R x = star x := by
  ext <;> simp [quaternionConjugation]

/-! Addition is coordinatewise. -/

example : (fun k => eval ![1, 2, 3, 4, 5, 6, 7, 8] (quaternionAddition ℤ k)) = ![6, 8, 10, 12] := by
  funext k
  fin_cases k <;> simp [quaternionAddition]

/-! The squared norm is the real part of `x x̄`, whose imaginary part vanishes. -/

example : (⟨1, 2, 3, 4⟩ * star ⟨1, 2, 3, 4⟩ : ℍ[ℤ]) = ⟨30, 0, 0, 0⟩ := by
  ext <;> simp

example : eval ![1, 2, 3, 4] (quaternionNorm ℤ 0) = 30 := by
  simp [quaternionNorm]

/-! The dot product, the dot and cross products of pure quaternions, and the commutator, at
sample points. -/

example : quaternionDotProduct ℤ ⟨1, 2, 3, 4⟩ ⟨5, 6, 7, 8⟩ = ![70] := by
  ext k
  fin_cases k
  simp [quaternionDotProduct, quaternionConjugation, Quaternions.rePart]

example : pureQuaternionDotProduct ℤ ![1, 2, 3] ![4, 5, 6] = ![32] := by
  ext k
  fin_cases k
  simp [pureQuaternionDotProduct, Quaternions.ofPure, Quaternions.rePart]

example : pureQuaternionCrossProduct ℤ ![1, 2, 3] ![4, 5, 6] = ![-3, 6, -3] := by
  ext k
  fin_cases k <;> simp [pureQuaternionCrossProduct, Quaternions.ofPure, Quaternions.imPart]

example (R : Type*) [CommRing R] (u v : Fin 3 → R) :
    pureQuaternionCrossProduct R u v = crossProduct u v := by
  ext k
  fin_cases k <;>
    simp [pureQuaternionCrossProduct, Quaternions.ofPure, Quaternions.imPart, cross_apply] <;> ring

example : quaternionCommutator ℤ ⟨1, 2, 3, 4⟩ ⟨5, 6, 7, 8⟩ = ![-8, 16, -8] := by
  ext k
  fin_cases k <;> simp [quaternionCommutator, Quaternions.imPart]

/-! The rotation matrix of `1 + 2i + 3j + 4k` is the matrix of `v ↦ x v x̄` on pure quaternions. -/

example : (fun k => eval ![1, 2, 3, 4] (quaternionRotationMatrix ℤ k)) =
    vecOfMatrix !![-20, 4, 22; 20, -10, 20; 10, 28, 4] := by
  funext k
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp only [quaternionRotationMatrix, vecOfMatrix, Equiv.symm_apply_apply]
  fin_cases i <;> fin_cases j <;> simp

/-! The sandwich product of `1 + 2i + 3j + 4k` and `5i + 6j + 7k`. -/

example : (fun k => eval ![1, 2, 3, 4, 5, 6, 7] (quaternionSandwichProduct ℤ k)) =
    ![78, 180, 246] := by
  funext k
  fin_cases k <;>
    simp [quaternionSandwichProduct, quaternionConjugation, Quaternions.imPart]

/-! The inverse: `q q⁻¹ = 1` for the generic quaternion `q` over the rational functions. -/

open StraightLine.Division (vars RatFun) in
example (F : Type*) [Field F] :
    (⟨vars 4 F 0, vars 4 F 1, vars 4 F 2, vars 4 F 3⟩ *
        ⟨quaternionInverse F 0, quaternionInverse F 1, quaternionInverse F 2, quaternionInverse F 3⟩ :
      ℍ[RatFun 4 F]) = 1 := by
  have hN : vars 4 F 0 ^ 2 + vars 4 F 1 ^ 2 + vars 4 F 2 ^ 2 + vars 4 F 3 ^ 2 ≠ 0 := by
    intro h
    have h' : (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 : MvPolynomial (Fin 4) F) = 0 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 4) F) (RatFun 4 F)
      simpa [StraightLine.Division.vars] using h
    have := congrArg (eval ![1, 0, 0, 0]) h'
    simp at this
  ext <;> simp [quaternionInverse] <;> field_simp <;> ring

end Catalogue.Tests.Quaternions
