import Catalogue.QuaternionGroupAlgebra
import Mathlib.Algebra.Field.ZMod

/-! Checks of the definitions of O000359, M001281, and M001282 against the records, with values
computed outside Lean from the records' text: the multiplication table of
`1, i, j, k, -1, -i, -j, -k` from quaternion arithmetic, and the values of the Fourier transform
over `ZMod 3` with `a = b = 1` and over `ZMod 5` with `a = 2, b = 0` (where `a^2 + b^2 = -1`),
the multiplicativity of its factors, and the transform of `∑ t, (t + 1) e_t`. -/

namespace Catalogue.Tests.QuaternionGroupAlgebra

open Catalogue OpenTanuki Module

/-- The multiplication table of `Q_8` in the order `1, i, j, k, -1, -i, -j, -k`. -/
def table8 : Fin 8 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7], ![1, 4, 3, 6, 5, 0, 7, 2], ![2, 7, 4, 1, 6, 3, 0, 5],
    ![3, 2, 5, 4, 7, 6, 1, 0], ![4, 5, 6, 7, 0, 1, 2, 3], ![5, 0, 7, 2, 1, 4, 3, 6],
    ![6, 3, 0, 5, 2, 7, 4, 1], ![7, 6, 1, 0, 3, 2, 5, 4]]

/-- The products of the listed elements of `Q_8` follow `table8`. -/
theorem element_table : ∀ s t, QuaternionGroupAlgebra.element s * QuaternionGroupAlgebra.element t =
    QuaternionGroupAlgebra.element (table8 s t) := by
  decide

example (R : Type*) [CommRing R] (s t : Fin 8) :
    quaternionGroupAlgebraMultiplication R (QuaternionGroupAlgebra.basis R s)
        (QuaternionGroupAlgebra.basis R t) = QuaternionGroupAlgebra.basis R (table8 s t) := by
  simp only [quaternionGroupAlgebraMultiplication, LinearMap.mul_apply',
    QuaternionGroupAlgebra.basis_apply, MonoidAlgebra.single_mul_single, one_mul, element_table]

/-- The basis elements `e_{-1}` and `-e_1` are different. -/
example : QuaternionGroupAlgebra.basis ℤ 4 ≠ -QuaternionGroupAlgebra.basis ℤ 0 := by
  intro h
  have := congrArg (fun x => (QuaternionGroupAlgebra.basis ℤ).repr x 4) h
  simp at this

/-! The Fourier transform over `ZMod 3` with `a = b = 1`. -/

/-- `3` is prime. -/
instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- `5` is prime. -/
instance : Fact (Nat.Prime 5) := ⟨by decide⟩


/-- `a = b = 1` satisfy `a^2 + b^2 = -1` in `ZMod 3`. -/
theorem hab3 : (1 : ZMod 3) ^ 2 + 1 ^ 2 = -1 := by decide

/-- `2 ≠ 0` in `ZMod 3`. -/
theorem two3 : (2 : ZMod 3) ≠ 0 := by decide

/-- The values of the characters `χ_{1,1}, χ_{1,-1}, χ_{-1,1}, χ_{-1,-1}` over `ZMod 3`. -/
def chi3 : Fin 4 → Fin 8 → ZMod 3 :=
  ![![1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 2, 2, 1, 1, 2, 2], ![1, 2, 1, 2, 1, 2, 1, 2],
    ![1, 2, 2, 1, 1, 2, 2, 1]]

/-- The values of `ρ` over `ZMod 3` with `a = b = 1`. -/
def rho3 : Fin 8 → Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  ![!![1, 0; 0, 1], !![1, 1; 1, 2], !![0, 1; 2, 0], !![2, 1; 1, 1], !![2, 0; 0, 2],
    !![2, 2; 2, 1], !![0, 2; 1, 0], !![1, 2; 2, 2]]

example : ∀ (l : Fin 4) (t : Fin 8), quaternionGroupFourierTransform (ZMod 3) 1 1 hab3 two3
    (QuaternionGroupAlgebra.basis (ZMod 3) t) (Fin.castSucc l) ⟨0, by decide +revert⟩
      ⟨0, by decide +revert⟩ = chi3 l t := by
  intro l t
  rw [quaternionGroupFourierTransform_basis]
  revert l t
  decide

/-- The values of `ρ` over `ZMod 3` are the matrices `rho3`. -/
theorem factorValue3 (t : Fin 8) :
    @Eq (Matrix (Fin 2) (Fin 2) (ZMod 3)) (QuaternionGroupAlgebra.factorValue 1 1 4 t) (rho3 t) := by
  rw [QuaternionGroupAlgebra.factorValue_four]
  revert t
  decide

example (t : Fin 8) : @Eq (Matrix (Fin 2) (Fin 2) (ZMod 3)) (quaternionGroupFourierTransform (ZMod 3) 1 1
    hab3 two3 (QuaternionGroupAlgebra.basis (ZMod 3) t) 4) (rho3 t) := by
  rw [quaternionGroupFourierTransform_basis]
  exact factorValue3 t

/-- The characters and `ρ` are multiplicative on `Q_8`. -/
example : (∀ l s t, chi3 l (table8 s t) = chi3 l s * chi3 l t) ∧
    ∀ s t, rho3 (table8 s t) = rho3 s * rho3 t := by
  decide

/-- The transform of `∑ t, (t + 1) e_t` over `ZMod 3`: the characters give `0, 1, 2, 0` and `ρ`
gives `(2 0; 2 2)`. -/
example : let x := ∑ t : Fin 8, ((t : ℕ) + 1 : ZMod 3) • QuaternionGroupAlgebra.basis (ZMod 3) t
    (∀ l : Fin 4, quaternionGroupFourierTransform (ZMod 3) 1 1 hab3 two3 x (Fin.castSucc l)
      ⟨0, by decide +revert⟩ ⟨0, by decide +revert⟩ = ![0, 1, 2, 0] l) ∧
    @Eq (Matrix (Fin 2) (Fin 2) (ZMod 3)) (quaternionGroupFourierTransform (ZMod 3) 1 1 hab3 two3 x 4)
      !![2, 0; 2, 2] := by
  intro x
  simp only [x, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply,
    Matrix.smul_apply, quaternionGroupFourierTransform_basis]
  refine ⟨?_, ?_⟩
  · decide
  · rw [Finset.sum_congr rfl fun t _ => congrArg (_ • ·) (factorValue3 t)]
    change ∑ t : Fin 8, ((t : ℕ) + 1 : ZMod 3) • rho3 t = !![2, 0; 2, 2]
    decide

/-! The Fourier transform over `ZMod 5` with `a = 2` and `b = 0`, the analogue of the complex
specialization `a = i`, `b = 0`. -/

/-- `a = 2` and `b = 0` satisfy `a^2 + b^2 = -1` in `ZMod 5`. -/
theorem hab5 : (2 : ZMod 5) ^ 2 + 0 ^ 2 = -1 := by decide

/-- `2 ≠ 0` in `ZMod 5`. -/
theorem two5 : (2 : ZMod 5) ≠ 0 := by decide

/-- The values of `ρ` over `ZMod 5` with `a = 2`, `b = 0`. -/
def rho5 : Fin 8 → Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  ![!![1, 0; 0, 1], !![2, 0; 0, 3], !![0, 1; 4, 0], !![0, 2; 2, 0], !![4, 0; 0, 4],
    !![3, 0; 0, 2], !![0, 4; 1, 0], !![0, 3; 3, 0]]

/-- The values of `ρ` over `ZMod 5` are the matrices `rho5`. -/
theorem factorValue5 (t : Fin 8) :
    @Eq (Matrix (Fin 2) (Fin 2) (ZMod 5)) (QuaternionGroupAlgebra.factorValue 2 0 4 t) (rho5 t) := by
  rw [QuaternionGroupAlgebra.factorValue_four]
  revert t
  decide

example (t : Fin 8) : @Eq (Matrix (Fin 2) (Fin 2) (ZMod 5)) (quaternionGroupFourierTransform (ZMod 5) 2 0
    hab5 two5 (QuaternionGroupAlgebra.basis (ZMod 5) t) 4) (rho5 t) := by
  rw [quaternionGroupFourierTransform_basis]
  exact factorValue5 t

example : ∀ s t, rho5 (table8 s t) = rho5 s * rho5 t := by
  decide

end Catalogue.Tests.QuaternionGroupAlgebra
