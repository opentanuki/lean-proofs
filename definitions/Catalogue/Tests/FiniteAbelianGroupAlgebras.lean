import Catalogue.FiniteAbelianGroupAlgebras

/-! Checks of the definitions of O000356, M001261, and M001262 against the records, with values
computed outside Lean from the records' formulas for the sizes `(2, 3)`: the lexicographic order
of the index vectors, the products `e_a e_b = e_{a+b}`, a convolution
`z_c = ∑ a, x_a y_{c - a}`, and a Fourier transform over `ZMod 7` with the roots `(6, 2)`; and the
lexicographic numbering for the sizes `(2, 2, 3)`. -/

namespace Catalogue.Tests.FiniteAbelianGroupAlgebras

open Catalogue OpenTanuki Module

/-- The sizes `(2, 3)`. -/
abbrev n23 : Fin 2 → ℕ := ![2, 3]

/-- The sizes `(2, 3)` are positive. -/
instance (i : Fin 2) : NeZero (n23 i) := ⟨by fin_cases i <;> decide⟩

/-- The group for the sizes `(2, 3)` has order `6`. -/
theorem card23 : ∏ i, n23 i = 6 := by decide

/-- The number `t < 6` as an index of the basis for the sizes `(2, 3)`. -/
abbrev e23 (t : Fin 6) : Fin (∏ i, n23 i) := Fin.cast card23.symm t

/-- The index vectors for the sizes `(2, 3)` in lexicographic order. -/
example : ∀ (t : Fin 6) (i : Fin 2), ((FiniteAbelianGroupAlgebras.index 2 n23).symm (e23 t) i : ℕ) =
    ![![0, 0], ![0, 1], ![0, 2], ![1, 0], ![1, 1], ![1, 2]] t i := by
  decide

/-- The numbers of `(1, 0, 2)` and `(0, 1, 1)` for the sizes `(2, 2, 3)` are `8` and `4`. -/
example : (FiniteAbelianGroupAlgebras.index 3 ![2, 2, 3]
      (fun i => ⟨![1, 0, 2] i, by fin_cases i <;> decide⟩) : ℕ) = 8 ∧
    (FiniteAbelianGroupAlgebras.index 3 ![2, 2, 3]
      (fun i => ⟨![0, 1, 1] i, by fin_cases i <;> decide⟩) : ℕ) = 4 := by
  decide

/-- The multiplication table `e_a e_b = e_{a+b}` for the sizes `(2, 3)`. -/
def table23 : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![1, 2, 0, 4, 5, 3], ![2, 0, 1, 5, 3, 4], ![3, 4, 5, 0, 1, 2],
    ![4, 5, 3, 1, 2, 0], ![5, 3, 4, 2, 0, 1]]

/-- The sums of the listed index vectors follow `table23`. -/
theorem index_table23 : ∀ s t, (FiniteAbelianGroupAlgebras.index 2 n23).symm (e23 s) +
    (FiniteAbelianGroupAlgebras.index 2 n23).symm (e23 t) =
      (FiniteAbelianGroupAlgebras.index 2 n23).symm (e23 (table23 s t)) := by
  decide

example (R : Type*) [CommRing R] (s t : Fin 6) :
    multidimensionalCyclicConvolution 2 n23 R (FiniteAbelianGroupAlgebras.basis 2 n23 R (e23 s))
        (FiniteAbelianGroupAlgebras.basis 2 n23 R (e23 t)) =
      FiniteAbelianGroupAlgebras.basis 2 n23 R (e23 (table23 s t)) := by
  simp only [multidimensionalCyclicConvolution, LinearMap.mul_apply',
    FiniteAbelianGroupAlgebras.basis_apply, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add,
    index_table23]

/-- The convolution of `(1, …, 6)` and `(7, …, 12)` is `(215, 215, 209, 188, 188, 182)`. -/
example : ∀ t : Fin 6, (structureTensor (FiniteAbelianGroupAlgebras.basis 2 n23 ℤ)).eval
    (fun s => ![1, 2, 3, 4, 5, 6] (Fin.cast card23 s)) (fun s => ![7, 8, 9, 10, 11, 12] (Fin.cast card23 s))
      (e23 t) = ![215, 215, 209, 188, 188, 182] t := by
  rw [FiniteAbelianGroupAlgebras.basis, structureTensor_monoidAlgebra]
  decide

/-! The Fourier transform over `ZMod 7` with the principal roots `ω_1 = 6 = -1` and `ω_2 = 2`. -/

/-- `6` and `2` are principal roots of unity of orders `2` and `3` in `ZMod 7`. -/
theorem principal : ∀ i, IsPrincipalRoot (![6, 2] i : ZMod 7) (n23 i) := by
  intro i
  fin_cases i
  · exact ⟨by decide, fun l h1 h2 => by
      have h2' : l < 2 := h2
      interval_cases l
      decide⟩
  · exact ⟨by decide, fun l h1 h2 => by
      have h2' : l < 3 := h2
      interval_cases l <;> decide⟩

example : ∀ t : Fin 6, multidimensionalDiscreteFourierTransform 2 n23 (ZMod 7) ![6, 2] principal
    ((FiniteAbelianGroupAlgebras.basis 2 n23 (ZMod 7)).equivFun.symm
      (fun s => ![1, 2, 3, 4, 5, 6] (Fin.cast card23 s))) (e23 t) = ![0, 6, 2, 5, 0, 0] t := by
  simp only [multidimensionalDiscreteFourierTransform, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearEquiv.apply_symm_apply, Matrix.mulVecLin_apply]
  decide

end Catalogue.Tests.FiniteAbelianGroupAlgebras
