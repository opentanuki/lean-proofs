import Catalogue.DihedralGroupAlgebras
import Mathlib.Algebra.Field.ZMod

/-! Checks of the definitions of O000358 and M001280 against the records, with values computed
outside Lean from the records' formulas: the multiplication tables of `D_3` and `D_4` in the
order `e_1, e_r, …, e_{r^{N-1}}, e_s, …, e_{r^{N-1}s}` from
`r^a s^b · r^c s^{b'} = r^{a + (-1)^b c} s^{b + b'}`, the record's count
`2⌊N/2⌋ - ⌊(N-1)/2⌋ + 2` of factors, the values of the Fourier transform on the basis for `N = 3`
over `ZMod 7` with `ω = 2` and for `N = 4` over `ZMod 5` with `ω = 2`, the factor `ρ_2` for `N = 5`
over `ZMod 11` with `ω = 3`, and the multiplicativity of these factors. -/

namespace Catalogue.Tests.DihedralGroupAlgebras

open Catalogue OpenTanuki Module

/-- The multiplication table of `D_3` in the record's order. -/
def table3 : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![1, 2, 0, 4, 5, 3], ![2, 0, 1, 5, 3, 4], ![3, 5, 4, 0, 2, 1],
    ![4, 3, 5, 1, 0, 2], ![5, 4, 3, 2, 1, 0]]

/-- The multiplication table of `D_4` in the record's order. -/
def table4 : Fin 8 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7], ![1, 2, 3, 0, 5, 6, 7, 4], ![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 0, 1, 2, 7, 4, 5, 6], ![4, 7, 6, 5, 0, 3, 2, 1], ![5, 4, 7, 6, 1, 0, 3, 2],
    ![6, 5, 4, 7, 2, 1, 0, 3], ![7, 6, 5, 4, 3, 2, 1, 0]]

/-- The products of the listed elements of `D_3` follow `table3`. -/
theorem element_table3 : ∀ i j, DihedralGroupAlgebras.element 3 i * DihedralGroupAlgebras.element 3 j =
    DihedralGroupAlgebras.element 3 (table3 i j) := by
  decide

/-- The products of the listed elements of `D_4` follow `table4`. -/
theorem element_table4 : ∀ i j, DihedralGroupAlgebras.element 4 i * DihedralGroupAlgebras.element 4 j =
    DihedralGroupAlgebras.element 4 (table4 i j) := by
  decide

example (R : Type*) [CommRing R] (i j : Fin 6) :
    DihedralGroupAlgebras.basis 3 R i * DihedralGroupAlgebras.basis 3 R j =
      DihedralGroupAlgebras.basis 3 R (table3 i j) := by
  simp only [DihedralGroupAlgebras.basis_apply, MonoidAlgebra.single_mul_single, one_mul,
    element_table3]

example (R : Type*) [CommRing R] (i j : Fin 8) :
    DihedralGroupAlgebras.basis 4 R i * DihedralGroupAlgebras.basis 4 R j =
      DihedralGroupAlgebras.basis 4 R (table4 i j) := by
  simp only [DihedralGroupAlgebras.basis_apply, MonoidAlgebra.single_mul_single, one_mul,
    element_table4]

/-! The number of factors `c + t` is the record's `2⌊N/2⌋ - ⌊(N-1)/2⌋ + 2` for `1 ≤ N ≤ 12`. -/

example : ∀ N : Fin 12, DihedralGroupAlgebras.factorCount (N + 1) =
    2 * ((N + 1) / 2) - N / 2 + 2 := by
  decide

/-! The Fourier transform of `D_3` over `ZMod 7` with the primitive cube root of unity `ω = 2`. -/

/-- `7` is prime. -/
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- `5` is prime. -/
instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- `2` is a primitive cube root of unity in `ZMod 7`. -/
theorem prim3 : IsPrimitiveRoot (2 : ZMod 7) 3 :=
  (IsPrimitiveRoot.iff (by norm_num)).mpr ⟨by decide, fun l hl hl' => by interval_cases l <;> decide⟩

/-- `2` is a primitive fourth root of unity in `ZMod 5`. -/
theorem prim4 : IsPrimitiveRoot (2 : ZMod 5) 4 :=
  (IsPrimitiveRoot.iff (by norm_num)).mpr ⟨by decide, fun l hl hl' => by interval_cases l <;> decide⟩

/-- `2⁻¹ = 4` in `ZMod 7`. -/
theorem inv_two_seven : (2 : ZMod 7)⁻¹ = 4 :=
  ZMod.inv_eq_of_mul_eq_one 7 2 4 (by decide)

/-- `2⁻¹ = 3` in `ZMod 5`. -/
theorem inv_two_five : (2 : ZMod 5)⁻¹ = 3 :=
  ZMod.inv_eq_of_mul_eq_one 5 2 3 (by decide)

/-- `2N = 6` is nonzero in `ZMod 7`. -/
theorem ne3 : ((2 * 3 : ℕ) : ZMod 7) ≠ 0 := by decide

/-- `2N = 8` is nonzero in `ZMod 5`. -/
theorem ne4 : ((2 * 4 : ℕ) : ZMod 5) ≠ 0 := by decide

/-- For odd `N = 3` there are two characters and one two-dimensional representation. -/
example : DihedralGroupAlgebras.factorCount 3 = 3 ∧ DihedralGroupAlgebras.factorSize 3 ⟨0, by decide⟩ = 1 ∧
    DihedralGroupAlgebras.factorSize 3 ⟨1, by decide⟩ = 1 ∧
    DihedralGroupAlgebras.factorSize 3 ⟨2, by decide⟩ = 2 := by
  decide

/-- The character `χ_{1,-1}` on the basis of `ZMod 7[D_3]`. -/
example : ∀ t : Fin 6, dihedralGroupFourierTransform 3 (ZMod 7) 2 prim3 ne3
    (DihedralGroupAlgebras.basis 3 (ZMod 7) t) ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ =
      ![1, 1, 1, 6, 6, 6] t := by
  intro t
  rw [dihedralGroupFourierTransform_basis]
  revert t
  decide

/-- The values of `ρ_1` on the basis of `ZMod 7[D_3]`. -/
def rho3 : Fin 6 → Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  ![!![1, 0; 0, 1], !![2, 0; 0, 4], !![4, 0; 0, 2], !![0, 1; 1, 0], !![0, 2; 4, 0], !![0, 4; 2, 0]]

/-- The values of `ρ_1` for `N = 3` are the matrices `rho3`. -/
theorem twoDimRep3 (t : Fin 6) :
    DihedralGroupAlgebras.twoDimRep (2 : ZMod 7) 1 ((t : ℕ) % 3) ((t : ℕ) / 3) = rho3 t := by
  simp only [DihedralGroupAlgebras.twoDimRep, inv_two_seven]
  revert t
  decide

example (t : Fin 6) (i j : Fin (DihedralGroupAlgebras.factorSize 3 ⟨2, by decide⟩)) :
    dihedralGroupFourierTransform 3 (ZMod 7) 2 prim3 ne3 (DihedralGroupAlgebras.basis 3 (ZMod 7) t)
      ⟨2, by decide⟩ i j = rho3 t (Fin.cast (by decide) i) (Fin.cast (by decide) j) := by
  rw [dihedralGroupFourierTransform_basis,
    DihedralGroupAlgebras.factorValue_of_le _ _ _ _ _ (by decide), ← twoDimRep3]
  rfl

/-- `ρ_1` is multiplicative on `D_3`. -/
example : ∀ s t, rho3 (table3 s t) = rho3 s * rho3 t := by
  decide

/-! The Fourier transform of `D_4` over `ZMod 5` with the primitive fourth root of unity `ω = 2`:
four characters and one two-dimensional representation. -/

/-- The values of the characters `χ_{1,1}, χ_{1,-1}, χ_{-1,1}, χ_{-1,-1}` on the basis. -/
def chars4 : Fin 4 → Fin 8 → ZMod 5 :=
  ![![1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 4, 4, 4, 4], ![1, 4, 1, 4, 1, 4, 1, 4],
    ![1, 4, 1, 4, 4, 1, 4, 1]]

example : ∀ (l : Fin 4) (t : Fin 8), dihedralGroupFourierTransform 4 (ZMod 5) 2 prim4 ne4
    (DihedralGroupAlgebras.basis 4 (ZMod 5) t) ⟨l, lt_of_lt_of_le l.isLt (by decide)⟩ ⟨0, by decide +revert⟩
      ⟨0, by decide +revert⟩ = chars4 l t := by
  intro l t
  rw [dihedralGroupFourierTransform_basis]
  revert l t
  decide

/-- The characters are multiplicative on `D_4`. -/
example : ∀ l s t, chars4 l (table4 s t) = chars4 l s * chars4 l t := by
  decide

/-- The values of `ρ_1` on the basis of `ZMod 5[D_4]`. -/
def rho4 : Fin 8 → Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  ![!![1, 0; 0, 1], !![2, 0; 0, 3], !![4, 0; 0, 4], !![3, 0; 0, 2], !![0, 1; 1, 0],
    !![0, 2; 3, 0], !![0, 4; 4, 0], !![0, 3; 2, 0]]

/-- The values of `ρ_1` for `N = 4` are the matrices `rho4`. -/
theorem twoDimRep4 (t : Fin 8) :
    DihedralGroupAlgebras.twoDimRep (2 : ZMod 5) 1 ((t : ℕ) % 4) ((t : ℕ) / 4) = rho4 t := by
  simp only [DihedralGroupAlgebras.twoDimRep, inv_two_five]
  revert t
  decide

example (t : Fin 8) (i j : Fin (DihedralGroupAlgebras.factorSize 4 ⟨4, by decide⟩)) :
    dihedralGroupFourierTransform 4 (ZMod 5) 2 prim4 ne4 (DihedralGroupAlgebras.basis 4 (ZMod 5) t)
      ⟨4, by decide⟩ i j = rho4 t (Fin.cast (by decide) i) (Fin.cast (by decide) j) := by
  rw [dihedralGroupFourierTransform_basis,
    DihedralGroupAlgebras.factorValue_of_le _ _ _ _ _ (by decide), ← twoDimRep4]
  rfl

/-- `ρ_1` is multiplicative on `D_4`. -/
example : ∀ s t, rho4 (table4 s t) = rho4 s * rho4 t := by
  decide

/-! The Fourier transform of `D_5` over `ZMod 11` with the primitive fifth root of unity `ω = 3`:
two characters and the representations `ρ_1` and `ρ_2`, so that the factor `l = 3` is `ρ_h` with
`h = l - c + 1 = 2`. -/

/-- `11` is prime. -/
instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- `3` is a primitive fifth root of unity in `ZMod 11`. -/
theorem prim5 : IsPrimitiveRoot (3 : ZMod 11) 5 :=
  (IsPrimitiveRoot.iff (by norm_num)).mpr ⟨by decide, fun l hl hl' => by interval_cases l <;> decide⟩

/-- `3⁻¹ = 4` in `ZMod 11`. -/
theorem inv_three_eleven : (3 : ZMod 11)⁻¹ = 4 :=
  ZMod.inv_eq_of_mul_eq_one 11 3 4 (by decide)

/-- `2N = 10` is nonzero in `ZMod 11`. -/
theorem ne5 : ((2 * 5 : ℕ) : ZMod 11) ≠ 0 := by decide

/-- For `N = 5` there are four factors, of sizes `1, 1, 2, 2`. -/
example : DihedralGroupAlgebras.factorCount 5 = 4 ∧ DihedralGroupAlgebras.factorSize 5 ⟨2, by decide⟩ = 2 ∧
    DihedralGroupAlgebras.factorSize 5 ⟨3, by decide⟩ = 2 := by
  decide

/-- The multiplication table of `D_5` in the record's order. -/
def table5 : Fin 10 → Fin 10 → Fin 10 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9], ![1, 2, 3, 4, 0, 6, 7, 8, 9, 5], ![2, 3, 4, 0, 1, 7, 8, 9, 5, 6],
    ![3, 4, 0, 1, 2, 8, 9, 5, 6, 7], ![4, 0, 1, 2, 3, 9, 5, 6, 7, 8], ![5, 9, 8, 7, 6, 0, 4, 3, 2, 1],
    ![6, 5, 9, 8, 7, 1, 0, 4, 3, 2], ![7, 6, 5, 9, 8, 2, 1, 0, 4, 3], ![8, 7, 6, 5, 9, 3, 2, 1, 0, 4],
    ![9, 8, 7, 6, 5, 4, 3, 2, 1, 0]]

/-- The products of the listed elements of `D_5` follow `table5`. -/
theorem element_table5 : ∀ i j, DihedralGroupAlgebras.element 5 i * DihedralGroupAlgebras.element 5 j =
    DihedralGroupAlgebras.element 5 (table5 i j) := by
  decide

/-- The values `ρ_2(r^a s^b) = diag(ω^{2a}, ω^{-2a}) (0 1; 1 0)^b` on the basis of `ZMod 11[D_5]`. -/
def rho5two : Fin 10 → Matrix (Fin 2) (Fin 2) (ZMod 11) :=
  ![!![1, 0; 0, 1], !![9, 0; 0, 5], !![4, 0; 0, 3], !![3, 0; 0, 4], !![5, 0; 0, 9], !![0, 1; 1, 0],
    !![0, 9; 5, 0], !![0, 4; 3, 0], !![0, 3; 4, 0], !![0, 5; 9, 0]]

/-- The values of `ρ_2` for `N = 5` are the matrices `rho5two`. -/
theorem twoDimRep5 (t : Fin 10) :
    DihedralGroupAlgebras.twoDimRep (3 : ZMod 11) 2 ((t : ℕ) % 5) ((t : ℕ) / 5) = rho5two t := by
  simp only [DihedralGroupAlgebras.twoDimRep, inv_three_eleven]
  revert t
  decide

example (t : Fin 10) (i j : Fin (DihedralGroupAlgebras.factorSize 5 ⟨3, by decide⟩)) :
    dihedralGroupFourierTransform 5 (ZMod 11) 3 prim5 ne5 (DihedralGroupAlgebras.basis 5 (ZMod 11) t)
      ⟨3, by decide⟩ i j = rho5two t (Fin.cast (by decide) i) (Fin.cast (by decide) j) := by
  rw [dihedralGroupFourierTransform_basis,
    DihedralGroupAlgebras.factorValue_of_le _ _ _ _ _ (by decide), ← twoDimRep5]
  rfl

/-- `ρ_2` is multiplicative on `D_5`. -/
example : ∀ s t, rho5two (table5 s t) = rho5two s * rho5two t := by
  decide

end Catalogue.Tests.DihedralGroupAlgebras
