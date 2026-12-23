import Catalogue.TemperleyLiebAlgebras

/-! Checks of the Temperley-Lieb definitions against the records O000257, M000507, and M000800 for
`n = 2` and `n = 3`. The expected diagrams, their order, and the products were computed outside
Lean by enumerating the noncrossing perfect matchings, sorting them by their Dyck words, and gluing
stacked diagrams with a union-find structure. For `n = 3` the basis is `1, e_2, e_2 e_1, e_1 e_2,
e_1`, and the products below include `e_i^2 = δ e_i` and `e_i e_{i±1} e_i = e_i`. -/

namespace Catalogue.Tests.TemperleyLiebAlgebras

open Catalogue OpenTanuki MvPolynomial Module TemperleyLiebAlgebras

/-! The Dyck words and diagrams of `TL_2`: UUDD, UDUD. -/

example : dyckWords 2 = [[true, true, false, false], [true, false, true, false]] := by decide

example : (dyckWords 2).length = 2 := by decide

example : (List.range 2).map (diagram 2) = [[2, 3, 0, 1], [1, 0, 3, 2]] := by decide

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 2 F δ (index 2 0) * TemperleyLiebAlgebras.basis 2 F δ (index 2 0) =
      δ ^ 0 • TemperleyLiebAlgebras.basis 2 F δ (index 2 0) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 2 F δ (index 2 0) * TemperleyLiebAlgebras.basis 2 F δ (index 2 1) =
      δ ^ 0 • TemperleyLiebAlgebras.basis 2 F δ (index 2 1) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 2 F δ (index 2 1) * TemperleyLiebAlgebras.basis 2 F δ (index 2 0) =
      δ ^ 0 • TemperleyLiebAlgebras.basis 2 F δ (index 2 1) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 2 F δ (index 2 1) * TemperleyLiebAlgebras.basis 2 F δ (index 2 1) =
      δ ^ 1 • TemperleyLiebAlgebras.basis 2 F δ (index 2 1) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

/-! The Dyck words and diagrams of `TL_3`: UUUDDD, UUDUDD, UUDDUD, UDUUDD, UDUDUD. -/

example : dyckWords 3 = [[true, true, true, false, false, false], [true, true, false, true, false, false], [true, true, false, false, true, false], [true, false, true, true, false, false], [true, false, true, false, true, false]] := by decide

example : (dyckWords 3).length = 5 := by decide

example : (List.range 5).map (diagram 3) = [[3, 4, 5, 0, 1, 2], [3, 2, 1, 0, 5, 4], [5, 2, 1, 4, 3, 0], [1, 0, 3, 2, 5, 4], [1, 0, 5, 4, 3, 2]] := by decide

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 0) * TemperleyLiebAlgebras.basis 3 F δ (index 3 0) =
      δ ^ 0 • TemperleyLiebAlgebras.basis 3 F δ (index 3 0) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 0) * TemperleyLiebAlgebras.basis 3 F δ (index 3 1) =
      δ ^ 0 • TemperleyLiebAlgebras.basis 3 F δ (index 3 1) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 0) * TemperleyLiebAlgebras.basis 3 F δ (index 3 2) =
      δ ^ 0 • TemperleyLiebAlgebras.basis 3 F δ (index 3 2) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 0) * TemperleyLiebAlgebras.basis 3 F δ (index 3 3) =
      δ ^ 0 • TemperleyLiebAlgebras.basis 3 F δ (index 3 3) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 0) * TemperleyLiebAlgebras.basis 3 F δ (index 3 4) =
      δ ^ 0 • TemperleyLiebAlgebras.basis 3 F δ (index 3 4) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 1) * TemperleyLiebAlgebras.basis 3 F δ (index 3 0) =
      δ ^ 0 • TemperleyLiebAlgebras.basis 3 F δ (index 3 1) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 1) * TemperleyLiebAlgebras.basis 3 F δ (index 3 1) =
      δ ^ 1 • TemperleyLiebAlgebras.basis 3 F δ (index 3 1) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 1) * TemperleyLiebAlgebras.basis 3 F δ (index 3 2) =
      δ ^ 1 • TemperleyLiebAlgebras.basis 3 F δ (index 3 2) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 1) * TemperleyLiebAlgebras.basis 3 F δ (index 3 3) =
      δ ^ 0 • TemperleyLiebAlgebras.basis 3 F δ (index 3 1) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 1) * TemperleyLiebAlgebras.basis 3 F δ (index 3 4) =
      δ ^ 0 • TemperleyLiebAlgebras.basis 3 F δ (index 3 2) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 2) * TemperleyLiebAlgebras.basis 3 F δ (index 3 0) =
      δ ^ 0 • TemperleyLiebAlgebras.basis 3 F δ (index 3 2) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 2) * TemperleyLiebAlgebras.basis 3 F δ (index 3 1) =
      δ ^ 0 • TemperleyLiebAlgebras.basis 3 F δ (index 3 1) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 2) * TemperleyLiebAlgebras.basis 3 F δ (index 3 2) =
      δ ^ 0 • TemperleyLiebAlgebras.basis 3 F δ (index 3 2) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 2) * TemperleyLiebAlgebras.basis 3 F δ (index 3 3) =
      δ ^ 1 • TemperleyLiebAlgebras.basis 3 F δ (index 3 1) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 2) * TemperleyLiebAlgebras.basis 3 F δ (index 3 4) =
      δ ^ 1 • TemperleyLiebAlgebras.basis 3 F δ (index 3 2) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 3) * TemperleyLiebAlgebras.basis 3 F δ (index 3 0) =
      δ ^ 0 • TemperleyLiebAlgebras.basis 3 F δ (index 3 3) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 3) * TemperleyLiebAlgebras.basis 3 F δ (index 3 1) =
      δ ^ 1 • TemperleyLiebAlgebras.basis 3 F δ (index 3 3) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 3) * TemperleyLiebAlgebras.basis 3 F δ (index 3 2) =
      δ ^ 1 • TemperleyLiebAlgebras.basis 3 F δ (index 3 4) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 3) * TemperleyLiebAlgebras.basis 3 F δ (index 3 3) =
      δ ^ 0 • TemperleyLiebAlgebras.basis 3 F δ (index 3 3) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 3) * TemperleyLiebAlgebras.basis 3 F δ (index 3 4) =
      δ ^ 0 • TemperleyLiebAlgebras.basis 3 F δ (index 3 4) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 4) * TemperleyLiebAlgebras.basis 3 F δ (index 3 0) =
      δ ^ 0 • TemperleyLiebAlgebras.basis 3 F δ (index 3 4) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 4) * TemperleyLiebAlgebras.basis 3 F δ (index 3 1) =
      δ ^ 0 • TemperleyLiebAlgebras.basis 3 F δ (index 3 3) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 4) * TemperleyLiebAlgebras.basis 3 F δ (index 3 2) =
      δ ^ 0 • TemperleyLiebAlgebras.basis 3 F δ (index 3 4) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 4) * TemperleyLiebAlgebras.basis 3 F δ (index 3 3) =
      δ ^ 1 • TemperleyLiebAlgebras.basis 3 F δ (index 3 3) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras.basis 3 F δ (index 3 4) * TemperleyLiebAlgebras.basis 3 F δ (index 3 4) =
      δ ^ 1 • TemperleyLiebAlgebras.basis 3 F δ (index 3 4) :=
  basis_mul_basis δ _ _ _ (by decide) (by decide) (by decide)

/-! Squaring in `TL_2(δ)` with the basis `1, e_1`: `(a + b e_1)^2 = a^2 + (2ab + δ b^2) e_1`, from
`e_1^2 = δ e_1`. -/

example (F : Type*) [Field F] (δ : F) :
    temperleyLiebSquaring 2 F δ (index 2 0) = X (index 2 0) ^ 2 ∧
      temperleyLiebSquaring 2 F δ (index 2 1) =
        2 * X (index 2 0) * X (index 2 1) + C δ * X (index 2 1) ^ 2 := by
  have hsum : ∀ f : Fin (catalan 2) → MvPolynomial (Fin (catalan 2)) F,
      ∑ i, f i = f (index 2 0) + f (index 2 1) := fun f => by
    rw [← (finCongr catalan_two).symm.sum_comp, Fin.sum_univ_two]
    rfl
  have h00 := basis_mul_basis δ (n := 2) (a := 0) (b := 0) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h01 := basis_mul_basis δ (n := 2) (a := 0) (b := 1) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10 := basis_mul_basis δ (n := 2) (a := 1) (b := 0) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11 := basis_mul_basis δ (n := 2) (a := 1) (b := 1) (c := 1) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hne : index 2 0 ≠ index 2 1 := by decide
  simp only [temperleyLiebSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    hsum, h00, h01, h10, h11, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_apply, hne, hne.symm]
  constructor <;> simp <;> ring

end Catalogue.Tests.TemperleyLiebAlgebras
