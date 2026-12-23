import Catalogue.MotzkinAlgebras

/-! Checks of the Motzkin algebra definitions against the records O000258, M000508, M000802,
M000803, and M000901. The diagrams, their order, the products, and the mirror images were computed
outside Lean from the records' text: all planar partial matchings of the points `1, …, n, 1', …, n'`
(those whose edges do not cross when the points are placed around the boundary), ordered by their
words `U`, `F`, `D` around the boundary with `U` before `F` before `D`, stacked with a union-find
structure on the three rows of points that counts the components lying in the middle row whose
points all lie on two edges (the closed loops), and reflected by exchanging `i` and `i'`. The counts
are the Motzkin numbers `M_2 = 2`, `M_4 = 9`, `M_6 = 51`. -/

namespace Catalogue.Tests.MotzkinAlgebras

open Catalogue OpenTanuki MvPolynomial Module MotzkinAlgebras

example : (MotzkinAlgebras.words (2 * 1)).length = 2 := by decide

example : (MotzkinAlgebras.words (2 * 2)).length = 9 := by decide

example : (MotzkinAlgebras.words (2 * 3)).length = 51 := by decide

/-! The diagrams for `n = 2`, in the order of the basis. -/

example : (List.range 9).map (diagram 2) =
    [[2, 3, 0, 1], [2, 1, 0, 3], [3, 1, 2, 0], [1, 0, 3, 2], [1, 0, 2, 3], [0, 2, 1, 3], [0, 3, 2, 1], [0, 1, 3, 2], [0, 1, 2, 3]] := by
  decide

/-! Products of basis diagrams for `n = 3`. -/

example (F : Type*) [Field F] (x : F) :
    MotzkinAlgebras.basis 3 F x (index 3 20) * MotzkinAlgebras.basis 3 F x (index 3 9) =
      x ^ 0 • MotzkinAlgebras.basis 3 F x (index 3 20) :=
  basis_mul_basis x (n := 3) (a := 20) (b := 9) (c := 20) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    MotzkinAlgebras.basis 3 F x (index 3 25) * MotzkinAlgebras.basis 3 F x (index 3 41) =
      x ^ 0 • MotzkinAlgebras.basis 3 F x (index 3 29) :=
  basis_mul_basis x (n := 3) (a := 25) (b := 41) (c := 29) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    MotzkinAlgebras.basis 3 F x (index 3 3) * MotzkinAlgebras.basis 3 F x (index 3 4) =
      x ^ 0 • MotzkinAlgebras.basis 3 F x (index 3 27) :=
  basis_mul_basis x (n := 3) (a := 3) (b := 4) (c := 27) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    MotzkinAlgebras.basis 3 F x (index 3 34) * MotzkinAlgebras.basis 3 F x (index 3 6) =
      x ^ 0 • MotzkinAlgebras.basis 3 F x (index 3 35) :=
  basis_mul_basis x (n := 3) (a := 34) (b := 6) (c := 35) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    MotzkinAlgebras.basis 3 F x (index 3 23) * MotzkinAlgebras.basis 3 F x (index 3 37) =
      x ^ 0 • MotzkinAlgebras.basis 3 F x (index 3 25) :=
  basis_mul_basis x (n := 3) (a := 23) (b := 37) (c := 25) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    MotzkinAlgebras.basis 3 F x (index 3 3) * MotzkinAlgebras.basis 3 F x (index 3 32) =
      x ^ 0 • MotzkinAlgebras.basis 3 F x (index 3 3) :=
  basis_mul_basis x (n := 3) (a := 3) (b := 32) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    MotzkinAlgebras.basis 3 F x (index 3 13) * MotzkinAlgebras.basis 3 F x (index 3 2) =
      x ^ 0 • MotzkinAlgebras.basis 3 F x (index 3 13) :=
  basis_mul_basis x (n := 3) (a := 13) (b := 2) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    MotzkinAlgebras.basis 3 F x (index 3 5) * MotzkinAlgebras.basis 3 F x (index 3 27) =
      x ^ 0 • MotzkinAlgebras.basis 3 F x (index 3 39) :=
  basis_mul_basis x (n := 3) (a := 5) (b := 27) (c := 39) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    MotzkinAlgebras.basis 3 F x (index 3 26) * MotzkinAlgebras.basis 3 F x (index 3 4) =
      x ^ 0 • MotzkinAlgebras.basis 3 F x (index 3 27) :=
  basis_mul_basis x (n := 3) (a := 26) (b := 4) (c := 27) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    MotzkinAlgebras.basis 3 F x (index 3 15) * MotzkinAlgebras.basis 3 F x (index 3 5) =
      x ^ 0 • MotzkinAlgebras.basis 3 F x (index 3 13) :=
  basis_mul_basis x (n := 3) (a := 15) (b := 5) (c := 13) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    MotzkinAlgebras.basis 3 F x (index 3 35) * MotzkinAlgebras.basis 3 F x (index 3 27) =
      x ^ 0 • MotzkinAlgebras.basis 3 F x (index 3 48) :=
  basis_mul_basis x (n := 3) (a := 35) (b := 27) (c := 48) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    MotzkinAlgebras.basis 3 F x (index 3 3) * MotzkinAlgebras.basis 3 F x (index 3 36) =
      x ^ 0 • MotzkinAlgebras.basis 3 F x (index 3 15) :=
  basis_mul_basis x (n := 3) (a := 3) (b := 36) (c := 15) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    MotzkinAlgebras.basis 3 F x (index 3 7) * MotzkinAlgebras.basis 3 F x (index 3 14) =
      x ^ 0 • MotzkinAlgebras.basis 3 F x (index 3 41) :=
  basis_mul_basis x (n := 3) (a := 7) (b := 14) (c := 41) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    MotzkinAlgebras.basis 3 F x (index 3 40) * MotzkinAlgebras.basis 3 F x (index 3 40) =
      x ^ 0 • MotzkinAlgebras.basis 3 F x (index 3 40) :=
  basis_mul_basis x (n := 3) (a := 40) (b := 40) (c := 40) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    MotzkinAlgebras.basis 3 F x (index 3 4) * MotzkinAlgebras.basis 3 F x (index 3 5) =
      x ^ 1 • MotzkinAlgebras.basis 3 F x (index 3 5) :=
  basis_mul_basis x (n := 3) (a := 4) (b := 5) (c := 5) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    MotzkinAlgebras.basis 3 F x (index 3 4) * MotzkinAlgebras.basis 3 F x (index 3 7) =
      x ^ 1 • MotzkinAlgebras.basis 3 F x (index 3 7) :=
  basis_mul_basis x (n := 3) (a := 4) (b := 7) (c := 7) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    MotzkinAlgebras.basis 3 F x (index 3 4) * MotzkinAlgebras.basis 3 F x (index 3 8) =
      x ^ 1 • MotzkinAlgebras.basis 3 F x (index 3 8) :=
  basis_mul_basis x (n := 3) (a := 4) (b := 8) (c := 8) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-! A commutator for `n = 2`. -/

example (F : Type*) [Field F] (x : F) :
    motzkinCommutator 2 F x (MotzkinAlgebras.basis 2 F x (index 2 1)) (MotzkinAlgebras.basis 2 F x (index 2 2)) =
      x ^ 0 • MotzkinAlgebras.basis 2 F x (index 2 2) - x ^ 0 • MotzkinAlgebras.basis 2 F x (index 2 8) := by
  have h₁ := basis_mul_basis x (n := 2) (a := 1) (b := 2) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₂ := basis_mul_basis x (n := 2) (a := 2) (b := 1) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [motzkinCommutator, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.flip_apply,
    LinearMap.mul_apply', LinearMap.mul_apply', h₁, h₂]

/-! Squaring for `n = 1`, from the products of the 2 basis diagrams. -/

example (F : Type*) [Field F] (x : F) :
    motzkinSquaring 1 F x (index 1 0) =
      X (index 1 0) * X (index 1 0) := by
  have hsum : ∀ f : Fin (motzkinNumber (2 * 1)) → MvPolynomial (Fin (motzkinNumber (2 * 1))) F,
      ∑ i, f i = f (index 1 0) + f (index 1 1) := fun f => by
    rw [sum_fin_of_eq (show motzkinNumber (2 * 1) = 2 by simp [motzkinNumber])]
    simp only [Fin.sum_univ_two]
    rfl
  have h0_0 := basis_mul_basis x (n := 1) (a := 0) (b := 0) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_1 := basis_mul_basis x (n := 1) (a := 0) (b := 1) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_0 := basis_mul_basis x (n := 1) (a := 1) (b := 0) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_1 := basis_mul_basis x (n := 1) (a := 1) (b := 1) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [motzkinSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply', hsum,
    h0_0, h0_1, h1_0, h1_1, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp (config := { decide := true })

example (F : Type*) [Field F] (x : F) :
    motzkinSquaring 1 F x (index 1 1) =
      X (index 1 0) * X (index 1 1) +
        X (index 1 1) * X (index 1 0) +
        X (index 1 1) * X (index 1 1) := by
  have hsum : ∀ f : Fin (motzkinNumber (2 * 1)) → MvPolynomial (Fin (motzkinNumber (2 * 1))) F,
      ∑ i, f i = f (index 1 0) + f (index 1 1) := fun f => by
    rw [sum_fin_of_eq (show motzkinNumber (2 * 1) = 2 by simp [motzkinNumber])]
    simp only [Fin.sum_univ_two]
    rfl
  have h0_0 := basis_mul_basis x (n := 1) (a := 0) (b := 0) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_1 := basis_mul_basis x (n := 1) (a := 0) (b := 1) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_0 := basis_mul_basis x (n := 1) (a := 1) (b := 0) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_1 := basis_mul_basis x (n := 1) (a := 1) (b := 1) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [motzkinSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply', hsum,
    h0_0, h0_1, h1_0, h1_1, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp (config := { decide := true })
  ring

/-! Squaring for `n = 2`, from the products of the 9 basis diagrams. -/

example (F : Type*) [Field F] (x : F) :
    motzkinSquaring 2 F x (index 2 3) =
      X (index 2 0) * X (index 2 3) +
        X (index 2 3) * X (index 2 0) +
        C x * X (index 2 3) * X (index 2 3) +
        X (index 2 3) * X (index 2 7) +
        X (index 2 4) * X (index 2 3) +
        X (index 2 4) * X (index 2 7) := by
  have hsum : ∀ f : Fin (motzkinNumber (2 * 2)) → MvPolynomial (Fin (motzkinNumber (2 * 2))) F,
      ∑ i, f i = f (index 2 0) + f (index 2 1) + f (index 2 2) + f (index 2 3) + f (index 2 4) + f (index 2 5) + f (index 2 6) + f (index 2 7) + f (index 2 8) := fun f => by
    rw [sum_fin_of_eq (show motzkinNumber (2 * 2) = 9 by simp [motzkinNumber, Fin.sum_univ_succ])]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
    rfl
  have h0_0 := basis_mul_basis x (n := 2) (a := 0) (b := 0) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_1 := basis_mul_basis x (n := 2) (a := 0) (b := 1) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_2 := basis_mul_basis x (n := 2) (a := 0) (b := 2) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_3 := basis_mul_basis x (n := 2) (a := 0) (b := 3) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_4 := basis_mul_basis x (n := 2) (a := 0) (b := 4) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_5 := basis_mul_basis x (n := 2) (a := 0) (b := 5) (c := 5) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_6 := basis_mul_basis x (n := 2) (a := 0) (b := 6) (c := 6) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_7 := basis_mul_basis x (n := 2) (a := 0) (b := 7) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_8 := basis_mul_basis x (n := 2) (a := 0) (b := 8) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_0 := basis_mul_basis x (n := 2) (a := 1) (b := 0) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_1 := basis_mul_basis x (n := 2) (a := 1) (b := 1) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_2 := basis_mul_basis x (n := 2) (a := 1) (b := 2) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_3 := basis_mul_basis x (n := 2) (a := 1) (b := 3) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_4 := basis_mul_basis x (n := 2) (a := 1) (b := 4) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_5 := basis_mul_basis x (n := 2) (a := 1) (b := 5) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_6 := basis_mul_basis x (n := 2) (a := 1) (b := 6) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_7 := basis_mul_basis x (n := 2) (a := 1) (b := 7) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_8 := basis_mul_basis x (n := 2) (a := 1) (b := 8) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_0 := basis_mul_basis x (n := 2) (a := 2) (b := 0) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_1 := basis_mul_basis x (n := 2) (a := 2) (b := 1) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_2 := basis_mul_basis x (n := 2) (a := 2) (b := 2) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_3 := basis_mul_basis x (n := 2) (a := 2) (b := 3) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_4 := basis_mul_basis x (n := 2) (a := 2) (b := 4) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_5 := basis_mul_basis x (n := 2) (a := 2) (b := 5) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_6 := basis_mul_basis x (n := 2) (a := 2) (b := 6) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_7 := basis_mul_basis x (n := 2) (a := 2) (b := 7) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_8 := basis_mul_basis x (n := 2) (a := 2) (b := 8) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_0 := basis_mul_basis x (n := 2) (a := 3) (b := 0) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_1 := basis_mul_basis x (n := 2) (a := 3) (b := 1) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_2 := basis_mul_basis x (n := 2) (a := 3) (b := 2) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_3 := basis_mul_basis x (n := 2) (a := 3) (b := 3) (c := 3) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_4 := basis_mul_basis x (n := 2) (a := 3) (b := 4) (c := 4) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_5 := basis_mul_basis x (n := 2) (a := 3) (b := 5) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_6 := basis_mul_basis x (n := 2) (a := 3) (b := 6) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_7 := basis_mul_basis x (n := 2) (a := 3) (b := 7) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_8 := basis_mul_basis x (n := 2) (a := 3) (b := 8) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_0 := basis_mul_basis x (n := 2) (a := 4) (b := 0) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_1 := basis_mul_basis x (n := 2) (a := 4) (b := 1) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_2 := basis_mul_basis x (n := 2) (a := 4) (b := 2) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_3 := basis_mul_basis x (n := 2) (a := 4) (b := 3) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_4 := basis_mul_basis x (n := 2) (a := 4) (b := 4) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_5 := basis_mul_basis x (n := 2) (a := 4) (b := 5) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_6 := basis_mul_basis x (n := 2) (a := 4) (b := 6) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_7 := basis_mul_basis x (n := 2) (a := 4) (b := 7) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_8 := basis_mul_basis x (n := 2) (a := 4) (b := 8) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_0 := basis_mul_basis x (n := 2) (a := 5) (b := 0) (c := 5) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_1 := basis_mul_basis x (n := 2) (a := 5) (b := 1) (c := 5) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_2 := basis_mul_basis x (n := 2) (a := 5) (b := 2) (c := 6) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_3 := basis_mul_basis x (n := 2) (a := 5) (b := 3) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_4 := basis_mul_basis x (n := 2) (a := 5) (b := 4) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_5 := basis_mul_basis x (n := 2) (a := 5) (b := 5) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_6 := basis_mul_basis x (n := 2) (a := 5) (b := 6) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_7 := basis_mul_basis x (n := 2) (a := 5) (b := 7) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_8 := basis_mul_basis x (n := 2) (a := 5) (b := 8) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_0 := basis_mul_basis x (n := 2) (a := 6) (b := 0) (c := 6) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_1 := basis_mul_basis x (n := 2) (a := 6) (b := 1) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_2 := basis_mul_basis x (n := 2) (a := 6) (b := 2) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_3 := basis_mul_basis x (n := 2) (a := 6) (b := 3) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_4 := basis_mul_basis x (n := 2) (a := 6) (b := 4) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_5 := basis_mul_basis x (n := 2) (a := 6) (b := 5) (c := 5) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_6 := basis_mul_basis x (n := 2) (a := 6) (b := 6) (c := 6) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_7 := basis_mul_basis x (n := 2) (a := 6) (b := 7) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_8 := basis_mul_basis x (n := 2) (a := 6) (b := 8) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_0 := basis_mul_basis x (n := 2) (a := 7) (b := 0) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_1 := basis_mul_basis x (n := 2) (a := 7) (b := 1) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_2 := basis_mul_basis x (n := 2) (a := 7) (b := 2) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_3 := basis_mul_basis x (n := 2) (a := 7) (b := 3) (c := 7) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_4 := basis_mul_basis x (n := 2) (a := 7) (b := 4) (c := 8) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_5 := basis_mul_basis x (n := 2) (a := 7) (b := 5) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_6 := basis_mul_basis x (n := 2) (a := 7) (b := 6) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_7 := basis_mul_basis x (n := 2) (a := 7) (b := 7) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_8 := basis_mul_basis x (n := 2) (a := 7) (b := 8) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_0 := basis_mul_basis x (n := 2) (a := 8) (b := 0) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_1 := basis_mul_basis x (n := 2) (a := 8) (b := 1) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_2 := basis_mul_basis x (n := 2) (a := 8) (b := 2) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_3 := basis_mul_basis x (n := 2) (a := 8) (b := 3) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_4 := basis_mul_basis x (n := 2) (a := 8) (b := 4) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_5 := basis_mul_basis x (n := 2) (a := 8) (b := 5) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_6 := basis_mul_basis x (n := 2) (a := 8) (b := 6) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_7 := basis_mul_basis x (n := 2) (a := 8) (b := 7) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_8 := basis_mul_basis x (n := 2) (a := 8) (b := 8) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [motzkinSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply', hsum,
    h0_0, h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7, h0_8, h1_0, h1_1, h1_2, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8, h2_0, h2_1, h2_2, h2_3, h2_4, h2_5, h2_6, h2_7, h2_8, h3_0, h3_1, h3_2, h3_3, h3_4, h3_5, h3_6, h3_7, h3_8, h4_0, h4_1, h4_2, h4_3, h4_4, h4_5, h4_6, h4_7, h4_8, h5_0, h5_1, h5_2, h5_3, h5_4, h5_5, h5_6, h5_7, h5_8, h6_0, h6_1, h6_2, h6_3, h6_4, h6_5, h6_6, h6_7, h6_8, h7_0, h7_1, h7_2, h7_3, h7_4, h7_5, h7_6, h7_7, h7_8, h8_0, h8_1, h8_2, h8_3, h8_4, h8_5, h8_6, h8_7, h8_8, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp (config := { decide := true })
  ring

example (F : Type*) [Field F] (x : F) :
    motzkinSquaring 2 F x (index 2 8) =
      X (index 2 0) * X (index 2 8) +
        X (index 2 1) * X (index 2 4) +
        X (index 2 1) * X (index 2 5) +
        X (index 2 1) * X (index 2 6) +
        X (index 2 1) * X (index 2 8) +
        X (index 2 2) * X (index 2 1) +
        X (index 2 2) * X (index 2 2) +
        X (index 2 2) * X (index 2 4) +
        X (index 2 2) * X (index 2 8) +
        X (index 2 5) * X (index 2 4) +
        X (index 2 5) * X (index 2 5) +
        X (index 2 5) * X (index 2 6) +
        X (index 2 5) * X (index 2 8) +
        X (index 2 6) * X (index 2 1) +
        X (index 2 6) * X (index 2 2) +
        X (index 2 6) * X (index 2 4) +
        X (index 2 6) * X (index 2 8) +
        X (index 2 7) * X (index 2 1) +
        X (index 2 7) * X (index 2 2) +
        C x * X (index 2 7) * X (index 2 4) +
        X (index 2 7) * X (index 2 5) +
        X (index 2 7) * X (index 2 6) +
        X (index 2 7) * X (index 2 8) +
        X (index 2 8) * X (index 2 0) +
        X (index 2 8) * X (index 2 1) +
        X (index 2 8) * X (index 2 2) +
        X (index 2 8) * X (index 2 4) +
        X (index 2 8) * X (index 2 5) +
        X (index 2 8) * X (index 2 6) +
        X (index 2 8) * X (index 2 8) := by
  have hsum : ∀ f : Fin (motzkinNumber (2 * 2)) → MvPolynomial (Fin (motzkinNumber (2 * 2))) F,
      ∑ i, f i = f (index 2 0) + f (index 2 1) + f (index 2 2) + f (index 2 3) + f (index 2 4) + f (index 2 5) + f (index 2 6) + f (index 2 7) + f (index 2 8) := fun f => by
    rw [sum_fin_of_eq (show motzkinNumber (2 * 2) = 9 by simp [motzkinNumber, Fin.sum_univ_succ])]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
    rfl
  have h0_0 := basis_mul_basis x (n := 2) (a := 0) (b := 0) (c := 0) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_1 := basis_mul_basis x (n := 2) (a := 0) (b := 1) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_2 := basis_mul_basis x (n := 2) (a := 0) (b := 2) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_3 := basis_mul_basis x (n := 2) (a := 0) (b := 3) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_4 := basis_mul_basis x (n := 2) (a := 0) (b := 4) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_5 := basis_mul_basis x (n := 2) (a := 0) (b := 5) (c := 5) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_6 := basis_mul_basis x (n := 2) (a := 0) (b := 6) (c := 6) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_7 := basis_mul_basis x (n := 2) (a := 0) (b := 7) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_8 := basis_mul_basis x (n := 2) (a := 0) (b := 8) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_0 := basis_mul_basis x (n := 2) (a := 1) (b := 0) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_1 := basis_mul_basis x (n := 2) (a := 1) (b := 1) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_2 := basis_mul_basis x (n := 2) (a := 1) (b := 2) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_3 := basis_mul_basis x (n := 2) (a := 1) (b := 3) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_4 := basis_mul_basis x (n := 2) (a := 1) (b := 4) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_5 := basis_mul_basis x (n := 2) (a := 1) (b := 5) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_6 := basis_mul_basis x (n := 2) (a := 1) (b := 6) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_7 := basis_mul_basis x (n := 2) (a := 1) (b := 7) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1_8 := basis_mul_basis x (n := 2) (a := 1) (b := 8) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_0 := basis_mul_basis x (n := 2) (a := 2) (b := 0) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_1 := basis_mul_basis x (n := 2) (a := 2) (b := 1) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_2 := basis_mul_basis x (n := 2) (a := 2) (b := 2) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_3 := basis_mul_basis x (n := 2) (a := 2) (b := 3) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_4 := basis_mul_basis x (n := 2) (a := 2) (b := 4) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_5 := basis_mul_basis x (n := 2) (a := 2) (b := 5) (c := 1) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_6 := basis_mul_basis x (n := 2) (a := 2) (b := 6) (c := 2) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_7 := basis_mul_basis x (n := 2) (a := 2) (b := 7) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_8 := basis_mul_basis x (n := 2) (a := 2) (b := 8) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_0 := basis_mul_basis x (n := 2) (a := 3) (b := 0) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_1 := basis_mul_basis x (n := 2) (a := 3) (b := 1) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_2 := basis_mul_basis x (n := 2) (a := 3) (b := 2) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_3 := basis_mul_basis x (n := 2) (a := 3) (b := 3) (c := 3) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_4 := basis_mul_basis x (n := 2) (a := 3) (b := 4) (c := 4) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_5 := basis_mul_basis x (n := 2) (a := 3) (b := 5) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_6 := basis_mul_basis x (n := 2) (a := 3) (b := 6) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_7 := basis_mul_basis x (n := 2) (a := 3) (b := 7) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_8 := basis_mul_basis x (n := 2) (a := 3) (b := 8) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_0 := basis_mul_basis x (n := 2) (a := 4) (b := 0) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_1 := basis_mul_basis x (n := 2) (a := 4) (b := 1) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_2 := basis_mul_basis x (n := 2) (a := 4) (b := 2) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_3 := basis_mul_basis x (n := 2) (a := 4) (b := 3) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_4 := basis_mul_basis x (n := 2) (a := 4) (b := 4) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_5 := basis_mul_basis x (n := 2) (a := 4) (b := 5) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_6 := basis_mul_basis x (n := 2) (a := 4) (b := 6) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_7 := basis_mul_basis x (n := 2) (a := 4) (b := 7) (c := 3) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4_8 := basis_mul_basis x (n := 2) (a := 4) (b := 8) (c := 4) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_0 := basis_mul_basis x (n := 2) (a := 5) (b := 0) (c := 5) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_1 := basis_mul_basis x (n := 2) (a := 5) (b := 1) (c := 5) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_2 := basis_mul_basis x (n := 2) (a := 5) (b := 2) (c := 6) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_3 := basis_mul_basis x (n := 2) (a := 5) (b := 3) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_4 := basis_mul_basis x (n := 2) (a := 5) (b := 4) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_5 := basis_mul_basis x (n := 2) (a := 5) (b := 5) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_6 := basis_mul_basis x (n := 2) (a := 5) (b := 6) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_7 := basis_mul_basis x (n := 2) (a := 5) (b := 7) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5_8 := basis_mul_basis x (n := 2) (a := 5) (b := 8) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_0 := basis_mul_basis x (n := 2) (a := 6) (b := 0) (c := 6) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_1 := basis_mul_basis x (n := 2) (a := 6) (b := 1) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_2 := basis_mul_basis x (n := 2) (a := 6) (b := 2) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_3 := basis_mul_basis x (n := 2) (a := 6) (b := 3) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_4 := basis_mul_basis x (n := 2) (a := 6) (b := 4) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_5 := basis_mul_basis x (n := 2) (a := 6) (b := 5) (c := 5) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_6 := basis_mul_basis x (n := 2) (a := 6) (b := 6) (c := 6) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_7 := basis_mul_basis x (n := 2) (a := 6) (b := 7) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6_8 := basis_mul_basis x (n := 2) (a := 6) (b := 8) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_0 := basis_mul_basis x (n := 2) (a := 7) (b := 0) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_1 := basis_mul_basis x (n := 2) (a := 7) (b := 1) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_2 := basis_mul_basis x (n := 2) (a := 7) (b := 2) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_3 := basis_mul_basis x (n := 2) (a := 7) (b := 3) (c := 7) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_4 := basis_mul_basis x (n := 2) (a := 7) (b := 4) (c := 8) (κ := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_5 := basis_mul_basis x (n := 2) (a := 7) (b := 5) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_6 := basis_mul_basis x (n := 2) (a := 7) (b := 6) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_7 := basis_mul_basis x (n := 2) (a := 7) (b := 7) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7_8 := basis_mul_basis x (n := 2) (a := 7) (b := 8) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_0 := basis_mul_basis x (n := 2) (a := 8) (b := 0) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_1 := basis_mul_basis x (n := 2) (a := 8) (b := 1) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_2 := basis_mul_basis x (n := 2) (a := 8) (b := 2) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_3 := basis_mul_basis x (n := 2) (a := 8) (b := 3) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_4 := basis_mul_basis x (n := 2) (a := 8) (b := 4) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_5 := basis_mul_basis x (n := 2) (a := 8) (b := 5) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_6 := basis_mul_basis x (n := 2) (a := 8) (b := 6) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_7 := basis_mul_basis x (n := 2) (a := 8) (b := 7) (c := 7) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8_8 := basis_mul_basis x (n := 2) (a := 8) (b := 8) (c := 8) (κ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [motzkinSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply', hsum,
    h0_0, h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7, h0_8, h1_0, h1_1, h1_2, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8, h2_0, h2_1, h2_2, h2_3, h2_4, h2_5, h2_6, h2_7, h2_8, h3_0, h3_1, h3_2, h3_3, h3_4, h3_5, h3_6, h3_7, h3_8, h4_0, h4_1, h4_2, h4_3, h4_4, h4_5, h4_6, h4_7, h4_8, h5_0, h5_1, h5_2, h5_3, h5_4, h5_5, h5_6, h5_7, h5_8, h6_0, h6_1, h6_2, h6_3, h6_4, h6_5, h6_6, h6_7, h6_8, h7_0, h7_1, h7_2, h7_3, h7_4, h7_5, h7_6, h7_7, h7_8, h8_0, h8_1, h8_2, h8_3, h8_4, h8_5, h8_6, h8_7, h8_8, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp (config := { decide := true })
  ring

/-! The anti-involution on every basis diagram for `n = 2`. -/

example (F : Type*) [Field F] (x : F) :
    motzkinAntiInvolution 2 F x (MotzkinAlgebras.basis 2 F x (index 2 0)) =
      MotzkinAlgebras.basis 2 F x (index 2 0) :=
  antiInvolution_basis x _ _ (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    motzkinAntiInvolution 2 F x (MotzkinAlgebras.basis 2 F x (index 2 1)) =
      MotzkinAlgebras.basis 2 F x (index 2 1) :=
  antiInvolution_basis x _ _ (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    motzkinAntiInvolution 2 F x (MotzkinAlgebras.basis 2 F x (index 2 2)) =
      MotzkinAlgebras.basis 2 F x (index 2 5) :=
  antiInvolution_basis x _ _ (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    motzkinAntiInvolution 2 F x (MotzkinAlgebras.basis 2 F x (index 2 3)) =
      MotzkinAlgebras.basis 2 F x (index 2 3) :=
  antiInvolution_basis x _ _ (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    motzkinAntiInvolution 2 F x (MotzkinAlgebras.basis 2 F x (index 2 4)) =
      MotzkinAlgebras.basis 2 F x (index 2 7) :=
  antiInvolution_basis x _ _ (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    motzkinAntiInvolution 2 F x (MotzkinAlgebras.basis 2 F x (index 2 5)) =
      MotzkinAlgebras.basis 2 F x (index 2 2) :=
  antiInvolution_basis x _ _ (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    motzkinAntiInvolution 2 F x (MotzkinAlgebras.basis 2 F x (index 2 6)) =
      MotzkinAlgebras.basis 2 F x (index 2 6) :=
  antiInvolution_basis x _ _ (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    motzkinAntiInvolution 2 F x (MotzkinAlgebras.basis 2 F x (index 2 7)) =
      MotzkinAlgebras.basis 2 F x (index 2 4) :=
  antiInvolution_basis x _ _ (by decide) (by decide)

example (F : Type*) [Field F] (x : F) :
    motzkinAntiInvolution 2 F x (MotzkinAlgebras.basis 2 F x (index 2 8)) =
      MotzkinAlgebras.basis 2 F x (index 2 8) :=
  antiInvolution_basis x _ _ (by decide) (by decide)

end Catalogue.Tests.MotzkinAlgebras
