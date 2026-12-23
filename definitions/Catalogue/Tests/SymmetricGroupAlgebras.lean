import Catalogue.SymmetricGroupAlgebras

/-! Checks of the definitions of O000357, M001278, and M001279 against the records, with values
computed outside Lean from the records' text for `S_3`: the lexicographic order
`123, 132, 213, 231, 312, 321` of the one-line notations, the multiplication table for
`(στ)(i) = σ(τ(i))`, the coordinates `z_π = ∑ σ, x_σ y_{σ⁻¹π}` of a product, and the Fourier
transform of `∑ t, (t + 1) e_t` for the trivial, the standard, and the sign representation over
`ℚ`. -/

namespace Catalogue.Tests.SymmetricGroupAlgebras

open Catalogue OpenTanuki Module

/-- The permutations of `S_3` in the lexicographic order of their one-line notations. -/
def perms3 : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 0 2]

/-- Their one-line notations are `012, 021, 102, 120, 201, 210`, counting letters from `0`. -/
example : ∀ t i, perms3 t i = ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1],
    ![2, 1, 0]] t i := by
  decide

/-- The lexicographic order of one-line notations of length 3. -/
theorem lex_lt_iff (f g : Fin 3 → Fin 3) :
    toLex f < toLex g ↔ ∃ i, (∀ j, j < i → f j = g j) ∧ f i < g i := Iff.rfl

/-- The listed permutations increase in lexicographic order. -/
theorem perms3_strictMono : ∀ a b : Fin 6, a < b → toLex ⇑(perms3 a) < toLex ⇑(perms3 b) := by
  simp only [lex_lt_iff]
  decide

/-- `3! = 6`. -/
theorem fact3 : Nat.factorial 3 = 6 := rfl

/-- The permutation of index `t` is the `t`-th permutation in lexicographic order. -/
theorem order_symm (t : Fin 6) :
    (SymmetricGroupAlgebras.order 3).symm (Fin.cast fact3.symm t) = perms3 t := by
  have h := Finset.orderEmbOfFin_unique (SymmetricGroupAlgebras.card_oneLineNotations 3)
    (f := fun s => toLex ⇑(perms3 (Fin.cast fact3 s)))
    (fun s => Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (fun a b hab => perms3_strictMono _ _ hab)
  apply SymmetricGroupAlgebras.oneLine_injective 3
  simp only [SymmetricGroupAlgebras.order_symm_apply, ← h, Fin.cast_cast, Fin.cast_eq_self]

/-- The multiplication table of `S_3` in this order, for `(στ)(i) = σ(τ(i))`. -/
def table3 : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![1, 0, 4, 5, 2, 3], ![2, 3, 0, 1, 5, 4], ![3, 2, 5, 4, 0, 1],
    ![4, 5, 1, 0, 3, 2], ![5, 4, 3, 2, 1, 0]]

/-- The products of the listed permutations follow `table3`. -/
theorem perms3_table : ∀ s t, perms3 s * perms3 t = perms3 (table3 s t) := by
  decide

example (R : Type*) [CommRing R] (s t : Fin 6) :
    symmetricGroupAlgebraMultiplication 3 R (SymmetricGroupAlgebras.basis 3 R (Fin.cast fact3.symm s))
        (SymmetricGroupAlgebras.basis 3 R (Fin.cast fact3.symm t)) =
      SymmetricGroupAlgebras.basis 3 R (Fin.cast fact3.symm (table3 s t)) := by
  simp only [symmetricGroupAlgebraMultiplication, LinearMap.mul_apply',
    SymmetricGroupAlgebras.basis_apply, order_symm, MonoidAlgebra.single_mul_single, one_mul,
    perms3_table]

/-- The coordinates of a product are `z_π = ∑ σ, x_σ y_{σ⁻¹π}`. -/
example (n : ℕ) (R : Type*) [CommRing R] (x y : SymmetricGroupAlgebras n R) (π : Equiv.Perm (Fin n)) :
    (symmetricGroupAlgebraMultiplication n R x y).coeff π = ∑ σ, x.coeff σ * y.coeff (σ⁻¹ * π) :=
  MonoidAlgebra.coeff_mul_eq_sum x y π

/-! The Fourier transform for the representations of `S_3` over `ℚ`. -/

/-- Every permutation of `S_3` is listed. -/
theorem perms3_surjective (σ : Equiv.Perm (Fin 3)) : ∃ s, perms3 s = σ :=
  ⟨Fin.cast fact3 (SymmetricGroupAlgebras.order 3 σ), by
    rw [← order_symm, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]⟩

/-- The listed permutation `perms3 s` has the number `s`. -/
theorem order_perms3 (s : Fin 6) : SymmetricGroupAlgebras.order 3 (perms3 s) = Fin.cast fact3.symm s := by
  rw [← order_symm, Equiv.apply_symm_apply]

/-- A representation of `S_3` given by its values on the listed permutations. -/
noncomputable def repOfTable {m : ℕ} (M : Fin 6 → Matrix (Fin m) (Fin m) ℚ) (h1 : M 0 = 1)
    (hmul : ∀ s t, M (table3 s t) = M s * M t) : Equiv.Perm (Fin 3) →* Matrix (Fin m) (Fin m) ℚ where
  toFun σ := M (Fin.cast fact3 (SymmetricGroupAlgebras.order 3 σ))
  map_one' := by
    rw [show (1 : Equiv.Perm (Fin 3)) = perms3 0 from rfl, order_perms3, Fin.cast_cast,
      Fin.cast_eq_self, h1]
  map_mul' σ τ := by
    obtain ⟨s, rfl⟩ := perms3_surjective σ
    obtain ⟨t, rfl⟩ := perms3_surjective τ
    simp only [perms3_table, order_perms3, Fin.cast_cast, Fin.cast_eq_self, hmul]

/-- The representation given by a table takes the value `M s` at `perms3 s`. -/
theorem repOfTable_perms3 {m : ℕ} (M : Fin 6 → Matrix (Fin m) (Fin m) ℚ) (h1 : M 0 = 1)
    (hmul : ∀ s t, M (table3 s t) = M s * M t) (s : Fin 6) : repOfTable M h1 hmul (perms3 s) = M s := by
  simp only [repOfTable, MonoidHom.coe_mk, OneHom.coe_mk, order_perms3, Fin.cast_cast, Fin.cast_eq_self]

/-- The standard representation of `S_3` on the basis `e_1 - e_2, e_2 - e_3`. -/
def std3 : Fin 6 → Matrix (Fin 2) (Fin 2) ℚ :=
  ![!![1, 0; 0, 1], !![1, 0; 1, -1], !![-1, 1; 0, 1], !![0, -1; 1, -1], !![-1, 1; -1, 0],
    !![0, -1; -1, 0]]

/-- The sign representation of `S_3`. -/
def sign3 : Fin 6 → Matrix (Fin 1) (Fin 1) ℚ :=
  ![!![1], !![-1], !![-1], !![1], !![1], !![-1]]

/-- The trivial representation of `S_3`. -/
def triv3 : Fin 6 → Matrix (Fin 1) (Fin 1) ℚ := fun _ => !![1]

/-- The standard representation is multiplicative. -/
theorem std3_mul : ∀ s t, std3 (table3 s t) = std3 s * std3 t := by decide +kernel

/-- The sign representation is multiplicative. -/
theorem sign3_mul : ∀ s t, sign3 (table3 s t) = sign3 s * sign3 t := by decide +kernel

/-- The trivial representation is multiplicative. -/
theorem triv3_mul : ∀ s t, triv3 (table3 s t) = triv3 s * triv3 t := by decide +kernel

/-- The sign table agrees with `Equiv.Perm.sign`. -/
example : ∀ s, sign3 s = !![((Equiv.Perm.sign (perms3 s) : ℤˣ) : ℚ)] := by decide +kernel

/-- The element `x = ∑ t, (t + 1) e_t` of `ℚ[S_3]`. -/
noncomputable def x3 : SymmetricGroupAlgebras 3 ℚ :=
  ∑ t : Fin 6, ((t : ℕ) + 1 : ℚ) • SymmetricGroupAlgebras.basis 3 ℚ (Fin.cast fact3.symm t)

/-- The transform of `x3` for a representation given by a table `M` is `∑ t, (t + 1) M t`. -/
theorem transform_x3 {m : ℕ} (M : Fin 6 → Matrix (Fin m) (Fin m) ℚ) (h1 : M 0 = 1)
    (hmul : ∀ s t, M (table3 s t) = M s * M t) :
    symmetricGroupFourierTransform 3 ℚ 1 (fun _ => m) (fun _ => repOfTable M h1 hmul) x3 0 =
      ∑ t : Fin 6, ((t : ℕ) + 1 : ℚ) • M t := by
  simp only [x3, symmetricGroupFourierTransform, groupAlgebraFourierTransform, map_sum, map_smul,
    SymmetricGroupAlgebras.basis_apply, order_symm, Finset.sum_apply, Pi.smul_apply,
    matrixValuesExtension_single, one_smul, repOfTable_perms3]

example : symmetricGroupFourierTransform 3 ℚ 1 (fun _ => 1)
    (fun _ => repOfTable triv3 (by decide +kernel) triv3_mul) x3 0 = !![21] := by
  rw [transform_x3]
  decide +kernel

example : symmetricGroupFourierTransform 3 ℚ 1 (fun _ => 2)
    (fun _ => repOfTable std3 (by decide +kernel) std3_mul) x3 0 = !![-5, -2; -5, -2] := by
  rw [transform_x3]
  decide +kernel

example : symmetricGroupFourierTransform 3 ℚ 1 (fun _ => 1)
    (fun _ => repOfTable sign3 (by decide +kernel) sign3_mul) x3 0 = !![-1] := by
  rw [transform_x3]
  decide +kernel

end Catalogue.Tests.SymmetricGroupAlgebras
