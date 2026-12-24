import Catalogue.Se3LieAlgebra
import Catalogue.Properties.Support.Lie

/-! The properties of the Lie algebra `se(3)_R` of twists that the record O000324 asserts.

* Over every commutative ring `R`, the bracket is a Lie bracket (`isLie`), and it is alternating
  (`isAnticommutative`).
* Over every nonzero commutative ring, `se(3)_R` is not nilpotent (`not_isNilpotentLie`), since
  `[J_1, [J_1, J_2]] = -J_2`.
* The translations, the elements with zero coordinates along `J_1, J_2, J_3`, form an ideal
  (`translations`) whose elements have zero brackets with each other. Over every commutative ring
  `se(3)_R` is therefore not simple (`not_isSimpleLie`), the ideal being proper and nonzero over a
  nonzero ring and the bracket being zero over the zero ring, and over every nonzero commutative
  ring it is not semisimple (`not_isSemisimpleLie`). -/

namespace Catalogue

open OpenTanuki Properties

namespace Se3LieAlgebra

variable {R : Type*} [CommRing R]

/-- The bracket of `se(3)_R` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie (R : Type*) [CommRing R] : IsLie (Se3LieAlgebra R) :=
  isLie_of_leibniz
    (StructAlg.mul_self_of_tensor (fun i j k => (tensor_lie R).2.1 j i k) (tensor_lie R).1)
    (StructAlg.leibniz_of_tensor (tensor_lie R).2.2)

/-- The bracket of `se(3)_R` is alternating: `[x, x] = 0`. -/
theorem isAnticommutative (R : Type*) [CommRing R] : IsAnticommutative (Se3LieAlgebra R) :=
  (isLie R).1

/-- The coordinates of `[e_i, x]`. -/
private theorem lie_apply (i : Fin 6) (x : Se3LieAlgebra R) (l : Fin 6) :
    (⁅basis R i, x⁆ : Se3LieAlgebra R) l = ∑ m, tensor R i m l * x m :=
  StructAlg.basis_mul_apply_eq_sum i x l

/-- `[J_1, J_2] = J_3`. -/
private theorem lie_basis_zero_one : (⁅basis R 0, basis R 1⁆ : Se3LieAlgebra R) = basis R 2 :=
  StructAlg.ext fun k => by
    rw [lie_apply]
    fin_cases k <;> simp [tensor, component, So3LieAlgebra.tensor, basis, StructAlg.basis_apply]

/-- `[J_1, J_3] = -J_2`. -/
private theorem lie_basis_zero_two : (⁅basis R 0, basis R 2⁆ : Se3LieAlgebra R) = -basis R 1 :=
  StructAlg.ext fun k => by
    rw [lie_apply]
    fin_cases k <;> simp [tensor, component, So3LieAlgebra.tensor, basis, StructAlg.basis_apply]

/-- Over a nonzero commutative ring, `se(3)_R` is not nilpotent: `[J_1, [J_1, J_2]] = -J_2`. -/
theorem not_isNilpotentLie (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsNilpotentLie (Se3LieAlgebra R) := by
  refine not_isNilpotentLie_of_lie_lie (basis R 0) (basis R 1) ((basis R).ne_zero 1) ?_
  rw [lie_basis_zero_one, lie_basis_zero_two]

/-- A structure constant with output along a rotation `J_c` vanishes unless both inputs are
rotations. -/
private theorem tensor_rot {a b c : Fin 6} (hc : (c : ℕ) < 3) (h : tensor R a b c ≠ 0) :
    (a : ℕ) < 3 ∧ (b : ℕ) < 3 := by
  simp only [tensor] at h
  split_ifs at h with h1 h2 h3 <;> first | exact ⟨h1.1, h1.2.1⟩ | omega | exact absurd rfl h

/-- The bracket of two translations vanishes. -/
private theorem tensor_trans {a b c : Fin 6} (ha : 3 ≤ (a : ℕ)) (hb : 3 ≤ (b : ℕ)) :
    tensor R a b c = 0 := by
  simp only [tensor]
  split_ifs <;> first | omega | rfl

/-- The translations, the elements of `se(3)_R` with zero coordinates along `J_1, J_2, J_3`: an
ideal. -/
def translations (R : Type*) [CommRing R] : LieIdeal R (Se3LieAlgebra R) where
  carrier := {x | ∀ k : Fin 6, (k : ℕ) < 3 → x k = 0}
  add_mem' := fun hx hy k hk => by
    simp only [StructAlg.add_apply, hx k hk, hy k hk, add_zero]
  zero_mem' := fun k _ => rfl
  smul_mem' := fun c x hx k hk => by
    simp only [StructAlg.smul_apply, hx k hk, mul_zero]
  lie_mem := fun {y x} hx k hk => by
    show (y * x) k = 0
    rw [StructAlg.mul_apply]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h : tensor R a b k = 0
    · rw [h, zero_mul, zero_mul]
    · rw [hx b (tensor_rot hk h).2, mul_zero]

/-- The translations have zero brackets with each other. -/
private theorem lie_translations {x y : Se3LieAlgebra R} (hx : x ∈ translations R)
    (hy : y ∈ translations R) : ⁅x, y⁆ = 0 := by
  refine StructAlg.ext fun k => ?_
  show (x * y) k = 0
  rw [StructAlg.mul_apply]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases ha : (a : ℕ) < 3
  · rw [hx a ha, mul_zero, zero_mul]
  by_cases hb : (b : ℕ) < 3
  · rw [hy b hb, mul_zero]
  rw [tensor_trans (by omega) (by omega), zero_mul, zero_mul]

/-- The translation `P_1` is a nonzero element of the translations. -/
private theorem basis_three_mem : basis R 3 ∈ translations R := fun k hk => by
  simp only [basis, StructAlg.basis_apply]
  refine ite_eq_right fun h => ?_
  rw [← h] at hk
  exact absurd hk (by decide)

/-- Over every commutative ring `R`, `se(3)_R` is not simple. Over a nonzero ring the translations
form an ideal other than `0` and `se(3)_R`, and over the zero ring the bracket vanishes. -/
theorem not_isSimpleLie (R : Type*) [CommRing R] : ¬ IsSimpleLie R (Se3LieAlgebra R) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact not_isSimpleLie_of_lie_eq_zero fun x y => StructAlg.ext fun k => Subsingleton.elim _ _
  · refine not_isSimpleLie_of_ideal (translations R) (fun h => ?_) (fun h => ?_)
    · have := basis_three_mem (R := R)
      rw [h, LieSubmodule.mem_bot] at this
      exact (basis R).ne_zero 3 this
    · have h0 : basis R 0 ∈ translations R := h ▸ LieSubmodule.mem_top _
      have := h0 0 (by decide)
      simp [basis, StructAlg.basis_apply] at this

/-- Over every nonzero commutative ring `R`, `se(3)_R` is not semisimple: the translations form a
nonzero ideal whose elements have zero brackets with each other. -/
theorem not_isSemisimpleLie (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsSemisimpleLie R (Se3LieAlgebra R) :=
  not_isSemisimpleLie_of_ideal (translations R) (fun _ hx _ hy => lie_translations hx hy)
    (basis R 3) basis_three_mem ((basis R).ne_zero 3)

end Se3LieAlgebra

end Catalogue
