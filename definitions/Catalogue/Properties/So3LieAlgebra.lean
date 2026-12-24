import Catalogue.So3LieAlgebra
import Catalogue.Properties.Support.Lie

/-! The properties of the Lie algebra `so(3)_R` that the record O000321 asserts.

* Over every commutative ring `R`, the bracket is a Lie bracket (`isLie`), and it is alternating
  (`isAnticommutative`).
* Over every nonzero commutative ring, `so(3)_R` is not nilpotent (`not_isNilpotentLie`), since
  `[L_1, [L_1, L_2]] = -L_2` (`lie_basis_zero_one`, `lie_basis_zero_two`).
* Over every field `F`, `so(3)_F` is simple (`isSimpleLie`) and hence semisimple
  (`isSemisimpleLie`). For every element `x` and every basis element `L_i`,
  `x + [L_i, [L_i, x]] = x_i L_i` (`add_lie_lie_basis`), the identity
  `u × (u × x) = (u · x) u - x` for `u = L_i`; so an ideal with an element `x` with `x_i ≠ 0`
  contains `L_i`, and the brackets of `L_i` with the other basis elements give the rest. -/

namespace Catalogue

open OpenTanuki Properties

namespace So3LieAlgebra

variable {R : Type*} [CommRing R]

/-- The bracket of `so(3)_R` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie (R : Type*) [CommRing R] : IsLie (So3LieAlgebra R) :=
  isLie_of_leibniz mul_self leibniz

/-- The bracket of `so(3)_R` is alternating: `[x, x] = 0`. -/
theorem isAnticommutative (R : Type*) [CommRing R] : IsAnticommutative (So3LieAlgebra R) :=
  mul_self

/-- The coordinates of `[L_i, x]`. -/
private theorem lie_apply (i : Fin 3) (x : So3LieAlgebra R) (l : Fin 3) :
    (⁅basis R i, x⁆ : So3LieAlgebra R) l = ∑ m, tensor R i m l * x m :=
  StructAlg.basis_mul_apply_eq_sum i x l

/-- `[L_1, L_2] = L_3`. -/
theorem lie_basis_zero_one : (⁅basis R 0, basis R 1⁆ : So3LieAlgebra R) = basis R 2 :=
  StructAlg.ext fun k => by
    rw [lie_apply]
    fin_cases k <;> simp [tensor, basis, StructAlg.basis_apply]

/-- `[L_1, L_3] = -L_2`. -/
theorem lie_basis_zero_two : (⁅basis R 0, basis R 2⁆ : So3LieAlgebra R) = -basis R 1 :=
  StructAlg.ext fun k => by
    rw [lie_apply]
    fin_cases k <;> simp [tensor, basis, StructAlg.basis_apply]

/-- `[L_2, L_1] = -L_3`. -/
private theorem lie_basis_one_zero : (⁅basis R 1, basis R 0⁆ : So3LieAlgebra R) = -basis R 2 :=
  StructAlg.ext fun k => by
    rw [lie_apply]
    fin_cases k <;> simp [tensor, basis, StructAlg.basis_apply]

/-- `[L_2, L_3] = L_1`. -/
private theorem lie_basis_one_two : (⁅basis R 1, basis R 2⁆ : So3LieAlgebra R) = basis R 0 :=
  StructAlg.ext fun k => by
    rw [lie_apply]
    fin_cases k <;> simp [tensor, basis, StructAlg.basis_apply]

/-- `[L_3, L_1] = L_2`. -/
private theorem lie_basis_two_zero : (⁅basis R 2, basis R 0⁆ : So3LieAlgebra R) = basis R 1 :=
  StructAlg.ext fun k => by
    rw [lie_apply]
    fin_cases k <;> simp [tensor, basis, StructAlg.basis_apply]

/-- `[L_3, L_2] = -L_1`. -/
private theorem lie_basis_two_one : (⁅basis R 2, basis R 1⁆ : So3LieAlgebra R) = -basis R 0 :=
  StructAlg.ext fun k => by
    rw [lie_apply]
    fin_cases k <;> simp [tensor, basis, StructAlg.basis_apply]

/-- Over a nonzero commutative ring, `so(3)_R` is not nilpotent: `[L_1, [L_1, L_2]] = -L_2`. -/
theorem not_isNilpotentLie (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsNilpotentLie (So3LieAlgebra R) := by
  refine not_isNilpotentLie_of_lie_lie (basis R 0) (basis R 1) ((basis R).ne_zero 1) ?_
  rw [lie_basis_zero_one, lie_basis_zero_two]

/-- For every `x ∈ so(3)_R` and every basis element `L_i`, `x + [L_i, [L_i, x]] = x_i L_i`. -/
theorem add_lie_lie_basis (i : Fin 3) (x : So3LieAlgebra R) :
    x + ⁅basis R i, ⁅basis R i, x⁆⁆ = x i • basis R i := by
  refine StructAlg.ext fun l => ?_
  simp only [StructAlg.add_apply, lie_apply, StructAlg.smul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases l <;> simp [tensor, basis, StructAlg.basis_apply]

/-- Over a field, an ideal of `so(3)_F` that contains one basis element contains all of them. -/
private theorem basis_mem_of_basis_mem {F : Type*} [Field F] (I : LieIdeal F (So3LieAlgebra F))
    {i : Fin 3} (hi : basis F i ∈ I) (j : Fin 3) : basis F j ∈ I := by
  have hneg : ∀ v : So3LieAlgebra F, -v ∈ I → v ∈ I := fun v hv => by simpa using I.neg_mem hv
  have h01 : basis F 0 ∈ I → basis F 1 ∈ I := fun h => by
    have := I.lie_mem (x := basis F 2) h; rwa [lie_basis_two_zero] at this
  have h02 : basis F 0 ∈ I → basis F 2 ∈ I := fun h => by
    have := I.lie_mem (x := basis F 1) h; rw [lie_basis_one_zero] at this; exact hneg _ this
  have h12 : basis F 1 ∈ I → basis F 2 ∈ I := fun h => by
    have := I.lie_mem (x := basis F 0) h; rwa [lie_basis_zero_one] at this
  have h10 : basis F 1 ∈ I → basis F 0 ∈ I := fun h => by
    have := I.lie_mem (x := basis F 2) h; rw [lie_basis_two_one] at this; exact hneg _ this
  have h20 : basis F 2 ∈ I → basis F 0 ∈ I := fun h => by
    have := I.lie_mem (x := basis F 1) h; rwa [lie_basis_one_two] at this
  have h21 : basis F 2 ∈ I → basis F 1 ∈ I := fun h => by
    have := I.lie_mem (x := basis F 0) h; rw [lie_basis_zero_two] at this; exact hneg _ this
  fin_cases i <;> fin_cases j <;> simp_all

/-- Over every field `F`, `so(3)_F` is simple: its bracket is not zero, and its only ideals are `0`
and `so(3)_F`. -/
theorem isSimpleLie (F : Type*) [Field F] : IsSimpleLie F (So3LieAlgebra F) := by
  refine isSimpleLie_of_mem ⟨basis F 0, basis F 1, by
    rw [lie_basis_zero_one]; exact (basis F).ne_zero 2⟩ fun I x hx hx0 => ?_
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (StructAlg.ext fun k => h k)
  have hmem : x i • basis F i ∈ I := by
    rw [← add_lie_lie_basis]
    exact I.add_mem hx (I.lie_mem (I.lie_mem hx))
  exact lieIdeal_eq_top_of_basis (basis F) I
    (basis_mem_of_basis_mem I (lieIdeal_mem_of_smul_mem I hi hmem))

/-- Over every field `F`, `so(3)_F` is semisimple, since it is simple. -/
theorem isSemisimpleLie (F : Type*) [Field F] : IsSemisimpleLie F (So3LieAlgebra F) :=
  (isSimpleLie F).isSemisimpleLie

end So3LieAlgebra

end Catalogue
