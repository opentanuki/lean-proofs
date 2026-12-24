import Catalogue.LorentzGroup
import Catalogue.LorentzLieAlgebra
import Catalogue.Properties.Families.OrthogonalGroups

/-! The properties of the Lorentz group `O(1, 3)`, the isometry group of the Minkowski form
`η = diag(-1, 1, 1, 1)`, that the record O000858 asserts, and the identification of its Lie
algebra with the record O000325.

* `O(1, 3)` is not abelian over a nonzero commutative ring (`not_isAbelianAlgGroup`).
* `O(1, 3)` over a field of characteristic other than `2` is not connected
  (`not_isConnectedAlgGroup`).
* `O(1, 3)` over `ℝ` is not compact (`not_isCompactAlgGroup`).
* The Lie algebra of `O(1, 3)` over a commutative ring in which `2` is not a zero divisor is the
  Lorentz algebra `so(1,3)` (`nonempty_lieAlgebraEquiv`). -/

namespace Catalogue.LorentzGroup

open OpenTanuki.AlgebraicGroups Catalogue.Properties Catalogue.Properties.OrthogonalGroups Matrix

universe u

theorem lorentzSigns_mul_self {S : Type*} [CommRing S] (k : Fin 4) :
    (![-1, 1, 1, 1] : Fin 4 → S) k * ![-1, 1, 1, 1] k = 1 := by
  fin_cases k <;> simp

/-- Let `R` be a nonzero commutative ring. Then the Lorentz group `O(1, 3)` over `R` is not
abelian: the quarter turns about the third and the first spatial axes preserve `η` and do not
commute. -/
theorem not_isAbelianAlgGroup (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsAbelianAlgGroup (LorentzGroup.{u, u} R) := by
  rw [LorentzGroup, lorentzForm_eq_diagonal]
  refine not_isAbelianAlgGroup_of_mem
    (formUnit_mem_formIsometry _ lorentzSigns_mul_self _ (quarterTurn_form 1 2 _ rfl))
    (formUnit_mem_formIsometry _ lorentzSigns_mul_self _ (quarterTurn_form 2 3 _ rfl))
    fun h => quarterTurn_mul_quarterTurn_ne (S := R) (m := 4) (i := 1) (j := 2) (k := 3)
      (by decide) (by decide) (by decide) ?_
  simpa using congrArg (fun g : GL (Fin 4) R => (g : Matrix (Fin 4) (Fin 4) R)) h

/-- Let `F` be a field of characteristic other than `2`. Then the Lorentz group `O(1, 3)` over
`F` is not connected. -/
theorem not_isConnectedAlgGroup (F : Type u) [Field F] (h2 : (2 : F) ≠ 0) :
    ¬ IsConnectedAlgGroup (LorentzGroup.{u, u} F) := by
  rw [LorentzGroup, lorentzForm_eq_diagonal]
  exact not_isConnectedAlgGroup_formIsometry h2 _ (by simp [det_diagonal, Fin.prod_univ_four])
    (formUnit _ lorentzSigns_mul_self (diagReflection 1) (diagReflection_form _ _))
    (formUnit_mem_formIsometry _ _ _ _) (by rw [formUnit_val, det_diagReflection])

/-- The Lorentz group `O(1, 3)` over `ℝ` is not compact: it contains the boosts along the first
spatial axis, whose entry in the first spatial row and column is unbounded. -/
theorem not_isCompactAlgGroup : ¬ IsCompactAlgGroup (LorentzGroup.{0, 0} ℝ) := by
  rw [LorentzGroup, lorentzForm_eq_diagonal]
  refine not_isCompactAlgGroup_of_unbounded 1 1 fun C => ?_
  obtain ⟨c, s, hcs, hC⟩ := exists_hyperbolic C
  obtain ⟨A, hA, -, hAii⟩ := exists_boost (![-1, 1, 1, 1] : Fin 4 → ℝ) (i := (1 : Fin 4))
    (j := (0 : Fin 4)) (by decide) rfl rfl c s hcs
  exact ⟨A, ⟨formUnit _ lorentzSigns_mul_self A hA, formUnit_mem_formIsometry _ _ _ _, rfl⟩,
    hAii ▸ hC⟩

/-- Let `R` be a commutative ring in which `2` is not a zero divisor. Then the Lie algebra of the
Lorentz group `O(1, 3)` over `R` is isomorphic to the Lorentz algebra `so(1,3)` over `R`. -/
theorem nonempty_lieAlgebraEquiv (R : Type u) [CommRing R] (h2 : IsLeftRegular (2 : R)) :
    Nonempty ((LorentzGroup.{u, u} R).lieAlgebra R ≃ₗ⁅R⁆ LorentzLieAlgebra R) :=
  ⟨MatrixAlgGroup.lieAlgebraEquiv_lorentz R h2⟩

end Catalogue.LorentzGroup
