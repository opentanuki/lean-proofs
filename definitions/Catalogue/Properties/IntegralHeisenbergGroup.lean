import Catalogue.IntegralHeisenbergGroup
import Catalogue.Properties.Groups

/-! The properties of the integral Heisenberg group `H_3(ℤ)` that the record O000884 asserts.

* `H_3(ℤ)` is infinite (`infinite`) and not abelian (`not_isCommutative`).
* `H_3(ℤ)` is nilpotent (`isNilpotentGroup`), since every commutator is central, and hence
  solvable (`isSolvableGroup`).

The points of `H_3(ℤ)` are the integer matrices `[[1, a, c], [0, 1, b], [0, 0, 1]]`
(`IntegralHeisenbergGroup.val_eq`), which multiply as
`(a, b, c)(a', b', c') = (a + a', b + b', c + c' + ab')`. -/

namespace Catalogue.IntegralHeisenbergGroup

open OpenTanuki.AlgebraicGroups Catalogue.Properties
open scoped commutatorElement

/-- The integer matrix `[[1, a, c], [0, 1, b], [0, 0, 1]]`. -/
def heisMatrix (a b c : ℤ) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℤ :=
  !![1, a, c; 0, 1, b; 0, 0, 1]

theorem heisMatrix_mul (a b c a' b' c' : ℤ) :
    heisMatrix a b c * heisMatrix a' b' c' = heisMatrix (a + a') (b + b') (c + c' + a * b') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [heisMatrix, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem heisMatrix_zero : heisMatrix 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The invertible matrix `[[1, a, c], [0, 1, b], [0, 0, 1]]`, with inverse
`[[1, -a, ab - c], [0, 1, -b], [0, 0, 1]]`. -/
def heisGL (a b c : ℤ) : GL (Fin (1 + 2)) ℤ :=
  ⟨heisMatrix a b c, heisMatrix (-a) (-b) (a * b - c),
    by rw [heisMatrix_mul, ← heisMatrix_zero]; congr 1 <;> ring,
    by rw [heisMatrix_mul, ← heisMatrix_zero]; congr 1 <;> ring⟩

theorem heisGL_mem (a b c : ℤ) : heisGL a b c ∈ (MatrixAlgGroup.heisenberg.{0, 0} ℤ 1).points ℤ := by
  rw [MatrixAlgGroup.mem_points_heisenberg]
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [MatrixAlgGroup.HeisenbergFree, heisGL, heisMatrix]

/-- The point `(a, b, c)` of `H_3(ℤ)`, the matrix `[[1, a, c], [0, 1, b], [0, 0, 1]]`. -/
def heis (a b c : ℤ) : IntegralHeisenbergGroup := ⟨heisGL a b c, heisGL_mem a b c⟩

/-- The entry `(i, j)` of a point of `H_3(ℤ)`. -/
def entry (g : IntegralHeisenbergGroup) (i j : Fin (1 + 2)) : ℤ :=
  ((g : GL (Fin (1 + 2)) ℤ) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℤ) i j

/-- Every point of `H_3(ℤ)` is the matrix `[[1, a, c], [0, 1, b], [0, 0, 1]]` of its entries
`a`, `b`, `c` in the positions `(0, 1)`, `(1, 2)`, `(0, 2)`. -/
theorem val_eq (g : IntegralHeisenbergGroup) :
    ((g : GL (Fin (1 + 2)) ℤ) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℤ) =
      heisMatrix (entry g 0 1) (entry g 1 2) (entry g 0 2) := by
  have hg := (MatrixAlgGroup.mem_points_heisenberg ℤ ℤ (g : GL (Fin (1 + 2)) ℤ)).mp g.prop
  ext i j
  by_cases hij : MatrixAlgGroup.HeisenbergFree i j
  · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  · rw [hg i j hij]
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

theorem mul_val (g h : IntegralHeisenbergGroup) :
    ((g * h : IntegralHeisenbergGroup) : GL (Fin (1 + 2)) ℤ) =
      (g : GL (Fin (1 + 2)) ℤ) * (h : GL (Fin (1 + 2)) ℤ) := rfl

theorem val_mul (g h : IntegralHeisenbergGroup) :
    (((g * h : IntegralHeisenbergGroup) : GL (Fin (1 + 2)) ℤ) :
      Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℤ) =
      heisMatrix (entry g 0 1 + entry h 0 1) (entry g 1 2 + entry h 1 2)
        (entry g 0 2 + entry h 0 2 + entry g 0 1 * entry h 1 2) := by
  rw [mul_val, Units.val_mul, val_eq g, val_eq h, heisMatrix_mul]

theorem entry_mul (g h : IntegralHeisenbergGroup) :
    entry (g * h) 0 1 = entry g 0 1 + entry h 0 1 ∧ entry (g * h) 1 2 = entry g 1 2 + entry h 1 2 ∧
      entry (g * h) 0 2 = entry g 0 2 + entry h 0 2 + entry g 0 1 * entry h 1 2 := by
  have := val_mul g h
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [entry]
    rw [this]
    rfl

theorem ext_entry {g h : IntegralHeisenbergGroup} (h01 : entry g 0 1 = entry h 0 1)
    (h12 : entry g 1 2 = entry h 1 2) (h02 : entry g 0 2 = entry h 0 2) : g = h :=
  Subtype.ext (Units.ext (by rw [val_eq g, val_eq h, h01, h12, h02]))

theorem entry_heis (a b c : ℤ) :
    entry (heis a b c) 0 1 = a ∧ entry (heis a b c) 1 2 = b ∧ entry (heis a b c) 0 2 = c :=
  ⟨rfl, rfl, rfl⟩

/-- The homomorphism `(a, b, c) ↦ (a, b)` from `H_3(ℤ)` to `ℤ²`, written multiplicatively. -/
def abelianization : IntegralHeisenbergGroup →* Multiplicative (ℤ × ℤ) where
  toFun g := Multiplicative.ofAdd (entry g 0 1, entry g 1 2)
  map_one' := rfl
  map_mul' g h := by
    rw [(entry_mul g h).1, (entry_mul g h).2.1]
    rfl

/-- Let `x` and `y` be points of `H_3(ℤ)`. Then their commutator `x y x⁻¹ y⁻¹` is central. -/
theorem commutator_mem_center (x y : IntegralHeisenbergGroup) :
    ⁅x, y⁆ ∈ Subgroup.center IntegralHeisenbergGroup := by
  have hk : abelianization ⁅x, y⁆ = 1 := by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  have h01 : entry ⁅x, y⁆ 0 1 = 0 := congrArg (fun p => (Multiplicative.toAdd p).1) hk
  have h12 : entry ⁅x, y⁆ 1 2 = 0 := congrArg (fun p => (Multiplicative.toAdd p).2) hk
  rw [Subgroup.mem_center_iff]
  intro z
  obtain ⟨a1, b1, c1⟩ := entry_mul z ⁅x, y⁆
  obtain ⟨a2, b2, c2⟩ := entry_mul ⁅x, y⁆ z
  refine ext_entry ?_ ?_ ?_
  · rw [a1, a2, h01, add_zero, zero_add]
  · rw [b1, b2, h12, add_zero, zero_add]
  · rw [c1, c2, h01, h12, mul_zero, zero_mul, add_zero, add_zero, add_comm]

/-- The integral Heisenberg group `H_3(ℤ)` is infinite, since the points `(k, 0, 0)` for `k ∈ ℤ`
are pairwise distinct. -/
theorem infinite : Infinite IntegralHeisenbergGroup :=
  Infinite.of_injective (fun k : ℤ => heis k 0 0) fun a b h =>
    (entry_heis a 0 0).1.symm.trans ((congrArg (fun g => entry g 0 1) h).trans (entry_heis b 0 0).1)

/-- The integral Heisenberg group `H_3(ℤ)` is not abelian, since the points `(1, 0, 0)` and
`(0, 1, 0)` do not commute: their products in the two orders have the entries `1` and `0` in the
position `(0, 2)`. -/
theorem not_isCommutative : ¬ IsCommutative IntegralHeisenbergGroup := by
  intro h
  have := congrArg (fun g => entry g 0 2) (h.is_comm.comm (heis 1 0 0) (heis 0 1 0))
  simp only [(entry_mul _ _).2.2, entry_heis] at this
  norm_num at this

/-- The integral Heisenberg group `H_3(ℤ)` is nilpotent, of class at most `2`, since every
commutator is central. -/
theorem isNilpotentGroup : IsNilpotentGroup IntegralHeisenbergGroup := by
  refine ⟨⟨2, eq_top_iff.mpr fun x _ => ?_⟩⟩
  rw [Subgroup.mem_upperCentralSeries_succ_iff]
  intro y
  rw [Subgroup.upperCentralSeries_one]
  exact commutator_mem_center x y

/-- The integral Heisenberg group `H_3(ℤ)` is solvable, since it is nilpotent. -/
theorem isSolvableGroup : IsSolvableGroup IntegralHeisenbergGroup := by
  have : Group.IsNilpotent IntegralHeisenbergGroup := isNilpotentGroup
  exact inferInstanceAs (Group.IsSolvable IntegralHeisenbergGroup)

end Catalogue.IntegralHeisenbergGroup
