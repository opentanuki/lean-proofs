import Catalogue.Properties.Families.TriangularAndHeisenbergGroups
import OpenTanuki.AlgebraicGroups.HeisenbergLie

/-! The properties of the Heisenberg groups `H_{2m+1}` that the record O000875 asserts, and the
Lie-algebra relationship of the Heisenberg Lie algebras O000204 with them. The group
`H_{2m+1}` consists of the matrices `[[1, xᵀ, z], [0, I, y], [0, 0, 1]]` of degree `m + 2`.

* `H_{2m+1}` is nilpotent and solvable over every commutative ring (`isNilpotentAlgGroup`,
  `isSolvableAlgGroup`), since its points are unitriangular.
* `H_{2m+1}` is unipotent over every commutative ring, more generally than over a field
  (`isUnipotentAlgGroup`).
* `H_{2m+1}` is not abelian for `m ≥ 1` over a nonzero ring (`not_isAbelianAlgGroup`).
* `H_{2m+1}` is connected over every integral domain, more generally than over a field
  (`isConnectedAlgGroup`).
* The Lie algebra of `H_{2m+1}` over a field `F` is the Heisenberg Lie algebra `𝔥_{2m+1}(F)`
  (`nonempty_lieAlgebraEquiv`). -/

namespace Catalogue.HeisenbergGroups

open OpenTanuki.AlgebraicGroups Catalogue.Properties

universe u v

/-- Let `m ≥ 1` and let `R` be a commutative ring. Then the Heisenberg group `H_{2m+1}` over `R`
is nilpotent: its points over every commutative `R`-algebra form a nilpotent group. -/
theorem isNilpotentAlgGroup (m : ℕ) (R : Type u) [CommRing R] :
    IsNilpotentAlgGroup (HeisenbergGroups.{u, v} m R) := fun S _ _ => by
  have := unipotent_isNilpotent R (m + 2) S
  exact isNilpotent_of_le (heisenberg_le_unipotent R S m)

/-- Let `m ≥ 1` and let `R` be a commutative ring. Then the Heisenberg group `H_{2m+1}` over `R`
is solvable. -/
theorem isSolvableAlgGroup (m : ℕ) (R : Type u) [CommRing R] :
    IsSolvableAlgGroup (HeisenbergGroups.{u, v} m R) :=
  (isNilpotentAlgGroup m R).isSolvableAlgGroup

/-- Let `m ≥ 1` and let `R` be a commutative ring. Then the Heisenberg group `H_{2m+1}` over `R`
is unipotent: for every point `g` over every commutative `R`-algebra, `g - 1` is nilpotent. -/
theorem isUnipotentAlgGroup (m : ℕ) (R : Type u) [CommRing R] :
    IsUnipotentAlgGroup (HeisenbergGroups.{u, v} m R) := fun S _ _ _ hg =>
  unipotent_isNilpotent_sub_one R (m + 2) S (heisenberg_le_unipotent R S m hg)

/-- Let `m ≥ 1` and let `R` be a nonzero commutative ring. Then the Heisenberg group `H_{2m+1}`
over `R` is not abelian, since the points `1 + E_{0,1}` and `1 + E_{1,m+1}`, with coordinates
`x = e_1` and `y = e_1`, do not commute. -/
theorem not_isAbelianAlgGroup {m : ℕ} (hm : 1 ≤ m) (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsAbelianAlgGroup (HeisenbergGroups.{u, u} m R) := by
  have h01 : (⟨0, by omega⟩ : Fin (m + 2)) ≠ ⟨1, by omega⟩ := by simp
  have h1m : (⟨1, by omega⟩ : Fin (m + 2)) ≠ ⟨m + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
  have h0m : (⟨0, by omega⟩ : Fin (m + 2)) ≠ ⟨m + 1, by omega⟩ := by simp [Fin.ext_iff]
  have hmem : ∀ (a b : Fin (m + 2)) (hab : a ≠ b), MatrixAlgGroup.HeisenbergFree a b →
      transvectionGL a b hab (1 : R) ∈ (HeisenbergGroups.{u, u} m R).points R := by
    intro a b hab hfree
    rw [HeisenbergGroups, MatrixAlgGroup.mem_points_heisenberg]
    intro i j hij
    simp only [transvectionGL_val, Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact absurd hfree hij
    · rw [add_zero]
  exact not_isAbelianAlgGroup_of_mem
    (hmem _ _ h01 ⟨by simp, Or.inl rfl⟩) (hmem _ _ h1m ⟨by simp; omega, Or.inr rfl⟩)
    (transvection_mul_ne h01 h1m h0m)

/-- Let `m ≥ 1` and let `R` be an integral domain. Then the Heisenberg group `H_{2m+1}` over `R`
is connected: its coordinate ring is the polynomial ring in the coordinates `x`, `y`, and `z`. -/
theorem isConnectedAlgGroup (m : ℕ) (R : Type u) [CommRing R] [IsDomain R] :
    IsConnectedAlgGroup (HeisenbergGroups.{u, u} m R) :=
  isConnectedAlgGroup_of_unitriangular_pattern _
    (fun i j : Fin (m + 2) => ¬ MatrixAlgGroup.HeisenbergFree i j)
    (fun _ _ h => Fin.lt_def.mpr (not_not.mp h).1) fun S _ _ g =>
      MatrixAlgGroup.mem_points_heisenberg R S g

/-- Let `m ≥ 1` and let `F` be a field. Then the Lie algebra of the Heisenberg group `H_{2m+1}`
over `F` is isomorphic to the Heisenberg Lie algebra `𝔥_{2m+1}(F)`. -/
theorem nonempty_lieAlgebraEquiv (m : ℕ) (F : Type u) [Field F] :
    Nonempty ((HeisenbergGroups.{u, u} m F).lieAlgebra F ≃ₗ⁅F⁆ HeisenbergLieAlgebras m F) :=
  ⟨MatrixAlgGroup.lieAlgebraEquiv_heisenberg m F⟩

end Catalogue.HeisenbergGroups
