import Catalogue.Properties.Families.TriangularAndHeisenbergGroups

/-! The properties of the unitriangular groups `UT_n` that the record O000874 asserts, and the
Lie-algebra relationship of the strictly upper triangular Lie algebras O000212 with them.

* `UT_n` is nilpotent and solvable over every commutative ring (`isNilpotentAlgGroup`,
  `isSolvableAlgGroup`): the matrices `g` with `g - 1` in the band of width `k + 1` form a
  descending central series that reaches the identity at `k = n - 1`.
* `UT_n` is unipotent over every commutative ring, more generally than over a field
  (`isUnipotentAlgGroup`).
* `UT_n` is abelian for `n ≤ 2` (`isAbelianAlgGroup`) and not abelian for `n ≥ 3` over a nonzero
  ring (`not_isAbelianAlgGroup`).
* `UT_n` is connected over every integral domain, more generally than over a field
  (`isConnectedAlgGroup`).
* The Lie algebra of `UT_n` over a field `F` is the Lie algebra `𝔫_n(F)` of strictly upper
  triangular matrices (`nonempty_lieAlgebraEquiv`). -/

namespace Catalogue.UnitriangularGroups

open OpenTanuki.AlgebraicGroups Catalogue.Properties

universe u v

/-- Let `n ≥ 1` and let `R` be a commutative ring. Then the unitriangular group `UT_n` over `R`
is nilpotent: its points over every commutative `R`-algebra form a nilpotent group. -/
theorem isNilpotentAlgGroup (n : ℕ) (R : Type u) [CommRing R] :
    IsNilpotentAlgGroup (UnitriangularGroups.{u, v} n R) := fun S _ _ =>
  unipotent_isNilpotent R n S

/-- Let `n ≥ 1` and let `R` be a commutative ring. Then the unitriangular group `UT_n` over `R`
is solvable. -/
theorem isSolvableAlgGroup (n : ℕ) (R : Type u) [CommRing R] :
    IsSolvableAlgGroup (UnitriangularGroups.{u, v} n R) :=
  (isNilpotentAlgGroup n R).isSolvableAlgGroup

/-- Let `n ≥ 1` and let `R` be a commutative ring. Then the unitriangular group `UT_n` over `R`
is unipotent: for every point `g` over every commutative `R`-algebra, `g - 1` is nilpotent. -/
theorem isUnipotentAlgGroup (n : ℕ) (R : Type u) [CommRing R] :
    IsUnipotentAlgGroup (UnitriangularGroups.{u, v} n R) := fun S _ _ _ hg =>
  unipotent_isNilpotent_sub_one R n S hg

/-- Let `n ≤ 2` and let `R` be a commutative ring. Then the unitriangular group `UT_n` over `R`
is abelian, since the product of two strictly upper triangular `n × n` matrices vanishes. -/
theorem isAbelianAlgGroup {n : ℕ} (hn : n ≤ 2) (R : Type u) [CommRing R] :
    IsAbelianAlgGroup (UnitriangularGroups.{u, v} n R) := by
  intro S _ _
  refine ⟨⟨fun g h => Subtype.ext (Units.ext ?_)⟩⟩
  have hg := unipotent_isBand_one R n S g.property
  have hh := unipotent_isBand_one R n S h.property
  have h1 := (hg.mul hh).eq_zero (by omega)
  have h2 := (hh.mul hg).eq_zero (by omega)
  simp only [Subgroup.coe_mul, Units.val_mul]
  rw [← sub_eq_zero]
  have e : (g : GL (Fin n) S).val * (h : GL (Fin n) S).val -
      (h : GL (Fin n) S).val * (g : GL (Fin n) S).val =
      ((g : GL (Fin n) S).val - 1) * ((h : GL (Fin n) S).val - 1) -
        ((h : GL (Fin n) S).val - 1) * ((g : GL (Fin n) S).val - 1) := by noncomm_ring
  rw [e, h1, h2, sub_zero]

/-- Let `n ≥ 3` and let `R` be a nonzero commutative ring. Then the unitriangular group `UT_n`
over `R` is not abelian, since the transvections `1 + E_12` and `1 + E_23` do not commute. -/
theorem not_isAbelianAlgGroup {n : ℕ} (hn : 3 ≤ n) (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsAbelianAlgGroup (UnitriangularGroups.{u, u} n R) :=
  not_isAbelianAlgGroup_of_transvections hn _ fun _ _ hij =>
    (MatrixAlgGroup.mem_points_unipotent R R _).mpr (transvection_unitriangular hij 1)

/-- Let `n ≥ 1` and let `R` be an integral domain. Then the unitriangular group `UT_n` over `R`
is connected: its coordinate ring is the polynomial ring in the entries above the diagonal. -/
theorem isConnectedAlgGroup (n : ℕ) (R : Type u) [CommRing R] [IsDomain R] :
    IsConnectedAlgGroup (UnitriangularGroups.{u, u} n R) :=
  isConnectedAlgGroup_of_unitriangular_pattern _ (fun i j : Fin n => j ≤ i)
    (fun _ _ h => not_le.mp h) fun S _ _ g => by
      rw [UnitriangularGroups, MatrixAlgGroup.unipotent, MatrixAlgGroup.mem_points_patternGroup]
      rfl

/-- Let `n ≥ 1` and let `F` be a field. Then the Lie algebra of the unitriangular group `UT_n`
over `F` is isomorphic to the Lie algebra `𝔫_n(F)` of strictly upper triangular `n × n`
matrices. -/
theorem nonempty_lieAlgebraEquiv (n : ℕ) (F : Type u) [Field F] :
    Nonempty ((UnitriangularGroups.{u, u} n F).lieAlgebra F ≃ₗ⁅F⁆ TriangularLieAlgebras n true F) :=
  ⟨MatrixAlgGroup.lieAlgebraEquiv_unipotent n F⟩

end Catalogue.UnitriangularGroups
