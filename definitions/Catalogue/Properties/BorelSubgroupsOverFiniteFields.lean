import Catalogue.BorelSubgroupsOverFiniteFields
import Catalogue.Properties.UnitriangularGroupsOverFiniteFields
import Catalogue.Properties.Support.GroupFamiliesAffine
import Catalogue.Properties.Support.GroupFamiliesLinear

/-! The properties of the Borel subgroups `B_n(q)` of the invertible upper triangular `n × n`
matrices over `𝔽_q` that the record O000731 asserts: `B_n(q)` is solvable; `B_1(q) = 𝔽_q^×` is
abelian, cyclic, and nilpotent; for `n ≥ 2` and `q ≥ 3` the group is not nilpotent; for `n ≥ 3` it is
neither abelian nor simple; and for `n ≥ 2` it is not perfect. In Lean `B_n(K)` is the group of points
over a field `K` of the framework's Borel group, the invertible upper triangular matrices. The
diagonal `g ↦ (g_{11}, …, g_{nn})` is a homomorphism onto the torus `(K^×)^n` whose kernel is the
unitriangular group. -/

namespace Catalogue.BorelSubgroupsOverFiniteFields

open Catalogue.Properties Catalogue.Properties.GroupFamilies Catalogue.Properties.GroupFamiliesMatrices
  Catalogue.Properties.GroupFamiliesLinear OpenTanuki.AlgebraicGroups Matrix

variable (n : ℕ) (K : Type) [Field K]

/-- An invertible matrix lies in `B_n(K)` exactly when it is upper triangular. -/
theorem mem_iff (g : GL (Fin n) K) : g ∈ (MatrixAlgGroup.borel K n).points K ↔ g.val.BlockTriangular id :=
  MatrixAlgGroup.mem_points_borel K K g

/-- The unitriangular group `UT_n(K)` lies in `B_n(K)`. -/
theorem unipotent_le :
    (MatrixAlgGroup.unipotent K n).points K ≤ (MatrixAlgGroup.borel K n).points K := fun g hg =>
  (mem_iff n K g).2 ((UnitriangularGroupsOverFiniteFields.mem_iff n K g).1 hg).1

/-- The inclusion of `UT_n(K)` into `B_n(K)`. -/
noncomputable def ofUnitriangular : UnitriangularGroupsOverFiniteFields n K →* BorelSubgroupsOverFiniteFields n K :=
  Subgroup.inclusion (unipotent_le n K)

/-- The group `B_1(K)` is abelian, as a subgroup of `GL_1(K)`. -/
theorem isCommutative_one : IsCommutative (BorelSubgroupsOverFiniteFields 1 K) :=
  isCommutative_of_comm fun a b => Subtype.ext (GroupFamiliesAffine.gl_one_comm a.1 b.1)

/-- Let `K` be a finite field. Then `B_1(K)` is cyclic, as a subgroup of the cyclic group
`GL_1(K) ≅ K^×`. -/
theorem isCyclicGroup_one [Finite K] : IsCyclicGroup (BorelSubgroupsOverFiniteFields 1 K) :=
  have : IsCyclic (GL (Fin 1) K) := GroupFamiliesAffine.isCyclic_gl_one
  isCyclic_of_injective (Subgroup.subtype _) Subtype.val_injective

/-- The group `B_1(K)` is nilpotent. -/
theorem isNilpotentGroup_one : IsNilpotentGroup (BorelSubgroupsOverFiniteFields 1 K) :=
  isNilpotentGroup_of_comm (IsCommutative.comm (isCommutative_one K))

/-- Let `n ≥ 3`. Then the transvections `1 + e_{12}` and `1 + e_{23}`, which lie in `UT_n(K)`, do not
commute in `B_n(K)`. -/
theorem mul_ne (hn : 3 ≤ n) :
    ofUnitriangular n K (UnitriangularGroupsOverFiniteFields.u n K (i := ⟨0, by omega⟩)
        (j := ⟨1, by omega⟩) (by simp [Fin.lt_def])) *
      ofUnitriangular n K (UnitriangularGroupsOverFiniteFields.u n K (i := ⟨1, by omega⟩)
        (j := ⟨2, by omega⟩) (by simp [Fin.lt_def])) ≠
    ofUnitriangular n K (UnitriangularGroupsOverFiniteFields.u n K (i := ⟨1, by omega⟩)
        (j := ⟨2, by omega⟩) (by simp [Fin.lt_def])) *
      ofUnitriangular n K (UnitriangularGroupsOverFiniteFields.u n K (i := ⟨0, by omega⟩)
        (j := ⟨1, by omega⟩) (by simp [Fin.lt_def])) := by
  rw [← map_mul, ← map_mul]
  exact fun e => UnitriangularGroupsOverFiniteFields.u_mul_ne n K hn
    (Subgroup.inclusion_injective (unipotent_le n K) e)

/-- Let `n ≥ 3`. Then `B_n(K)` is not abelian. -/
theorem not_isCommutative (hn : 3 ≤ n) : ¬ IsCommutative (BorelSubgroupsOverFiniteFields n K) :=
  not_isCommutative_of_mul_ne (mul_ne n K hn)

/-- The diagonal entries of an element of `B_n(K)` are not zero. -/
theorem diag_ne_zero (g : BorelSubgroupsOverFiniteFields n K) (i : Fin n) : g.1.val i i ≠ 0 := by
  have hdet : g.1.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).1 g.1.isUnit |>.ne_zero
  rw [Matrix.det_of_isUpperTriangular ((mem_iff n K g.1).1 g.2)] at hdet
  exact Finset.prod_ne_zero_iff.1 hdet i (Finset.mem_univ i)

/-- The diagonal entries of a product of upper triangular matrices are the products of the diagonal
entries. -/
theorem diag_mul (g h : BorelSubgroupsOverFiniteFields n K) (i : Fin n) :
    (g * h).1.val i i = g.1.val i i * h.1.val i i := by
  rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)
  rcases lt_or_gt_of_ne hk with h' | h'
  · rw [(mem_iff n K g.1).1 g.2 h', zero_mul]
  · rw [(mem_iff n K h.1).1 h.2 h', mul_zero]

/-- The diagonal `g ↦ (g_{11}, …, g_{nn})` of `B_n(K)`, a homomorphism onto the torus `(K^×)^n`. -/
noncomputable def diagHom : BorelSubgroupsOverFiniteFields n K →* (Fin n → Kˣ) where
  toFun g i := Units.mk0 (g.1.val i i) (diag_ne_zero n K g i)
  map_one' := by funext i; ext; simp
  map_mul' g h := by
    funext i
    apply Units.ext
    simp only [Pi.mul_apply, Units.val_mul, Units.val_mk0]
    exact diag_mul n K g h i

/-- Let `K` be a finite field and `n ≥ 1`. Then `B_n(K)` is solvable: the kernel of the diagonal is the
unitriangular group, which is nilpotent, and the torus `(K^×)^n` is abelian. -/
theorem isSolvableGroup [Fintype K] (hn : 1 ≤ n) : IsSolvableGroup (BorelSubgroupsOverFiniteFields n K) := by
  have : Group.IsSolvable (UnitriangularGroupsOverFiniteFields n K) :=
    UnitriangularGroupsOverFiniteFields.isSolvableGroup n K hn
  have : Group.IsSolvable (Fin n → Kˣ) := Group.isSolvable_of_comm mul_comm
  refine Group.isSolvable_of_ker_le_range (ofUnitriangular n K) (diagHom n K) fun g hg => ?_
  have hd : ∀ i, g.1.val i i = 1 := fun i => by
    have := congrArg (fun f : Fin n → Kˣ => (f i : K)) hg
    simpa [diagHom] using this
  exact ⟨⟨g.1, (UnitriangularGroupsOverFiniteFields.mem_iff n K g.1).2 ⟨(mem_iff n K g.1).1 g.2, hd⟩⟩, rfl⟩

/-- Let `n ≥ 2` and let `K` be a finite field with at least three elements. Then `B_n(K)` is not
nilpotent: for `α ∉ {0, 1}`, the iterated commutators of `1 + e_{12}` and `diag(α, 1, …, 1)` are the
transvections `1 + (1 - α)^k e_{12} ≠ 1`. -/
theorem not_isNilpotentGroup [Fintype K] [DecidableEq K] (hn : 2 ≤ n) (hK : 3 ≤ Fintype.card K) :
    ¬ IsNilpotentGroup (BorelSubgroupsOverFiniteFields n K) := by
  obtain ⟨α, h0, h1⟩ := GroupFamiliesAffine.exists_ne_zero_ne_one hK
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set μ : Fin n → Kˣ := Function.update 1 i0 (Units.mk0 α h0)
  have hD : diagGL μ ∈ (MatrixAlgGroup.borel K n).points K :=
    (mem_iff n K _).2 (Matrix.blockTriangular_diagonal _)
  have hT : transvectionGL i0 i1 h01 (1 : K) ∈ (MatrixAlgGroup.borel K n).points K :=
    unipotent_le n K (UnitriangularGroupsOverFiniteFields.transvectionGL_mem n K
      (show i0 < i1 by simp [i0, i1, Fin.lt_def]) 1)
  refine not_isNilpotentGroup_of_iterComm (g := ⟨_, hT⟩) (h := ⟨_, hD⟩) fun k hk => ?_
  have this := iterComm_map (Subgroup.subtype _) ⟨_, hT⟩ ⟨_, hD⟩ k
  rw [hk, map_one] at this
  simp only [Subgroup.coe_subtype] at this
  rw [iterComm_transvectionGL_diagGL, transvectionGL_eq_one_iff] at this
  have hμ0 : (μ i0 : K) = α := by simp [μ]
  have hμ1 : (((μ i1)⁻¹ : Kˣ) : K) = 1 := by simp [μ, Function.update_of_ne h01.symm]
  rw [hμ0, hμ1, mul_one] at this
  exact pow_ne_zero k (sub_ne_zero.2 (Ne.symm h1)) this

/-- Let `n ≥ 3` and let `K` be a finite field. Then `B_n(K)` is not simple, since it is solvable and
not abelian. -/
theorem not_isSimpleGroup [Fintype K] (hn : 3 ≤ n) :
    ¬ IsSimpleGroup (BorelSubgroupsOverFiniteFields n K) :=
  not_isSimpleGroup_of_isSolvableGroup (isSolvableGroup n K (by omega)) (not_isCommutative n K hn)

/-- Let `n ≥ 2` and let `K` be a finite field. Then `B_n(K)` is not perfect, since it is solvable and
nontrivial. -/
theorem not_isPerfectGroup [Fintype K] (hn : 2 ≤ n) :
    ¬ IsPerfectGroup (BorelSubgroupsOverFiniteFields n K) := by
  have : Nontrivial (BorelSubgroupsOverFiniteFields n K) := by
    have := UnitriangularGroupsOverFiniteFields.u n K (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
      (by simp [Fin.lt_def])
    refine ⟨⟨ofUnitriangular n K (UnitriangularGroupsOverFiniteFields.u n K (i := ⟨0, by omega⟩)
      (j := ⟨1, by omega⟩) (by simp [Fin.lt_def])), 1, fun h => ?_⟩⟩
    have e := congrArg (fun g : BorelSubgroupsOverFiniteFields n K => (g.1 : Matrix (Fin n) (Fin n) K)
      ⟨0, by omega⟩ ⟨1, by omega⟩) h
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    simp [ofUnitriangular, UnitriangularGroupsOverFiniteFields.u, transvection_apply, hne] at e
  exact not_isPerfectGroup_of_isSolvableGroup (isSolvableGroup n K (by omega))

end Catalogue.BorelSubgroupsOverFiniteFields
