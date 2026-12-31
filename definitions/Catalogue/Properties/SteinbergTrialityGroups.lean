import Catalogue.SteinbergTrialityGroups
import Catalogue.SteinbergTrialityGroupAlgebras
import Catalogue.Properties.ChevalleyGroupsD4Tables
import Catalogue.Properties.Support.SteinbergTwist

/-! The group properties that the record O000514 asserts of the Steinberg groups `{}^3D_4(q^3)`, and
the noncommutativity of their group algebras (record O000558).

The twisting map `σ(A) = P A^{[q]} P⁻¹` of the triality symmetry of the Dynkin diagram of type $D_4$ fixes the root elements `x_γ(±1)` of the
roots `γ ∈ [1, 10, 11, 13, 22, 23]`, which form a root system of type $A_2$ fixed by the symmetry: the integer
entries of these matrices satisfy `B_{π(i) π(j)} = s_i s_j B_{ij}`, checked entry by entry, and
`n^q = n` for every integer `n` in characteristic `p`. They lie in `U` or `V`, so they are
generators of `{}^3D_4(q^3)`. Each of them is a commutator `[x_a(±1), x_b(1)]` of two others, so they
form a set closed under commutators that contains elements other than `1`: the Steinberg group is
not solvable (`not_isSolvableGroup`), hence not nilpotent (`not_isNilpotentGroup`), and two of them
do not commute, so it is not abelian (`not_isCommutative`), not cyclic, and its group algebra over a
nonzero commutative ring is not commutative (`groupAlgebra_not_isCommutative`). -/

namespace Catalogue.Properties.SteinbergTrialityGroups

open Catalogue.SimpleGroupsLieType Catalogue.Properties.ChevalleyRootElements
  Catalogue.Properties.ChevalleyCommutators Catalogue.Properties.SteinbergTwist
  Catalogue.SimpleGroupsData Catalogue.Properties.ChevalleyGroupsD4Tables
open scoped commutatorElement

/-- The permutation of the basis of the symmetry is injective. -/
theorem perm_injective : Function.Injective SteinbergTrialityGroups.symmetry.perm := by decide +kernel

theorem inv_1 : checkInv 1 = true := by decide +kernel

theorem inv_10 : checkInv 10 = true := by decide +kernel

theorem inv_11 : checkInv 11 = true := by decide +kernel

theorem inv_13 : checkInv 13 = true := by decide +kernel

theorem inv_22 : checkInv 22 = true := by decide +kernel

theorem inv_23 : checkInv 23 = true := by decide +kernel

/-- The entries of `x_{1}(1)` are compatible with the signed permutation. -/
theorem sym_1_pos : ∀ i j : Fin D4.data.dim,
    colEntry ((tabs.getD 1 .leaf).col (SteinbergTrialityGroups.symmetry.perm j)) (SteinbergTrialityGroups.symmetry.perm i) (1) =
      SteinbergTrialityGroups.symmetry.sign i * SteinbergTrialityGroups.symmetry.sign j * colEntry ((tabs.getD 1 .leaf).col j) i (1) := by
  decide +kernel

/-- The entries of `x_{1}(-1)` are compatible with the signed permutation. -/
theorem sym_1_neg : ∀ i j : Fin D4.data.dim,
    colEntry ((tabs.getD 1 .leaf).col (SteinbergTrialityGroups.symmetry.perm j)) (SteinbergTrialityGroups.symmetry.perm i) (-1) =
      SteinbergTrialityGroups.symmetry.sign i * SteinbergTrialityGroups.symmetry.sign j * colEntry ((tabs.getD 1 .leaf).col j) i (-1) := by
  decide +kernel

/-- The entries of `x_{10}(1)` are compatible with the signed permutation. -/
theorem sym_10_pos : ∀ i j : Fin D4.data.dim,
    colEntry ((tabs.getD 10 .leaf).col (SteinbergTrialityGroups.symmetry.perm j)) (SteinbergTrialityGroups.symmetry.perm i) (1) =
      SteinbergTrialityGroups.symmetry.sign i * SteinbergTrialityGroups.symmetry.sign j * colEntry ((tabs.getD 10 .leaf).col j) i (1) := by
  decide +kernel

/-- The entries of `x_{10}(-1)` are compatible with the signed permutation. -/
theorem sym_10_neg : ∀ i j : Fin D4.data.dim,
    colEntry ((tabs.getD 10 .leaf).col (SteinbergTrialityGroups.symmetry.perm j)) (SteinbergTrialityGroups.symmetry.perm i) (-1) =
      SteinbergTrialityGroups.symmetry.sign i * SteinbergTrialityGroups.symmetry.sign j * colEntry ((tabs.getD 10 .leaf).col j) i (-1) := by
  decide +kernel

/-- The entries of `x_{11}(1)` are compatible with the signed permutation. -/
theorem sym_11_pos : ∀ i j : Fin D4.data.dim,
    colEntry ((tabs.getD 11 .leaf).col (SteinbergTrialityGroups.symmetry.perm j)) (SteinbergTrialityGroups.symmetry.perm i) (1) =
      SteinbergTrialityGroups.symmetry.sign i * SteinbergTrialityGroups.symmetry.sign j * colEntry ((tabs.getD 11 .leaf).col j) i (1) := by
  decide +kernel

/-- The entries of `x_{11}(-1)` are compatible with the signed permutation. -/
theorem sym_11_neg : ∀ i j : Fin D4.data.dim,
    colEntry ((tabs.getD 11 .leaf).col (SteinbergTrialityGroups.symmetry.perm j)) (SteinbergTrialityGroups.symmetry.perm i) (-1) =
      SteinbergTrialityGroups.symmetry.sign i * SteinbergTrialityGroups.symmetry.sign j * colEntry ((tabs.getD 11 .leaf).col j) i (-1) := by
  decide +kernel

/-- The entries of `x_{13}(1)` are compatible with the signed permutation. -/
theorem sym_13_pos : ∀ i j : Fin D4.data.dim,
    colEntry ((tabs.getD 13 .leaf).col (SteinbergTrialityGroups.symmetry.perm j)) (SteinbergTrialityGroups.symmetry.perm i) (1) =
      SteinbergTrialityGroups.symmetry.sign i * SteinbergTrialityGroups.symmetry.sign j * colEntry ((tabs.getD 13 .leaf).col j) i (1) := by
  decide +kernel

/-- The entries of `x_{13}(-1)` are compatible with the signed permutation. -/
theorem sym_13_neg : ∀ i j : Fin D4.data.dim,
    colEntry ((tabs.getD 13 .leaf).col (SteinbergTrialityGroups.symmetry.perm j)) (SteinbergTrialityGroups.symmetry.perm i) (-1) =
      SteinbergTrialityGroups.symmetry.sign i * SteinbergTrialityGroups.symmetry.sign j * colEntry ((tabs.getD 13 .leaf).col j) i (-1) := by
  decide +kernel

/-- The entries of `x_{22}(1)` are compatible with the signed permutation. -/
theorem sym_22_pos : ∀ i j : Fin D4.data.dim,
    colEntry ((tabs.getD 22 .leaf).col (SteinbergTrialityGroups.symmetry.perm j)) (SteinbergTrialityGroups.symmetry.perm i) (1) =
      SteinbergTrialityGroups.symmetry.sign i * SteinbergTrialityGroups.symmetry.sign j * colEntry ((tabs.getD 22 .leaf).col j) i (1) := by
  decide +kernel

/-- The entries of `x_{22}(-1)` are compatible with the signed permutation. -/
theorem sym_22_neg : ∀ i j : Fin D4.data.dim,
    colEntry ((tabs.getD 22 .leaf).col (SteinbergTrialityGroups.symmetry.perm j)) (SteinbergTrialityGroups.symmetry.perm i) (-1) =
      SteinbergTrialityGroups.symmetry.sign i * SteinbergTrialityGroups.symmetry.sign j * colEntry ((tabs.getD 22 .leaf).col j) i (-1) := by
  decide +kernel

/-- The entries of `x_{23}(1)` are compatible with the signed permutation. -/
theorem sym_23_pos : ∀ i j : Fin D4.data.dim,
    colEntry ((tabs.getD 23 .leaf).col (SteinbergTrialityGroups.symmetry.perm j)) (SteinbergTrialityGroups.symmetry.perm i) (1) =
      SteinbergTrialityGroups.symmetry.sign i * SteinbergTrialityGroups.symmetry.sign j * colEntry ((tabs.getD 23 .leaf).col j) i (1) := by
  decide +kernel

/-- The entries of `x_{23}(-1)` are compatible with the signed permutation. -/
theorem sym_23_neg : ∀ i j : Fin D4.data.dim,
    colEntry ((tabs.getD 23 .leaf).col (SteinbergTrialityGroups.symmetry.perm j)) (SteinbergTrialityGroups.symmetry.perm i) (-1) =
      SteinbergTrialityGroups.symmetry.sign i * SteinbergTrialityGroups.symmetry.sign j * colEntry ((tabs.getD 23 .leaf).col j) i (-1) := by
  decide +kernel

/-- The commutator relation `[x_{11}(-1 t), x_{22}(1)] = x_{1}(t)`. -/
theorem rel_1 : checkComm (1, 11, 22, -1, 1) = true := by decide +kernel

/-- The commutator relation `[x_{11}(1 t), x_{13}(1)] = x_{10}(t)`. -/
theorem rel_10 : checkComm (10, 11, 13, 1, 1) = true := by decide +kernel

/-- The commutator relation `[x_{1}(-1 t), x_{10}(1)] = x_{11}(t)`. -/
theorem rel_11 : checkComm (11, 1, 10, -1, 1) = true := by decide +kernel

/-- The commutator relation `[x_{10}(-1 t), x_{23}(1)] = x_{13}(t)`. -/
theorem rel_13 : checkComm (13, 10, 23, -1, 1) = true := by decide +kernel

/-- The commutator relation `[x_{1}(1 t), x_{23}(1)] = x_{22}(t)`. -/
theorem rel_22 : checkComm (22, 1, 23, 1, 1) = true := by decide +kernel

/-- The commutator relation `[x_{13}(1 t), x_{22}(1)] = x_{23}(t)`. -/
theorem rel_23 : checkComm (23, 13, 22, 1, 1) = true := by decide +kernel

section Group

variable (p f : ℕ) [Fact p.Prime]

/-- The roots whose root elements are used. -/
def roots : List ℕ := [1, 10, 11, 13, 22, 23]

theorem tw {g : ℕ} (hg : g ∈ roots) {z : ℤ} (hz : z = 1 ∨ z = -1) :
    twist SteinbergTrialityGroups.symmetry (p ^ f) (D4.data.rootElement (GaloisField p (3 * f)) g (z : GaloisField p (3 * f))) =
      D4.data.rootElement (GaloisField p (3 * f)) g (z : GaloisField p (3 * f)) := by
  simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hz with rfl | rfl
  · rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact twist_rootElement ChevalleyGroupsD4Tables.tablesFor (by decide +kernel) _ perm_injective _ sym_1_pos _ _ (intCast_pow_eq p _ f)
    · exact twist_rootElement ChevalleyGroupsD4Tables.tablesFor (by decide +kernel) _ perm_injective _ sym_10_pos _ _ (intCast_pow_eq p _ f)
    · exact twist_rootElement ChevalleyGroupsD4Tables.tablesFor (by decide +kernel) _ perm_injective _ sym_11_pos _ _ (intCast_pow_eq p _ f)
    · exact twist_rootElement ChevalleyGroupsD4Tables.tablesFor (by decide +kernel) _ perm_injective _ sym_13_pos _ _ (intCast_pow_eq p _ f)
    · exact twist_rootElement ChevalleyGroupsD4Tables.tablesFor (by decide +kernel) _ perm_injective _ sym_22_pos _ _ (intCast_pow_eq p _ f)
    · exact twist_rootElement ChevalleyGroupsD4Tables.tablesFor (by decide +kernel) _ perm_injective _ sym_23_pos _ _ (intCast_pow_eq p _ f)
  · rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact twist_rootElement ChevalleyGroupsD4Tables.tablesFor (by decide +kernel) _ perm_injective _ sym_1_neg _ _ (intCast_pow_eq p _ f)
    · exact twist_rootElement ChevalleyGroupsD4Tables.tablesFor (by decide +kernel) _ perm_injective _ sym_10_neg _ _ (intCast_pow_eq p _ f)
    · exact twist_rootElement ChevalleyGroupsD4Tables.tablesFor (by decide +kernel) _ perm_injective _ sym_11_neg _ _ (intCast_pow_eq p _ f)
    · exact twist_rootElement ChevalleyGroupsD4Tables.tablesFor (by decide +kernel) _ perm_injective _ sym_13_neg _ _ (intCast_pow_eq p _ f)
    · exact twist_rootElement ChevalleyGroupsD4Tables.tablesFor (by decide +kernel) _ perm_injective _ sym_22_neg _ _ (intCast_pow_eq p _ f)
    · exact twist_rootElement ChevalleyGroupsD4Tables.tablesFor (by decide +kernel) _ perm_injective _ sym_23_neg _ _ (intCast_pow_eq p _ f)

theorem lt {g : ℕ} (hg : g ∈ roots) : g < 2 * D4.data.npos := by
  simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem hinv (K : Type*) [Field K] {g : ℕ} (hg : g ∈ roots) : HasInverses D4.data K g := by
  simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ChevalleyGroupsD4Tables.inv_of K inv_1
  · exact ChevalleyGroupsD4Tables.inv_of K inv_10
  · exact ChevalleyGroupsD4Tables.inv_of K inv_11
  · exact ChevalleyGroupsD4Tables.inv_of K inv_13
  · exact ChevalleyGroupsD4Tables.inv_of K inv_22
  · exact ChevalleyGroupsD4Tables.inv_of K inv_23

/-- The root element `x_g(z)`, for a root `g` fixed by the symmetry and `z = ±1`, as an element
of `{}^3D_4(q^3)`. -/
noncomputable def elt {g : ℕ} (hg : g ∈ roots) {z : ℤ} (hz : z = 1 ∨ z = -1) : SteinbergTrialityGroups p f :=
  stElt D4.data (GaloisField p (3 * f)) SteinbergTrialityGroups.symmetry (p ^ f) (hinv (GaloisField p (3 * f)) hg) (lt hg) z
    (tw p f hg hz)

theorem closed {g : ℕ} (hg : g ∈ roots) {z : ℤ} (hz : z = 1 ∨ z = -1) :
    ∃ (a : ℕ) (ha : a ∈ roots) (x : ℤ) (hx : x = 1 ∨ x = -1) (b : ℕ) (hb : b ∈ roots) (y : ℤ)
      (hy : y = 1 ∨ y = -1), elt p f hg hz = ⁅elt p f ha hx, elt p f hb hy⁆ := by
  simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · have e := ChevalleyGroupsD4Tables.comm_of (GaloisField p (3 * f)) rel_1 (z : GaloisField p (3 * f))
    refine ⟨11, by decide, -1 * z, by rcases hz with rfl | rfl <;> simp, 22, by decide, 1, by simp, ?_⟩
    refine stElt_eq_commutator _ _ _ _ _ _ _ _ _ ?_
    push_cast
    simpa using e
  · have e := ChevalleyGroupsD4Tables.comm_of (GaloisField p (3 * f)) rel_10 (z : GaloisField p (3 * f))
    refine ⟨11, by decide, 1 * z, by rcases hz with rfl | rfl <;> simp, 13, by decide, 1, by simp, ?_⟩
    refine stElt_eq_commutator _ _ _ _ _ _ _ _ _ ?_
    push_cast
    simpa using e
  · have e := ChevalleyGroupsD4Tables.comm_of (GaloisField p (3 * f)) rel_11 (z : GaloisField p (3 * f))
    refine ⟨1, by decide, -1 * z, by rcases hz with rfl | rfl <;> simp, 10, by decide, 1, by simp, ?_⟩
    refine stElt_eq_commutator _ _ _ _ _ _ _ _ _ ?_
    push_cast
    simpa using e
  · have e := ChevalleyGroupsD4Tables.comm_of (GaloisField p (3 * f)) rel_13 (z : GaloisField p (3 * f))
    refine ⟨10, by decide, -1 * z, by rcases hz with rfl | rfl <;> simp, 23, by decide, 1, by simp, ?_⟩
    refine stElt_eq_commutator _ _ _ _ _ _ _ _ _ ?_
    push_cast
    simpa using e
  · have e := ChevalleyGroupsD4Tables.comm_of (GaloisField p (3 * f)) rel_22 (z : GaloisField p (3 * f))
    refine ⟨1, by decide, 1 * z, by rcases hz with rfl | rfl <;> simp, 23, by decide, 1, by simp, ?_⟩
    refine stElt_eq_commutator _ _ _ _ _ _ _ _ _ ?_
    push_cast
    simpa using e
  · have e := ChevalleyGroupsD4Tables.comm_of (GaloisField p (3 * f)) rel_23 (z : GaloisField p (3 * f))
    refine ⟨13, by decide, 1 * z, by rcases hz with rfl | rfl <;> simp, 22, by decide, 1, by simp, ?_⟩
    refine stElt_eq_commutator _ _ _ _ _ _ _ _ _ ?_
    push_cast
    simpa using e

/-- The root element `x_{1}(1)` is not `1`. -/
theorem elt_ne_one : elt p f (g := 1) (by decide) (z := 1) (Or.inl rfl) ≠ 1 := by
  intro e
  have h := congrArg (fun x : SteinbergTrialityGroups p f =>
    ((x : GL (Fin D4.data.dim) (GaloisField p (3 * f))) : Matrix (Fin D4.data.dim) (Fin D4.data.dim) (GaloisField p (3 * f)))) e
  exact rootElement_ne_one ChevalleyGroupsD4Tables.tablesFor (by decide +kernel) 1 ⟨4, by decide⟩ ⟨0, by decide⟩
    (by decide) (by decide +kernel) h

end Group

/-- Let `q = p^f` be a prime power. Then the Steinberg group `{}^3D_4(q^3)` is not solvable: the root
elements `x_g(±1)` of the fixed roots form a set closed under commutators that contains elements
other than `1`. -/
theorem not_isSolvableGroup (p f : ℕ) [Fact p.Prime] : ¬ IsSolvableGroup (SteinbergTrialityGroups p f) := by
  refine UnprovedSimpleGroups.Siegel.not_isSolvable_of_commutator_closed
    {x | ∃ (g : ℕ) (hg : g ∈ roots) (z : ℤ) (hz : z = 1 ∨ z = -1), x = elt p f hg hz}
    ⟨_, ⟨_, by decide, _, Or.inl rfl, rfl⟩, elt_ne_one p f⟩ ?_
  rintro x ⟨g, hg, z, hz, rfl⟩
  obtain ⟨a, ha, x, hx, b, hb, y, hy, h⟩ := closed p f hg hz
  exact ⟨_, ⟨a, ha, x, hx, rfl⟩, _, ⟨b, hb, y, hy, rfl⟩, h⟩

/-- Let `q = p^f` be a prime power. Then the Steinberg group `{}^3D_4(q^3)` is not nilpotent, since it
is not solvable. -/
theorem not_isNilpotentGroup (p f : ℕ) [Fact p.Prime] : ¬ IsNilpotentGroup (SteinbergTrialityGroups p f) :=
  SimpleGroups.not_isNilpotentGroup_of_not_isSolvableGroup (not_isSolvableGroup p f)

/-- Let `q = p^f` be a prime power. Then the Steinberg group `{}^3D_4(q^3)` is not abelian. -/
theorem not_isCommutative (p f : ℕ) [Fact p.Prime] : ¬ IsCommutative (SteinbergTrialityGroups p f) := by
  intro hc
  apply not_isSolvableGroup p f
  exact @Group.isSolvable_of_comm _ _ hc.is_comm.comm

/-- Let `q = p^f` be a prime power. Then the Steinberg group `{}^3D_4(q^3)` is not cyclic. -/
theorem not_isCyclicGroup (p f : ℕ) [Fact p.Prime] : ¬ IsCyclicGroup (SteinbergTrialityGroups p f) :=
  SimpleGroups.not_isCyclicGroup_of_not_isCommutative (not_isCommutative p f)

/-- Let `q = p^f` be a prime power and let `R` be a nonzero commutative ring. Then the group
algebra `R[{}^3D_4(q^3)]` is not commutative. -/
theorem groupAlgebra_not_isCommutative (p f : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    [Nontrivial R] : ¬ IsCommutative (SteinbergTrialityGroupAlgebras p f R) :=
  groupAlgebra_not_isCommutative_of (not_isCommutative p f) R

end Catalogue.Properties.SteinbergTrialityGroups
