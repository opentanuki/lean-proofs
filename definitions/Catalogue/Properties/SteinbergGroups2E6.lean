import Catalogue.SteinbergGroups2E6
import Catalogue.SteinbergGroupAlgebras2E6
import Catalogue.Properties.ChevalleyGroupsE6
import Catalogue.Properties.Support.SteinbergTwist

/-! The group properties that the record O000513 asserts of the Steinberg groups `{}^2E_6(q^2)`, and
the noncommutativity of their group algebras (record O000557).

The twisting map `σ(A) = P A^{[q]} P⁻¹` of the symmetry of order two of the Dynkin diagram of type $E_6$ fixes the root elements `x_γ(±1)` of the
roots `γ ∈ [1, 3, 7, 37, 39, 43]`, which form a root system of type $A_2$ fixed by the symmetry: the integer
entries of these matrices satisfy `B_{π(i) π(j)} = s_i s_j B_{ij}`, checked entry by entry, and
`n^q = n` for every integer `n` in characteristic `p`. They lie in `U` or `V`, so they are
generators of `{}^2E_6(q^2)`. Each of them is a commutator `[x_a(±1), x_b(1)]` of two others, so they
form a set closed under commutators that contains elements other than `1`: the Steinberg group is
not solvable (`not_isSolvableGroup`), hence not nilpotent (`not_isNilpotentGroup`), and two of them
do not commute, so it is not abelian (`not_isCommutative`), not cyclic, and its group algebra over a
nonzero commutative ring is not commutative (`groupAlgebra_not_isCommutative`). -/

namespace Catalogue.Properties.SteinbergGroups2E6

open Catalogue.SimpleGroupsLieType Catalogue.Properties.ChevalleyRootElements
  Catalogue.Properties.ChevalleyCommutators Catalogue.Properties.SteinbergTwist
  Catalogue.SimpleGroupsData Catalogue.Properties.ChevalleyGroupsE6Tables
open scoped commutatorElement

/-- The permutation of the basis of the symmetry is injective. -/
theorem perm_injective : Function.Injective SteinbergGroups2E6.symmetry.perm := by decide +kernel

/-- The entries of `x_{1}(1)` are compatible with the signed permutation. -/
theorem sym_1_pos : ∀ i j : Fin E6.data.dim,
    colEntry ((tabs.getD 1 .leaf).col (SteinbergGroups2E6.symmetry.perm j)) (SteinbergGroups2E6.symmetry.perm i) (1) =
      SteinbergGroups2E6.symmetry.sign i * SteinbergGroups2E6.symmetry.sign j * colEntry ((tabs.getD 1 .leaf).col j) i (1) := by
  decide +kernel

/-- The entries of `x_{1}(-1)` are compatible with the signed permutation. -/
theorem sym_1_neg : ∀ i j : Fin E6.data.dim,
    colEntry ((tabs.getD 1 .leaf).col (SteinbergGroups2E6.symmetry.perm j)) (SteinbergGroups2E6.symmetry.perm i) (-1) =
      SteinbergGroups2E6.symmetry.sign i * SteinbergGroups2E6.symmetry.sign j * colEntry ((tabs.getD 1 .leaf).col j) i (-1) := by
  decide +kernel

/-- The entries of `x_{3}(1)` are compatible with the signed permutation. -/
theorem sym_3_pos : ∀ i j : Fin E6.data.dim,
    colEntry ((tabs.getD 3 .leaf).col (SteinbergGroups2E6.symmetry.perm j)) (SteinbergGroups2E6.symmetry.perm i) (1) =
      SteinbergGroups2E6.symmetry.sign i * SteinbergGroups2E6.symmetry.sign j * colEntry ((tabs.getD 3 .leaf).col j) i (1) := by
  decide +kernel

/-- The entries of `x_{3}(-1)` are compatible with the signed permutation. -/
theorem sym_3_neg : ∀ i j : Fin E6.data.dim,
    colEntry ((tabs.getD 3 .leaf).col (SteinbergGroups2E6.symmetry.perm j)) (SteinbergGroups2E6.symmetry.perm i) (-1) =
      SteinbergGroups2E6.symmetry.sign i * SteinbergGroups2E6.symmetry.sign j * colEntry ((tabs.getD 3 .leaf).col j) i (-1) := by
  decide +kernel

/-- The entries of `x_{7}(1)` are compatible with the signed permutation. -/
theorem sym_7_pos : ∀ i j : Fin E6.data.dim,
    colEntry ((tabs.getD 7 .leaf).col (SteinbergGroups2E6.symmetry.perm j)) (SteinbergGroups2E6.symmetry.perm i) (1) =
      SteinbergGroups2E6.symmetry.sign i * SteinbergGroups2E6.symmetry.sign j * colEntry ((tabs.getD 7 .leaf).col j) i (1) := by
  decide +kernel

/-- The entries of `x_{7}(-1)` are compatible with the signed permutation. -/
theorem sym_7_neg : ∀ i j : Fin E6.data.dim,
    colEntry ((tabs.getD 7 .leaf).col (SteinbergGroups2E6.symmetry.perm j)) (SteinbergGroups2E6.symmetry.perm i) (-1) =
      SteinbergGroups2E6.symmetry.sign i * SteinbergGroups2E6.symmetry.sign j * colEntry ((tabs.getD 7 .leaf).col j) i (-1) := by
  decide +kernel

/-- The entries of `x_{37}(1)` are compatible with the signed permutation. -/
theorem sym_37_pos : ∀ i j : Fin E6.data.dim,
    colEntry ((tabs.getD 37 .leaf).col (SteinbergGroups2E6.symmetry.perm j)) (SteinbergGroups2E6.symmetry.perm i) (1) =
      SteinbergGroups2E6.symmetry.sign i * SteinbergGroups2E6.symmetry.sign j * colEntry ((tabs.getD 37 .leaf).col j) i (1) := by
  decide +kernel

/-- The entries of `x_{37}(-1)` are compatible with the signed permutation. -/
theorem sym_37_neg : ∀ i j : Fin E6.data.dim,
    colEntry ((tabs.getD 37 .leaf).col (SteinbergGroups2E6.symmetry.perm j)) (SteinbergGroups2E6.symmetry.perm i) (-1) =
      SteinbergGroups2E6.symmetry.sign i * SteinbergGroups2E6.symmetry.sign j * colEntry ((tabs.getD 37 .leaf).col j) i (-1) := by
  decide +kernel

/-- The entries of `x_{39}(1)` are compatible with the signed permutation. -/
theorem sym_39_pos : ∀ i j : Fin E6.data.dim,
    colEntry ((tabs.getD 39 .leaf).col (SteinbergGroups2E6.symmetry.perm j)) (SteinbergGroups2E6.symmetry.perm i) (1) =
      SteinbergGroups2E6.symmetry.sign i * SteinbergGroups2E6.symmetry.sign j * colEntry ((tabs.getD 39 .leaf).col j) i (1) := by
  decide +kernel

/-- The entries of `x_{39}(-1)` are compatible with the signed permutation. -/
theorem sym_39_neg : ∀ i j : Fin E6.data.dim,
    colEntry ((tabs.getD 39 .leaf).col (SteinbergGroups2E6.symmetry.perm j)) (SteinbergGroups2E6.symmetry.perm i) (-1) =
      SteinbergGroups2E6.symmetry.sign i * SteinbergGroups2E6.symmetry.sign j * colEntry ((tabs.getD 39 .leaf).col j) i (-1) := by
  decide +kernel

/-- The entries of `x_{43}(1)` are compatible with the signed permutation. -/
theorem sym_43_pos : ∀ i j : Fin E6.data.dim,
    colEntry ((tabs.getD 43 .leaf).col (SteinbergGroups2E6.symmetry.perm j)) (SteinbergGroups2E6.symmetry.perm i) (1) =
      SteinbergGroups2E6.symmetry.sign i * SteinbergGroups2E6.symmetry.sign j * colEntry ((tabs.getD 43 .leaf).col j) i (1) := by
  decide +kernel

/-- The entries of `x_{43}(-1)` are compatible with the signed permutation. -/
theorem sym_43_neg : ∀ i j : Fin E6.data.dim,
    colEntry ((tabs.getD 43 .leaf).col (SteinbergGroups2E6.symmetry.perm j)) (SteinbergGroups2E6.symmetry.perm i) (-1) =
      SteinbergGroups2E6.symmetry.sign i * SteinbergGroups2E6.symmetry.sign j * colEntry ((tabs.getD 43 .leaf).col j) i (-1) := by
  decide +kernel

/-- The commutator relation `[x_{7}(-1 t), x_{39}(1)] = x_{1}(t)`. -/
theorem rel_1 : checkComm (1, 7, 39, -1, 1) = true := by decide +kernel

/-- The commutator relation `[x_{7}(1 t), x_{37}(1)] = x_{3}(t)`. -/
theorem rel_3 : checkComm (3, 7, 37, 1, 1) = true := by decide +kernel

/-- The commutator relation `[x_{1}(-1 t), x_{3}(1)] = x_{7}(t)`. -/
theorem rel_7 : checkComm (7, 1, 3, -1, 1) = true := by decide +kernel

/-- The commutator relation `[x_{3}(-1 t), x_{43}(1)] = x_{37}(t)`. -/
theorem rel_37 : checkComm (37, 3, 43, -1, 1) = true := by decide +kernel

/-- The commutator relation `[x_{1}(1 t), x_{43}(1)] = x_{39}(t)`. -/
theorem rel_39 : checkComm (39, 1, 43, 1, 1) = true := by decide +kernel

/-- The commutator relation `[x_{37}(1 t), x_{39}(1)] = x_{43}(t)`. -/
theorem rel_43 : checkComm (43, 37, 39, 1, 1) = true := by decide +kernel

section Group

variable (p f : ℕ) [Fact p.Prime]

/-- The roots whose root elements are used. -/
def roots : List ℕ := [1, 3, 7, 37, 39, 43]

theorem tw {g : ℕ} (hg : g ∈ roots) {z : ℤ} (hz : z = 1 ∨ z = -1) :
    twist SteinbergGroups2E6.symmetry (p ^ f) (E6.data.rootElement (GaloisField p (2 * f)) g (z : GaloisField p (2 * f))) =
      E6.data.rootElement (GaloisField p (2 * f)) g (z : GaloisField p (2 * f)) := by
  simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hz with rfl | rfl
  · rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact twist_rootElement ChevalleyGroupsE6.tablesFor (by decide +kernel) _ perm_injective _ sym_1_pos _ _ (intCast_pow_eq p _ f)
    · exact twist_rootElement ChevalleyGroupsE6.tablesFor (by decide +kernel) _ perm_injective _ sym_3_pos _ _ (intCast_pow_eq p _ f)
    · exact twist_rootElement ChevalleyGroupsE6.tablesFor (by decide +kernel) _ perm_injective _ sym_7_pos _ _ (intCast_pow_eq p _ f)
    · exact twist_rootElement ChevalleyGroupsE6.tablesFor (by decide +kernel) _ perm_injective _ sym_37_pos _ _ (intCast_pow_eq p _ f)
    · exact twist_rootElement ChevalleyGroupsE6.tablesFor (by decide +kernel) _ perm_injective _ sym_39_pos _ _ (intCast_pow_eq p _ f)
    · exact twist_rootElement ChevalleyGroupsE6.tablesFor (by decide +kernel) _ perm_injective _ sym_43_pos _ _ (intCast_pow_eq p _ f)
  · rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact twist_rootElement ChevalleyGroupsE6.tablesFor (by decide +kernel) _ perm_injective _ sym_1_neg _ _ (intCast_pow_eq p _ f)
    · exact twist_rootElement ChevalleyGroupsE6.tablesFor (by decide +kernel) _ perm_injective _ sym_3_neg _ _ (intCast_pow_eq p _ f)
    · exact twist_rootElement ChevalleyGroupsE6.tablesFor (by decide +kernel) _ perm_injective _ sym_7_neg _ _ (intCast_pow_eq p _ f)
    · exact twist_rootElement ChevalleyGroupsE6.tablesFor (by decide +kernel) _ perm_injective _ sym_37_neg _ _ (intCast_pow_eq p _ f)
    · exact twist_rootElement ChevalleyGroupsE6.tablesFor (by decide +kernel) _ perm_injective _ sym_39_neg _ _ (intCast_pow_eq p _ f)
    · exact twist_rootElement ChevalleyGroupsE6.tablesFor (by decide +kernel) _ perm_injective _ sym_43_neg _ _ (intCast_pow_eq p _ f)

theorem lt {g : ℕ} (hg : g ∈ roots) : g < 2 * E6.data.npos := by
  simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem hinv (K : Type*) [Field K] {g : ℕ} (hg : g ∈ roots) : HasInverses E6.data K g := by
  simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ChevalleyGroupsE6.hasInverses K 1 (by decide)
  · exact ChevalleyGroupsE6.hasInverses K 3 (by decide)
  · exact ChevalleyGroupsE6.hasInverses K 7 (by decide)
  · exact ChevalleyGroupsE6.hasInverses K 37 (by decide)
  · exact ChevalleyGroupsE6.hasInverses K 39 (by decide)
  · exact ChevalleyGroupsE6.hasInverses K 43 (by decide)

/-- The root element `x_g(z)`, for a root `g` fixed by the symmetry and `z = ±1`, as an element
of `{}^2E_6(q^2)`. -/
noncomputable def elt {g : ℕ} (hg : g ∈ roots) {z : ℤ} (hz : z = 1 ∨ z = -1) : SteinbergGroups2E6 p f :=
  stElt E6.data (GaloisField p (2 * f)) SteinbergGroups2E6.symmetry (p ^ f) (hinv (GaloisField p (2 * f)) hg) (lt hg) z
    (tw p f hg hz)

theorem closed {g : ℕ} (hg : g ∈ roots) {z : ℤ} (hz : z = 1 ∨ z = -1) :
    ∃ (a : ℕ) (ha : a ∈ roots) (x : ℤ) (hx : x = 1 ∨ x = -1) (b : ℕ) (hb : b ∈ roots) (y : ℤ)
      (hy : y = 1 ∨ y = -1), elt p f hg hz = ⁅elt p f ha hx, elt p f hb hy⁆ := by
  simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · have e := ChevalleyGroupsE6.comm_of (GaloisField p (2 * f)) rel_1 (z : GaloisField p (2 * f))
    refine ⟨7, by decide, -1 * z, by rcases hz with rfl | rfl <;> simp, 39, by decide, 1, by simp, ?_⟩
    refine stElt_eq_commutator _ _ _ _ _ _ _ _ _ ?_
    push_cast
    simpa using e
  · have e := ChevalleyGroupsE6.comm_of (GaloisField p (2 * f)) rel_3 (z : GaloisField p (2 * f))
    refine ⟨7, by decide, 1 * z, by rcases hz with rfl | rfl <;> simp, 37, by decide, 1, by simp, ?_⟩
    refine stElt_eq_commutator _ _ _ _ _ _ _ _ _ ?_
    push_cast
    simpa using e
  · have e := ChevalleyGroupsE6.comm_of (GaloisField p (2 * f)) rel_7 (z : GaloisField p (2 * f))
    refine ⟨1, by decide, -1 * z, by rcases hz with rfl | rfl <;> simp, 3, by decide, 1, by simp, ?_⟩
    refine stElt_eq_commutator _ _ _ _ _ _ _ _ _ ?_
    push_cast
    simpa using e
  · have e := ChevalleyGroupsE6.comm_of (GaloisField p (2 * f)) rel_37 (z : GaloisField p (2 * f))
    refine ⟨3, by decide, -1 * z, by rcases hz with rfl | rfl <;> simp, 43, by decide, 1, by simp, ?_⟩
    refine stElt_eq_commutator _ _ _ _ _ _ _ _ _ ?_
    push_cast
    simpa using e
  · have e := ChevalleyGroupsE6.comm_of (GaloisField p (2 * f)) rel_39 (z : GaloisField p (2 * f))
    refine ⟨1, by decide, 1 * z, by rcases hz with rfl | rfl <;> simp, 43, by decide, 1, by simp, ?_⟩
    refine stElt_eq_commutator _ _ _ _ _ _ _ _ _ ?_
    push_cast
    simpa using e
  · have e := ChevalleyGroupsE6.comm_of (GaloisField p (2 * f)) rel_43 (z : GaloisField p (2 * f))
    refine ⟨37, by decide, 1 * z, by rcases hz with rfl | rfl <;> simp, 39, by decide, 1, by simp, ?_⟩
    refine stElt_eq_commutator _ _ _ _ _ _ _ _ _ ?_
    push_cast
    simpa using e

/-- The root element `x_{1}(1)` is not `1`. -/
theorem elt_ne_one : elt p f (g := 1) (by decide) (z := 1) (Or.inl rfl) ≠ 1 := by
  intro e
  have h := congrArg (fun x : SteinbergGroups2E6 p f =>
    ((x : GL (Fin E6.data.dim) (GaloisField p (2 * f))) : Matrix (Fin E6.data.dim) (Fin E6.data.dim) (GaloisField p (2 * f)))) e
  exact rootElement_ne_one ChevalleyGroupsE6.tablesFor (by decide +kernel) 1 ⟨7, by decide⟩ ⟨3, by decide⟩
    (by decide) (by decide +kernel) h

end Group

/-- Let `q = p^f` be a prime power. Then the Steinberg group `{}^2E_6(q^2)` is not solvable: the root
elements `x_g(±1)` of the fixed roots form a set closed under commutators that contains elements
other than `1`. -/
theorem not_isSolvableGroup (p f : ℕ) [Fact p.Prime] : ¬ IsSolvableGroup (SteinbergGroups2E6 p f) := by
  refine UnprovedSimpleGroups.Siegel.not_isSolvable_of_commutator_closed
    {x | ∃ (g : ℕ) (hg : g ∈ roots) (z : ℤ) (hz : z = 1 ∨ z = -1), x = elt p f hg hz}
    ⟨_, ⟨_, by decide, _, Or.inl rfl, rfl⟩, elt_ne_one p f⟩ ?_
  rintro x ⟨g, hg, z, hz, rfl⟩
  obtain ⟨a, ha, x, hx, b, hb, y, hy, h⟩ := closed p f hg hz
  exact ⟨_, ⟨a, ha, x, hx, rfl⟩, _, ⟨b, hb, y, hy, rfl⟩, h⟩

/-- Let `q = p^f` be a prime power. Then the Steinberg group `{}^2E_6(q^2)` is not nilpotent, since it
is not solvable. -/
theorem not_isNilpotentGroup (p f : ℕ) [Fact p.Prime] : ¬ IsNilpotentGroup (SteinbergGroups2E6 p f) :=
  SimpleGroups.not_isNilpotentGroup_of_not_isSolvableGroup (not_isSolvableGroup p f)

/-- Let `q = p^f` be a prime power. Then the Steinberg group `{}^2E_6(q^2)` is not abelian. -/
theorem not_isCommutative (p f : ℕ) [Fact p.Prime] : ¬ IsCommutative (SteinbergGroups2E6 p f) := by
  intro hc
  apply not_isSolvableGroup p f
  exact @Group.isSolvable_of_comm _ _ hc.is_comm.comm

/-- Let `q = p^f` be a prime power. Then the Steinberg group `{}^2E_6(q^2)` is not cyclic. -/
theorem not_isCyclicGroup (p f : ℕ) [Fact p.Prime] : ¬ IsCyclicGroup (SteinbergGroups2E6 p f) :=
  SimpleGroups.not_isCyclicGroup_of_not_isCommutative (not_isCommutative p f)

/-- Let `q = p^f` be a prime power and let `R` be a nonzero commutative ring. Then the group
algebra `R[{}^2E_6(q^2)]` is not commutative. -/
theorem groupAlgebra_not_isCommutative (p f : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    [Nontrivial R] : ¬ IsCommutative (SteinbergGroupAlgebras2E6 p f R) :=
  groupAlgebra_not_isCommutative_of (not_isCommutative p f) R

end Catalogue.Properties.SteinbergGroups2E6
