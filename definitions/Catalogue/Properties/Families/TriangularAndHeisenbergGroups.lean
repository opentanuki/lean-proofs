import Catalogue.Properties.Support.LieGroups
import Catalogue.UnitriangularGroups
import Catalogue.BorelSubgroups
import Catalogue.SpecialLinearBorelSubgroups
import Catalogue.HeisenbergGroups
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-! Lemmas shared by the property proofs of the triangular groups and the Heisenberg groups: the
unitriangular group `UT_n`, the Borel subgroup `B_n` of `GL_n`, the Borel subgroup of `SL_n`, and
the Heisenberg group `H_{2m+1}`.

* `IsBand k A`: the entries `A_ij` with `j < i + k` vanish. Bands multiply as
  `IsBand k A → IsBand l B → IsBand (k + l) (AB)` (`IsBand.mul`), and a band of width `k ≥ n` of
  an `n × n` matrix is zero (`IsBand.eq_zero`).
* `unipotent_isNilpotent`: the points of `UT_n` over every commutative ring form a nilpotent
  group, through the descending central series of the matrices `g` with `g - 1` in the band of
  width `k + 1`.
* `borel_isSolvable`: the points of `B_n` form a solvable group, since the diagonal is a
  homomorphism to the units with kernel `UT_n`.
* `isConnectedAlgGroup_of_retraction`: an affine matrix group is connected when a point over an
  integral domain `A` has a retraction `A → R[G]` onto the universal point.
* The transvections `transvectionGL i j c` and their non-commutation for `n ≥ 3`. -/

namespace Catalogue.Properties

open OpenTanuki.AlgebraicGroups Matrix MvPolynomial
open scoped commutatorElement

universe u v

/-! ### Bands of matrices -/

section Band

variable {S : Type*} [CommRing S] {n : ℕ}

/-- A matrix `A` lies in the band of width `k` when its entries `A_ij` with `j < i + k` vanish:
for `k = 0` the upper triangular matrices, for `k = 1` the strictly upper triangular ones. -/
def IsBand (k : ℕ) (A : Matrix (Fin n) (Fin n) S) : Prop :=
  ∀ i j : Fin n, (j : ℕ) < i + k → A i j = 0

/-- Let `A` lie in the band of width `k` and `B` in the band of width `l`. Then `AB` lies in the
band of width `k + l`. -/
theorem IsBand.mul {k l : ℕ} {A B : Matrix (Fin n) (Fin n) S} (hA : IsBand k A) (hB : IsBand l B) :
    IsBand (k + l) (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : (m : ℕ) < i + k
  · rw [hA i m hm, zero_mul]
  · rw [hB m j (by omega), mul_zero]

theorem IsBand.mono {k l : ℕ} {A : Matrix (Fin n) (Fin n) S} (hA : IsBand k A) (h : l ≤ k) :
    IsBand l A := fun i j hij => hA i j (by omega)

theorem IsBand.sub {k : ℕ} {A B : Matrix (Fin n) (Fin n) S} (hA : IsBand k A) (hB : IsBand k B) :
    IsBand k (A - B) := fun i j hij => by rw [Matrix.sub_apply, hA i j hij, hB i j hij, sub_zero]

theorem IsBand.add {k : ℕ} {A B : Matrix (Fin n) (Fin n) S} (hA : IsBand k A) (hB : IsBand k B) :
    IsBand k (A + B) := fun i j hij => by rw [Matrix.add_apply, hA i j hij, hB i j hij, add_zero]

theorem IsBand.neg {k : ℕ} {A : Matrix (Fin n) (Fin n) S} (hA : IsBand k A) : IsBand k (-A) :=
  fun i j hij => by rw [Matrix.neg_apply, hA i j hij, neg_zero]

theorem isBand_zero_iff {A : Matrix (Fin n) (Fin n) S} : IsBand 0 A ↔ A.BlockTriangular id := by
  constructor
  · intro h i j hij
    exact h i j (by rw [Nat.add_zero]; exact Fin.lt_def.mp hij)
  · intro h i j hij
    exact h (show j < i from Fin.lt_def.mpr (by omega))

theorem isBand_one_matrix : IsBand 0 (1 : Matrix (Fin n) (Fin n) S) := fun i j hij =>
  Matrix.one_apply_ne (fun h => by rw [h] at hij; omega)

/-- Let `A` lie in the band of width `k`. Then `A^m` lies in the band of width `k m`. -/
theorem IsBand.pow {k : ℕ} {A : Matrix (Fin n) (Fin n) S} (hA : IsBand k A) (m : ℕ) :
    IsBand (k * m) (A ^ m) := by
  induction m with
  | zero => simpa using isBand_one_matrix
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul hA

/-- Let `A` be an `n × n` matrix in the band of width `k ≥ n`. Then `A = 0`. -/
theorem IsBand.eq_zero {k : ℕ} {A : Matrix (Fin n) (Fin n) S} (hA : IsBand k A) (hk : n ≤ k) :
    A = 0 := by
  ext i j
  exact hA i j (by have := j.isLt; omega)

/-- A matrix `g` is unitriangular exactly when `g - 1` lies in the band of width `1`. -/
theorem isBand_one_sub_one_iff {g : Matrix (Fin n) (Fin n) S} :
    IsBand 1 (g - 1) ↔ g.BlockTriangular id ∧ ∀ i, g i i = 1 := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have := h i j (by simp only [id] at hij; rw [Fin.lt_def] at hij; omega)
      rwa [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt (show j < i from hij)), sub_zero] at this
    · have := h i i (by omega)
      rwa [Matrix.sub_apply, Matrix.one_apply_eq, sub_eq_zero] at this
  · rintro ⟨ht, hd⟩ i j hij
    rcases Nat.lt_or_ge (j : ℕ) i with h | h
    · rw [Matrix.sub_apply, ht (show j < i from h), Matrix.one_apply_ne (fun e => by
        rw [e] at h; omega), sub_zero]
    · have : i = j := Fin.ext (by omega)
      rw [this, Matrix.sub_apply, hd, Matrix.one_apply_eq, sub_self]

/-- The diagonal entry of a product of upper triangular matrices is the product of the diagonal
entries. -/
theorem mul_apply_self_of_blockTriangular {A B : Matrix (Fin n) (Fin n) S}
    (hA : A.BlockTriangular id) (hB : B.BlockTriangular id) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hA h, zero_mul]
    · rw [hB h, mul_zero]
  · simp

end Band

/-! ### The unitriangular group is nilpotent -/

section Unipotent

variable (R : Type u) [CommRing R] (n : ℕ) (S : Type v) [CommRing S] [Algebra R S]

theorem unipotent_isBand_one {g : GL (Fin n) S} (hg : g ∈ (MatrixAlgGroup.unipotent.{u, v} R n).points S) :
    IsBand 1 ((g : Matrix (Fin n) (Fin n) S) - 1) :=
  isBand_one_sub_one_iff.mpr ((MatrixAlgGroup.mem_points_unipotent R S g).mp hg)

theorem unipotent_isBand_zero {g : GL (Fin n) S} (hg : g ∈ (MatrixAlgGroup.unipotent.{u, v} R n).points S) :
    IsBand 0 (g : Matrix (Fin n) (Fin n) S) :=
  isBand_zero_iff.mpr ((MatrixAlgGroup.mem_points_unipotent R S g).mp hg).1

/-- The subgroup of the points `g` of `UT_n` over `S` with `g - 1` in the band of width `k`. -/
def bandSubgroup (k : ℕ) : Subgroup ((MatrixAlgGroup.unipotent.{u, v} R n).points S) where
  carrier := {g | IsBand k (((g : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) - 1)}
  one_mem' := by
    intro i j _
    simp
  mul_mem' := by
    intro g h hg hh
    have e : ((g * h : (MatrixAlgGroup.unipotent.{u, v} R n).points S) : GL (Fin n) S).val - 1 =
        ((g : GL (Fin n) S).val - 1) * ((h : GL (Fin n) S).val - 1) +
          ((g : GL (Fin n) S).val - 1) + ((h : GL (Fin n) S).val - 1) := by
      simp only [Subgroup.coe_mul, Units.val_mul]
      noncomm_ring
    simp only [Set.mem_ofPred_eq] at hg hh ⊢
    rw [e]
    exact (((hg.mul hh).mono (by omega)).add hg).add hh
  inv_mem' := by
    intro g hg
    have hi := unipotent_isBand_zero R n S (g⁻¹).property
    have e : ((g⁻¹ : (MatrixAlgGroup.unipotent.{u, v} R n).points S) : GL (Fin n) S).val - 1 =
        -(((g⁻¹ : (MatrixAlgGroup.unipotent.{u, v} R n).points S) : GL (Fin n) S).val *
          ((g : GL (Fin n) S).val - 1)) := by
      rw [Matrix.mul_sub, Matrix.mul_one, neg_sub]
      congr 1
      simp only [InvMemClass.coe_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rw [e]
    have := hi.mul hg
    rw [Nat.zero_add] at this
    exact this.neg

theorem bandSubgroup_one : bandSubgroup R n S 1 = ⊤ :=
  eq_top_iff.mpr fun g _ => unipotent_isBand_one R n S g.property

theorem bandSubgroup_eq_bot {k : ℕ} (hk : n ≤ k) : bandSubgroup R n S k = ⊥ := by
  refine eq_bot_iff.mpr fun g hg => ?_
  have := IsBand.eq_zero hg hk
  rw [sub_eq_zero] at this
  exact Subgroup.mem_bot.mpr (Subtype.ext (Units.ext this))

/-- Let `x` and `g` be points of `UT_n` over `S` with `x - 1` in the band of width `k + 1`. Then
the commutator `x g x⁻¹ g⁻¹` minus `1` lies in the band of width `k + 2`. -/
theorem commutator_mem_bandSubgroup {k : ℕ} {x : (MatrixAlgGroup.unipotent.{u, v} R n).points S}
    (hx : x ∈ bandSubgroup R n S (k + 1)) (g : (MatrixAlgGroup.unipotent.{u, v} R n).points S) :
    ⁅x, g⁆ ∈ bandSubgroup R n S (k + 1 + 1) := by
  set X := ((x : GL (Fin n) S) : Matrix (Fin n) (Fin n) S)
  set G := ((g : GL (Fin n) S) : Matrix (Fin n) (Fin n) S)
  set Xi := (((x⁻¹ : (MatrixAlgGroup.unipotent.{u, v} R n).points S) : GL (Fin n) S) :
    Matrix (Fin n) (Fin n) S)
  set Gi := (((g⁻¹ : (MatrixAlgGroup.unipotent.{u, v} R n).points S) : GL (Fin n) S) :
    Matrix (Fin n) (Fin n) S)
  have h1 : X * Xi = 1 := by
    simp only [X, Xi, InvMemClass.coe_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : G * Gi = 1 := by
    simp only [G, Gi, InvMemClass.coe_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hval : ((⁅x, g⁆ : (MatrixAlgGroup.unipotent.{u, v} R n).points S) : GL (Fin n) S).val - 1 =
      ((X - 1) * (G - 1) - (G - 1) * (X - 1)) * (Xi * Gi) := by
    have : ((⁅x, g⁆ : (MatrixAlgGroup.unipotent.{u, v} R n).points S) : GL (Fin n) S).val =
        X * G * Xi * Gi := by
      simp only [commutatorElement_def, Subgroup.coe_mul, Units.val_mul, X, G, Xi, Gi]
    rw [this]
    have e : (X - 1) * (G - 1) - (G - 1) * (X - 1) = X * G - G * X := by noncomm_ring
    rw [e, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc G X Xi, h1,
      Matrix.mul_one, h2]
  have hg := unipotent_isBand_one R n S g.property
  have hXi := unipotent_isBand_zero R n S (x⁻¹).property
  have hGi := unipotent_isBand_zero R n S (g⁻¹).property
  have hc : IsBand (k + 1 + 1) ((X - 1) * (G - 1) - (G - 1) * (X - 1)) :=
    (hx.mul hg).sub (by simpa [Nat.add_comm] using hg.mul hx)
  show IsBand (k + 1 + 1) _
  rw [hval]
  have := hc.mul (hXi.mul hGi)
  simp only [Nat.add_zero] at this
  exact this

/-- Let `n ≥ 0`, and let `S` be a commutative `R`-algebra. Then the points of the unitriangular
group `UT_n` over `S` form a nilpotent group. -/
theorem unipotent_isNilpotent :
    Group.IsNilpotent ((MatrixAlgGroup.unipotent.{u, v} R n).points S) := by
  rw [Subgroup.nilpotent_iff_finite_descending_central_series]
  refine ⟨n, fun k => bandSubgroup R n S (k + 1), ⟨bandSubgroup_one R n S, fun x k hx g =>
    commutator_mem_bandSubgroup R n S hx g⟩, bandSubgroup_eq_bot R n S (by omega)⟩

/-- Let `g` be a point of `UT_n` over `S`. Then `g - 1` is nilpotent. -/
theorem unipotent_isNilpotent_sub_one {g : GL (Fin n) S}
    (hg : g ∈ (MatrixAlgGroup.unipotent.{u, v} R n).points S) :
    IsNilpotent ((g : Matrix (Fin n) (Fin n) S) - 1) :=
  ⟨n, IsBand.eq_zero (by simpa using (unipotent_isBand_one R n S hg).pow n) le_rfl⟩

end Unipotent

/-! ### Subgroups of the unitriangular group and the Borel subgroup -/

section Subgroups

variable (R : Type u) [CommRing R] (S : Type v) [CommRing S] [Algebra R S]

/-- Let `H ≤ K` be subgroups of a group with `K` nilpotent. Then `H` is nilpotent. -/
theorem isNilpotent_of_le {Γ : Type*} [Group Γ] {H K : Subgroup Γ} (h : H ≤ K)
    [Group.IsNilpotent K] : Group.IsNilpotent H :=
  Group.nilpotent_of_mulEquiv (MonoidHom.ofInjective (Subgroup.inclusion_injective h)).symm

/-- Let `H ≤ K` be subgroups of a group with `K` solvable. Then `H` is solvable. -/
theorem isSolvable_of_le {Γ : Type*} [Group Γ] {H K : Subgroup Γ} (h : H ≤ K)
    [Group.IsSolvable K] : Group.IsSolvable H :=
  Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective h)

/-- The points of the Heisenberg group are unitriangular. -/
theorem heisenberg_le_unipotent (m : ℕ) :
    (MatrixAlgGroup.heisenberg.{u, v} R m).points S ≤
      (MatrixAlgGroup.unipotent.{u, v} R (m + 2)).points S := by
  intro g hg
  rw [MatrixAlgGroup.mem_points_heisenberg] at hg
  rw [MatrixAlgGroup.mem_points_unipotent]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have := hg i j (fun h => absurd h.1 (by simp only [id] at hij; rw [Fin.lt_def] at hij; omega))
    rwa [Matrix.one_apply_ne (ne_of_gt (show j < i from hij))] at this
  · have := hg i i (fun h => absurd h.1 (lt_irrefl _))
    rwa [Matrix.one_apply_eq] at this

/-- The points of the unitriangular group are points of the Borel subgroup. -/
theorem unipotent_le_borel (n : ℕ) :
    (MatrixAlgGroup.unipotent.{u, v} R n).points S ≤ (MatrixAlgGroup.borel.{u, v} R n).points S :=
  fun g hg => (MatrixAlgGroup.mem_points_borel R S g).mpr
    ((MatrixAlgGroup.mem_points_unipotent R S g).mp hg).1

/-- The points of the Borel subgroup of `SL_n` are points of the Borel subgroup of `GL_n`. -/
theorem borelSpecialLinear_le_borel (n : ℕ) :
    (MatrixAlgGroup.borelSpecialLinear.{u, v} R n).points S ≤
      (MatrixAlgGroup.borel.{u, v} R n).points S :=
  fun g hg => (MatrixAlgGroup.mem_points_borel R S g).mpr
    ((MatrixAlgGroup.mem_points_borelSpecialLinear R n S g).mp hg).1

variable (n : ℕ)

theorem borel_blockTriangular (g : (MatrixAlgGroup.borel.{u, v} R n).points S) :
    ((g : GL (Fin n) S) : Matrix (Fin n) (Fin n) S).BlockTriangular id :=
  (MatrixAlgGroup.mem_points_borel R S g.val).mp g.property

theorem borel_diag_mul_inv (g : (MatrixAlgGroup.borel.{u, v} R n).points S) (i : Fin n) :
    ((g : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) i i *
      (((g⁻¹ : (MatrixAlgGroup.borel.{u, v} R n).points S) : GL (Fin n) S) :
        Matrix (Fin n) (Fin n) S) i i = 1 := by
  rw [← mul_apply_self_of_blockTriangular (borel_blockTriangular R S n g)
    (borel_blockTriangular R S n g⁻¹)]
  simp only [InvMemClass.coe_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.one_apply_eq]

/-- The diagonal of the points of the Borel subgroup, a homomorphism to `(Sˣ)ⁿ`. -/
noncomputable def borelDiagonal : (MatrixAlgGroup.borel.{u, v} R n).points S →* (Fin n → Sˣ) where
  toFun g i := ⟨((g : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) i i,
    (((g⁻¹ : (MatrixAlgGroup.borel.{u, v} R n).points S) : GL (Fin n) S) :
      Matrix (Fin n) (Fin n) S) i i,
    borel_diag_mul_inv R S n g i,
    by rw [mul_comm]; exact borel_diag_mul_inv R S n g i⟩
  map_one' := by
    funext i
    ext
    simp
  map_mul' g h := by
    funext i
    ext
    simp only [Subgroup.coe_mul, Units.val_mul, Pi.mul_apply]
    exact mul_apply_self_of_blockTriangular (borel_blockTriangular R S n g)
      (borel_blockTriangular R S n h) i

/-- Let `S` be a commutative `R`-algebra. Then the points of the Borel subgroup `B_n` over `S`
form a solvable group. -/
theorem borel_isSolvable : Group.IsSolvable ((MatrixAlgGroup.borel.{u, v} R n).points S) := by
  have : Group.IsNilpotent ((MatrixAlgGroup.unipotent.{u, v} R n).points S) :=
    unipotent_isNilpotent R n S
  have : Group.IsSolvable (Fin n → Sˣ) := Group.isSolvable_of_comm mul_comm
  refine Group.isSolvable_of_ker_le_range (Subgroup.inclusion (unipotent_le_borel R S n))
    (borelDiagonal R S n) fun g hg => ?_
  have hd : ∀ i, ((g : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) i i = 1 := fun i => by
    have := congrArg (fun f => ((f i : Sˣ) : S)) (MonoidHom.mem_ker.mp hg)
    simpa [borelDiagonal] using this
  refine ⟨⟨g.val, (MatrixAlgGroup.mem_points_unipotent R S g.val).mpr
    ⟨borel_blockTriangular R S n g, hd⟩⟩, rfl⟩

end Subgroups

/-! ### Transvections -/

section Transvection

variable {S : Type*} [CommRing S] {n : ℕ}

/-- The transvection `1 + c E_ij` for `i ≠ j` as an invertible matrix, with inverse `1 - c E_ij`. -/
def transvectionGL (i j : Fin n) (hij : i ≠ j) (c : S) : GL (Fin n) S :=
  ⟨transvection i j c, transvection i j (-c),
    by
      show transvection i j c * transvection i j (-c) = 1
      rw [transvection_mul_transvection_same i j hij, add_neg_cancel, transvection_zero],
    by
      show transvection i j (-c) * transvection i j c = 1
      rw [transvection_mul_transvection_same i j hij, neg_add_cancel, transvection_zero]⟩

@[simp] theorem transvectionGL_val (i j : Fin n) (hij : i ≠ j) (c : S) :
    ((transvectionGL i j hij c : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) = transvection i j c :=
  rfl

/-- For `i < j`, the transvection `1 + c E_ij` is unitriangular. -/
theorem transvection_unitriangular {i j : Fin n} (hij : i < j) (c : S) :
    (transvection i j c).BlockTriangular id ∧ ∀ k, transvection i j c k k = 1 := by
  refine ⟨fun a b hab => ?_, fun k => ?_⟩
  · simp only [id] at hab
    simp only [transvection, Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hab), zero_add,
      Matrix.single_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact absurd (hij.trans hab) (lt_irrefl _)
    · rfl
  · simp only [transvection, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact absurd hij (lt_irrefl _)
    · rw [add_zero]

/-- Let `a`, `b`, `c` be distinct indices, and let `S` be a nonzero commutative ring. Then the
transvections `1 + E_ab` and `1 + E_bc` do not commute, since the entries `(a, c)` of their
products are `1` and `0`. -/
theorem transvection_mul_ne_matrix [Nontrivial S] {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) :
    transvection a b (1 : S) * transvection b c 1 ≠ transvection b c 1 * transvection a b 1 := by
  intro h
  have := congrArg (fun M : Matrix (Fin n) (Fin n) S => M a c) h
  simp only [transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.single_mul_single_same, mul_one] at this
  simp [Matrix.mul_apply, hac, hbc, hab.symm] at this

/-- Let `a`, `b`, `c` be distinct indices, and let `S` be a nonzero commutative ring. Then the
invertible transvections `1 + E_ab` and `1 + E_bc` do not commute. -/
theorem transvection_mul_ne [Nontrivial S] {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) :
    transvectionGL a b hab (1 : S) * transvectionGL b c hbc 1 ≠
      transvectionGL b c hbc 1 * transvectionGL a b hab 1 := fun h =>
  transvection_mul_ne_matrix hab hbc hac (congrArg Units.val h)

/-- Let `n ≥ 3`, let `R` be a nonzero commutative ring, and let `G` be an affine matrix group of
degree `n` over `R` whose points over `R` contain the transvections `1 + E_ij` for `i < j`. Then
`G` is not abelian. -/
theorem not_isAbelianAlgGroup_of_transvections {R : Type u} [CommRing R] [Nontrivial R]
    (hn : 3 ≤ n) (G : MatrixAlgGroup.{u, u} R n)
    (hG : ∀ (i j : Fin n) (hij : i < j), transvectionGL i j (ne_of_lt hij) (1 : R) ∈ G.points R) :
    ¬ IsAbelianAlgGroup G := by
  have h01 : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
  have h12 : (⟨1, by omega⟩ : Fin n) < ⟨2, by omega⟩ := by simp [Fin.lt_def]
  exact not_isAbelianAlgGroup_of_mem (hG _ _ h01) (hG _ _ h12)
    (transvection_mul_ne (ne_of_lt h01) (ne_of_lt h12) (ne_of_lt (h01.trans h12)))

end Transvection

/-! ### Connected triangular groups -/

section ConnectedTriangular

variable {R : Type u} [CommRing R] [IsDomain R] {n : ℕ}

/-- Let `R` be an integral domain, and let `G` be an affine matrix group over `R` whose points over
every commutative `R`-algebra are the invertible matrices that agree with the identity at the
positions `(i, j)` where `P i j` holds, every other position lying above the diagonal. Then `G` is
connected: its coordinate ring is a polynomial ring in the entries at the other positions. -/
theorem isConnectedAlgGroup_of_unitriangular_pattern (G : MatrixAlgGroup.{u, u} R n)
    (P : Fin n → Fin n → Prop) [DecidableRel P] (hP : ∀ i j, ¬ P i j → i < j)
    (hG : ∀ (S : Type u) [CommRing S] [Algebra R S] (g : GL (Fin n) S),
      g ∈ G.points S ↔ ∀ i j, P i j → g.val i j = (1 : Matrix (Fin n) (Fin n) S) i j) :
    IsConnectedAlgGroup G := by
  let A := MvPolynomial (Fin (n * n + 1)) R
  let M : Matrix (Fin n) (Fin n) A := Matrix.of fun i j =>
    if P i j then (1 : Matrix (Fin n) (Fin n) A) i j else X (finProdFinEquiv (i, j)).castSucc
  have hupper : M.BlockTriangular id := fun i j hij => by
    have hp : P i j := by
      by_contra h
      exact absurd ((hP i j h).trans hij) (lt_irrefl _)
    simp only [M, Matrix.of_apply, hp, ite_true]
    exact Matrix.one_apply_ne (ne_of_gt (show j < i from hij))
  have hdiag : ∀ i, M i i = 1 := fun i => by
    have hp : P i i := by
      by_contra h
      exact absurd (hP i i h) (lt_irrefl _)
    simp only [M, Matrix.of_apply, hp, ite_true, Matrix.one_apply_eq]
  have hdet : M.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hupper]
    simp [hdiag]
  let g : GL (Fin n) A := Matrix.nonsingInvUnit M (by rw [hdet]; exact isUnit_one)
  have hg : g ∈ G.points A := (hG A g).mpr fun i j hp => by
    change M i j = _
    simp only [M, Matrix.of_apply, hp, ite_true]
  have hU := (hG G.coordinateRing (universalPoint G : G.points G.coordinateRing)).mp
    (universalPoint G).property
  refine isConnectedAlgGroup_of_retraction G ⟨g, hg⟩ (aeval (algGroupCoord G)) ?_
  ext i j
  change aeval (algGroupCoord G) (M i j) = universalMatrix G i j
  by_cases hp : P i j
  · have := hU i j hp
    simp only [universalPoint_val] at this
    rw [this]
    simp only [M, Matrix.of_apply, hp, ite_true, Matrix.one_apply]
    split_ifs <;> simp
  · simp only [M, Matrix.of_apply, hp, ite_false, aeval_X, universalMatrix]

/-- Let `R` be an integral domain. Then the Borel subgroup `B_n` of `GL_n` over `R` is connected:
its coordinate ring embeds into the localization of a polynomial ring at the product of the
diagonal entries. -/
theorem borel_isConnectedAlgGroup : IsConnectedAlgGroup (MatrixAlgGroup.borel.{u, u} R n) := by
  set G := MatrixAlgGroup.borel.{u, u} R n
  let x : MvPolynomial (Fin (n * n + 1)) R := ∏ i : Fin n, X (finProdFinEquiv (i, i)).castSucc
  have hx : x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero _
  let A := Localization.Away x
  have : IsDomain A := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hx)
  let M : Matrix (Fin n) (Fin n) A := Matrix.of fun i j =>
    if i ≤ j then algebraMap (MvPolynomial (Fin (n * n + 1)) R) A (X (finProdFinEquiv (i, j)).castSucc) else 0
  have hupper : M.BlockTriangular id := fun i j hij => by
    simp only [M, Matrix.of_apply, not_le.mpr (show j < i from hij), ite_false]
  have hdet : M.det = algebraMap (MvPolynomial (Fin (n * n + 1)) R) A x := by
    rw [Matrix.det_of_isUpperTriangular hupper, map_prod]
    simp [M]
  let g : GL (Fin n) A := Matrix.nonsingInvUnit M (by
    rw [hdet]; exact IsLocalization.Away.algebraMap_isUnit x)
  have hg : g ∈ G.points A := (MatrixAlgGroup.mem_points_borel R A g).mpr hupper
  have hU := (MatrixAlgGroup.mem_points_borel R G.coordinateRing
    (universalPoint G : G.points G.coordinateRing).val).mp (universalPoint G).property
  simp only [universalPoint_val] at hU
  have hunit : IsUnit (aeval (algGroupCoord G) x) := by
    have : aeval (algGroupCoord G) x = (universalMatrix G).det := by
      rw [Matrix.det_of_isUpperTriangular hU, map_prod]
      simp [universalMatrix]
    rw [this]
    exact IsUnit.of_mul_eq_one _ (det_universalMatrix_mul_coord_last G)
  refine isConnectedAlgGroup_of_retraction G ⟨g, hg⟩
    (IsLocalization.Away.liftAlgHom x hunit) ?_
  ext i j
  change IsLocalization.Away.liftAlgHom x hunit (M i j) = universalMatrix G i j
  by_cases hij : i ≤ j
  · simp only [M, Matrix.of_apply, hij, ite_true, IsLocalization.Away.coe_liftAlgHom,
      IsLocalization.Away.lift_eq]
    simp [universalMatrix]
  · simp only [M, Matrix.of_apply, hij, ite_false, map_zero]
    exact (hU (show j < i from not_le.mp hij)).symm

/-- Let `R` be an integral domain and `m ≥ 0`. Then the Borel subgroup of `SL_{m+1}` over `R` is
connected: its coordinate ring embeds into the localization of a polynomial ring at the product
of the first `m` diagonal entries, the last diagonal entry being the inverse of that product. -/
theorem borelSpecialLinear_isConnectedAlgGroup (m : ℕ) :
    IsConnectedAlgGroup (MatrixAlgGroup.borelSpecialLinear.{u, u} R (m + 1)) := by
  set G := MatrixAlgGroup.borelSpecialLinear.{u, u} R (m + 1)
  let P := MvPolynomial (Fin ((m + 1) * (m + 1) + 1)) R
  let dv : Fin (m + 1) → P := fun i => X (finProdFinEquiv (i, i)).castSucc
  let x : P := ∏ i : Fin m, dv i.castSucc
  have hx : x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero _
  let A := Localization.Away x
  have : IsDomain A := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hx)
  let d : Fin (m + 1) → A :=
    Fin.lastCases (IsLocalization.Away.invSelf x) fun i => algebraMap P A (dv i.castSucc)
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) A := Matrix.of fun i j =>
    if i < j then algebraMap P A (X (finProdFinEquiv (i, j)).castSucc) else if i = j then d i else 0
  have hupper : M.BlockTriangular id := fun i j hij => by
    have h1 : ¬ i < j := not_lt.mpr (le_of_lt hij)
    have h2 : i ≠ j := ne_of_gt hij
    simp only [M, Matrix.of_apply, h1, h2, ite_false]
  have hdiag : ∀ i, M i i = d i := fun i => by simp [M]
  have hdet : M.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hupper, Fin.prod_univ_castSucc]
    simp only [hdiag, d, Fin.lastCases_castSucc, Fin.lastCases_last, ← map_prod]
    exact IsLocalization.Away.mul_invSelf x
  let g : GL (Fin (m + 1)) A := Matrix.nonsingInvUnit M (by rw [hdet]; exact isUnit_one)
  have hg : g ∈ G.points A :=
    (MatrixAlgGroup.mem_points_borelSpecialLinear R (m + 1) A g).mpr ⟨hupper, hdet⟩
  have hU := (MatrixAlgGroup.mem_points_borelSpecialLinear R (m + 1) G.coordinateRing
    (universalPoint G : G.points G.coordinateRing).val).mp (universalPoint G).property
  simp only [universalPoint_val] at hU
  have hprod : aeval (algGroupCoord G) x * universalMatrix G (Fin.last m) (Fin.last m) = 1 := by
    have h := hU.2
    rw [Matrix.det_of_isUpperTriangular hU.1, Fin.prod_univ_castSucc] at h
    rw [← h, map_prod]
    simp [dv, universalMatrix]
  have hunit : IsUnit (aeval (algGroupCoord G) x) := IsUnit.of_mul_eq_one _ hprod
  refine isConnectedAlgGroup_of_retraction G ⟨g, hg⟩
    (IsLocalization.Away.liftAlgHom x hunit) ?_
  ext i j
  change IsLocalization.Away.liftAlgHom x hunit (M i j) = universalMatrix G i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp only [M, Matrix.of_apply, hij, ite_true, IsLocalization.Away.coe_liftAlgHom,
      IsLocalization.Away.lift_eq]
    simp [universalMatrix]
    exact aeval_X _ _
  · rw [hdiag]
    induction i using Fin.lastCases with
    | last =>
      simp only [d, Fin.lastCases_last]
      have hinv := congrArg (IsLocalization.Away.liftAlgHom x hunit)
        (IsLocalization.Away.mul_invSelf (S := A) x)
      rw [map_mul, map_one, IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq] at hinv
      calc IsLocalization.Away.liftAlgHom x hunit (IsLocalization.Away.invSelf x)
          = IsLocalization.Away.liftAlgHom x hunit (IsLocalization.Away.invSelf x) *
              (aeval (algGroupCoord G) x * universalMatrix G (Fin.last m) (Fin.last m)) := by
            rw [hprod, mul_one]
        _ = universalMatrix G (Fin.last m) (Fin.last m) := by
            rw [← mul_assoc, mul_comm _ (aeval (algGroupCoord G) x)]
            have hinv' : aeval (algGroupCoord G) x *
                IsLocalization.Away.lift x hunit (IsLocalization.Away.invSelf x) = 1 := hinv
            simp only [IsLocalization.Away.coe_liftAlgHom]
            rw [hinv', one_mul]
    | cast i =>
      simp only [d, Fin.lastCases_castSucc, IsLocalization.Away.coe_liftAlgHom,
        IsLocalization.Away.lift_eq]
      simp [dv, universalMatrix]
      exact aeval_X _ _
  · have h1 : ¬ i < j := not_lt.mpr (le_of_lt hij)
    have h2 : i ≠ j := ne_of_gt hij
    simp only [M, Matrix.of_apply, h1, h2, ite_false, map_zero]
    exact (hU.1 (show j < i from hij)).symm

end ConnectedTriangular

end Catalogue.Properties
