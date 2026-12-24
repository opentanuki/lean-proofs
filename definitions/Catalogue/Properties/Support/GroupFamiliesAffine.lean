import Catalogue.Properties.Support.GroupFamilies
import OpenTanuki.AlgebraicGroups.Affine

/-! Helpers for the properties of the affine groups of the area `groups`: for a subgroup `H` of
`GL_n(S)`, the group `affineSubgroup H` of the matrices `[[A, v], [0, 1]]` with `A ∈ H`.

* The linear part `lin H`, `[[A, v], [0, 1]] ↦ A`, is a homomorphism into `H` whose kernel consists
  of the translations `trans H v = [[1, v], [0, 1]]`, which commute. Hence the group is solvable when
  `H` is solvable.
* The commutator of the translation by `v` and `[[B, 0], [0, 1]]` is the translation by
  `v - Bv`. -/

namespace Catalogue.Properties.GroupFamiliesAffine

open OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.MatrixAlgGroup Matrix
  Catalogue.Properties Catalogue.Properties.GroupFamilies
open scoped commutatorElement

variable {S : Type*} [CommRing S] {n : ℕ} (H : Subgroup (GL (Fin n) S))

/-- The leading `n × n` block of a matrix of degree `n + 1`. -/
def block (M : Matrix (Fin (n + 1)) (Fin (n + 1)) S) : Matrix (Fin n) (Fin n) S :=
  M.submatrix Fin.castSucc Fin.castSucc

/-- The leading block of `[[B, v], [0, 1]]` is `B`. -/
@[simp] theorem block_affineMatrix (B : Matrix (Fin n) (Fin n) S) (v : Fin n → S) :
    block (affineMatrix B v) = B := by
  ext i j; simp [block]

/-- The leading block of the identity is the identity. -/
@[simp] theorem block_one : block (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) S) = 1 := by
  rw [← affineMatrix_one, block_affineMatrix]

/-- The leading block of a product in the affine group is the product of the leading blocks. -/
theorem block_mul (g h : affineSubgroup H) :
    block (g * h).1.val = block g.1.val * block h.1.val := by
  obtain ⟨a, -, v, hv⟩ := g.2
  obtain ⟨b, -, w, hw⟩ := h.2
  rw [Subgroup.coe_mul, Units.val_mul, hv, hw, affineMatrix_mul, block_affineMatrix,
    block_affineMatrix, block_affineMatrix]

/-- The linear part `[[A, v], [0, 1]] ↦ A` of the affine group, a homomorphism into `GL_n(S)`. -/
def lin : affineSubgroup H →* GL (Fin n) S where
  toFun g := ⟨block g.1.val, block (g⁻¹).1.val,
    by rw [← block_mul, mul_inv_cancel, OneMemClass.coe_one, Units.val_one, block_one],
    by rw [← block_mul, inv_mul_cancel, OneMemClass.coe_one, Units.val_one, block_one]⟩
  map_one' := Units.ext (by simp)
  map_mul' g h := Units.ext (block_mul H g h)

/-- The matrix of the linear part is the leading block. -/
@[simp] theorem lin_val (g : affineSubgroup H) : (lin H g).val = block g.1.val := rfl

/-- The linear part of an element of the affine group of `H` lies in `H`. -/
theorem lin_mem (g : affineSubgroup H) : lin H g ∈ H := by
  obtain ⟨a, ha, v, hv⟩ := g.2
  have : lin H g = a := Units.ext (by rw [lin_val, hv, block_affineMatrix])
  rw [this]; exact ha

/-- The linear part as a homomorphism into `H`. -/
def lin' : affineSubgroup H →* H := (lin H).codRestrict H (lin_mem H)

/-- The translation `[[1, v], [0, 1]]` as an element of the affine group of `H`. -/
def trans (v : Fin n → S) : affineSubgroup H :=
  ⟨⟨affineMatrix 1 v, affineMatrix 1 (-v),
    by rw [affineMatrix_mul, Matrix.one_mul, Matrix.one_mulVec, neg_add_cancel, affineMatrix_one],
    by rw [affineMatrix_mul, Matrix.one_mul, Matrix.one_mulVec, add_neg_cancel, affineMatrix_one]⟩,
    ⟨1, H.one_mem, v, rfl⟩⟩

/-- The matrix of a translation. -/
@[simp] theorem trans_val (v : Fin n → S) : (trans H v).1.val = affineMatrix 1 v := rfl

/-- The product of the translations by `v` and `w` is the translation by `v + w`. -/
theorem trans_mul (v w : Fin n → S) : trans H v * trans H w = trans H (v + w) := by
  apply Subtype.ext; apply Units.ext
  rw [Subgroup.coe_mul, Units.val_mul, trans_val, trans_val, trans_val, affineMatrix_mul,
    Matrix.one_mul, Matrix.one_mulVec, add_comm w v]

/-- The translation by `0` is the identity. -/
theorem trans_zero : trans H 0 = 1 := by
  apply Subtype.ext; apply Units.ext
  rw [trans_val, affineMatrix_one]; rfl

/-- The inverse of the translation by `v` is the translation by `-v`. -/
theorem trans_inv (v : Fin n → S) : (trans H v)⁻¹ = trans H (-v) := by
  rw [inv_eq_iff_mul_eq_one, trans_mul, add_neg_cancel, trans_zero]

/-- The translations are distinct for distinct vectors. -/
theorem trans_injective : Function.Injective (trans H) := by
  intro v w h
  funext i
  have := congrFun (congrFun (congrArg (fun g : affineSubgroup H => g.1.val) h) i.castSucc)
    (Fin.last n)
  simpa using this

/-- An element lies in the kernel of the linear part exactly when it is a translation. -/
theorem mem_ker_lin (g : affineSubgroup H) : g ∈ (lin H).ker ↔ ∃ v, g = trans H v := by
  constructor
  · intro hg
    obtain ⟨a, -, v, hv⟩ := g.2
    have ha : block g.1.val = 1 := congrArg Units.val hg
    rw [hv, block_affineMatrix] at ha
    refine ⟨v, Subtype.ext (Units.ext ?_)⟩
    rw [hv, ha, trans_val]
  · rintro ⟨v, rfl⟩
    exact Units.ext (by simp)

/-- The translations commute with each other. -/
theorem ker_lin_comm (x y : (lin H).ker) : x * y = y * x := by
  obtain ⟨v, hv⟩ := (mem_ker_lin H x.1).1 x.2
  obtain ⟨w, hw⟩ := (mem_ker_lin H y.1).1 y.2
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, hv, hw, trans_mul, trans_mul, add_comm v w]

/-- Let `H` be solvable. Then the affine group of `H` is solvable: the translations form an abelian
normal subgroup, the kernel of the linear part, whose image lies in `H`. -/
theorem isSolvableGroup (hH : IsSolvableGroup H) : IsSolvableGroup (affineSubgroup H) := by
  have : Group.IsSolvable H := hH
  have : Group.IsSolvable (lin H).ker := Group.isSolvable_of_comm (ker_lin_comm H)
  refine Group.isSolvable_of_ker_le_range (lin H).ker.subtype (lin' H) ?_
  intro g hg
  refine ⟨⟨g, ?_⟩, rfl⟩
  have : (lin' H g : GL (Fin n) S) = 1 := congrArg Subtype.val hg
  exact this

/-- The element `[[B, 0], [0, 1]]` of the affine group, for `B ∈ H`. -/
def dil (b : GL (Fin n) S) (hb : b ∈ H) : affineSubgroup H :=
  ⟨⟨affineMatrix b.val 0, affineMatrix (b⁻¹).val 0,
    by rw [affineMatrix_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mulVec_zero,
      add_zero, affineMatrix_one],
    by rw [affineMatrix_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mulVec_zero,
      add_zero, affineMatrix_one]⟩,
    ⟨b, hb, 0, rfl⟩⟩

/-- The matrix of `[[B, 0], [0, 1]]`. -/
@[simp] theorem dil_val (b : GL (Fin n) S) (hb : b ∈ H) : (dil H b hb).1.val = affineMatrix b.val 0 :=
  rfl

/-- The commutator of the translation by `v` and `[[B, 0], [0, 1]]` is the translation by
`v - Bv`. -/
theorem commutator_trans_dil (v : Fin n → S) (b : GL (Fin n) S) (hb : b ∈ H) :
    ⁅trans H v, dil H b hb⁆ = trans H (v - b.val *ᵥ v) := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, trans_inv]
  apply Subtype.ext; apply Units.ext
  simp only [Subgroup.coe_mul, Units.val_mul, trans_val, dil_val, affineMatrix_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mulVec_zero, Matrix.mulVec_neg]
  congr 1
  abel

/-- The product of the translation by `v` and `[[B, 0], [0, 1]]` in the two orders. -/
theorem trans_mul_dil_ne (v : Fin n → S) (b : GL (Fin n) S) (hb : b ∈ H) (h : b.val *ᵥ v ≠ v) :
    trans H v * dil H b hb ≠ dil H b hb * trans H v := by
  intro e
  have e' := congrArg (fun g : affineSubgroup H => fun i : Fin n => g.1.val i.castSucc (Fin.last n)) e
  simp only [Subgroup.coe_mul, Units.val_mul, trans_val, dil_val, affineMatrix_mul,
    affineMatrix_castSucc_last, Matrix.mulVec_zero, zero_add, add_zero] at e'
  exact h e'.symm

/-- Let `S` be nontrivial and let `B ≠ 1` lie in `H`. Then the affine group of `H` is not simple: the
translations form the kernel of the linear part, which contains the translation by a nonzero vector
and misses `[[B, 0], [0, 1]]`. -/
theorem not_isSimpleGroup [Nontrivial S] (hn : 1 ≤ n) (b : GL (Fin n) S) (hb : b ∈ H) (hb1 : b ≠ 1) :
    ¬ IsSimpleGroup (affineSubgroup H) := by
  refine not_isSimpleGroup_of_hom (lin H) (g := trans H (Pi.single ⟨0, hn⟩ 1)) (g' := dil H b hb)
    (fun h => ?_) ((mem_ker_lin H _).2 ⟨_, rfl⟩) (fun h => hb1 (Units.ext ?_))
  · rw [← trans_zero H] at h
    have := congrFun (trans_injective H h) ⟨0, hn⟩
    simp at this
  · have := congrArg Units.val h
    rw [lin_val, dil_val, block_affineMatrix] at this
    exact this

/-- Over a field `S`, the elements of the affine group of `H` and of `(generalLinear S n).affine`
agree: the points of the affine extension of `GL_n` are the affine group of `GL_n`. -/
theorem points_affine_generalLinear_eq :
    (MatrixAlgGroup.generalLinear S n).affine.points S = affineSubgroup (⊤ : Subgroup (GL (Fin n) S)) := by
  rw [MatrixAlgGroup.points_affine, MatrixAlgGroup.points_generalLinear]

section One

variable {K : Type*} [Field K] (H : Subgroup (GL (Fin 1) K))

/-- Any two elements of `GL_1(K)` commute. -/
theorem gl_one_comm (a b : GL (Fin 1) K) : a * b = b * a := by
  apply Units.ext
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_comm]

/-- The group `GL_1(K)` of a finite field `K` is cyclic, since the determinant embeds it into the
cyclic group `K^×`. -/
theorem isCyclic_gl_one [Finite K] : IsCyclic (GL (Fin 1) K) :=
  isCyclic_of_injective (Matrix.GeneralLinearGroup.det) fun a b h => by
    apply Units.ext
    ext i j
    fin_cases i; fin_cases j
    have := congrArg Units.val h
    simpa [Matrix.det_fin_one] using this

/-- The affine group of a subgroup `H` of `GL_1(K)` is solvable. -/
theorem isSolvableGroup_one : IsSolvableGroup (affineSubgroup H) :=
  isSolvableGroup H (Group.isSolvable_of_comm fun a b => Subtype.ext (gl_one_comm a.1 b.1))

/-- For `B ∈ GL_1(K)` with entry `β`, the iterated commutators of the translation by `1` and
`[[B, 0], [0, 1]]` are the translations by `(1 - β)^k`. -/
theorem iterComm_trans_dil (b : GL (Fin 1) K) (hb : b ∈ H) (k : ℕ) :
    iterComm (trans H (fun _ => 1)) (dil H b hb) k = trans H (fun _ => (1 - b.val 0 0) ^ k) := by
  induction k with
  | zero => simp [iterComm]
  | succ k ih =>
    rw [iterComm_succ, ih, commutator_trans_dil]
    congr 1
    funext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct, pow_succ]
    ring

/-- Let `B ≠ 1` lie in the subgroup `H` of `GL_1(K)`. Then the affine group of `H` is not
nilpotent, since the iterated commutators of a translation and `[[B, 0], [0, 1]]` never reach the
identity. -/
theorem not_isNilpotentGroup_one (b : GL (Fin 1) K) (hb : b ∈ H) (hb1 : b ≠ 1) :
    ¬ IsNilpotentGroup (affineSubgroup H) := by
  have hβ : 1 - b.val 0 0 ≠ 0 := fun h => hb1 (Units.ext (by
    ext i j; fin_cases i; fin_cases j; simp [sub_eq_zero.1 h]))
  refine not_isNilpotentGroup_of_iterComm (g := trans H (fun _ => 1)) (h := dil H b hb) fun k e => ?_
  rw [iterComm_trans_dil, ← trans_zero H] at e
  have := congrFun (trans_injective H e) 0
  exact pow_ne_zero k hβ this

/-- Let `B ≠ 1` lie in the subgroup `H` of `GL_1(K)`. Then the affine group of `H` is not abelian:
the translation by `1` does not commute with `[[B, 0], [0, 1]]`. -/
theorem not_isCommutative_one (b : GL (Fin 1) K) (hb : b ∈ H) (hb1 : b ≠ 1) :
    ¬ IsCommutative (affineSubgroup H) :=
  not_isCommutative_of_not_isNilpotentGroup (not_isNilpotentGroup_one H b hb hb1)

/-- The translations of the affine group of `H ≤ GL_1(K)` are in bijection with `K`. -/
theorem natCard_ker_lin_one : Nat.card (lin H).ker = Nat.card K := by
  have hbij : Function.Bijective fun c : K => (⟨trans H (fun _ => c), (mem_ker_lin H _).2 ⟨_, rfl⟩⟩ :
      (lin H).ker) := by
    refine ⟨fun a b h => ?_, fun x => ?_⟩
    · exact congrFun (trans_injective H (congrArg Subtype.val h)) 0
    · obtain ⟨v, hv⟩ := (mem_ker_lin H x.1).1 x.2
      refine ⟨v 0, Subtype.ext ?_⟩
      rw [hv]
      congr 1
  exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm

/-- Let `K` be a finite field with a prime number of elements. Then the affine group of every
subgroup `H` of `GL_1(K)` is supersolvable: the translations form a cyclic normal subgroup of prime
order, and the quotient embeds into the cyclic group `GL_1(K)`. -/
theorem isSupersolvableGroup_one [Finite K] (hK : (Nat.card K).Prime) :
    IsSupersolvableGroup (affineSubgroup H) := by
  have : Fact (Nat.card K).Prime := ⟨hK⟩
  have : IsCyclic (lin H).ker := isCyclic_of_prime_card (natCard_ker_lin_one H)
  have : IsCyclic (GL (Fin 1) K) := isCyclic_gl_one
  have : IsCyclic (affineSubgroup H ⧸ (lin H).ker) := isCyclic_quotient_ker _
  exact isSupersolvableGroup_of_cyclic_normal_cyclic_quotient (lin H).ker

/-- The affine group of the trivial subgroup of `GL_1(K)` consists of the translations, so it is
abelian. -/
theorem isCommutative_bot : IsCommutative (affineSubgroup (⊥ : Subgroup (GL (Fin 1) K))) := by
  have hker : ∀ g : affineSubgroup (⊥ : Subgroup (GL (Fin 1) K)), g ∈ (lin ⊥).ker := fun g =>
    Subgroup.mem_bot.1 (lin_mem ⊥ g)
  exact isCommutative_of_comm fun x y =>
    congrArg Subtype.val (ker_lin_comm ⊥ ⟨x, hker x⟩ ⟨y, hker y⟩)

/-- The affine group of the trivial subgroup of `GL_1(K)` has as many elements as `K`. -/
theorem natCard_bot : Nat.card (affineSubgroup (⊥ : Subgroup (GL (Fin 1) K))) = Nat.card K := by
  have hker : ∀ g : affineSubgroup (⊥ : Subgroup (GL (Fin 1) K)), g ∈ (lin ⊥).ker := fun g =>
    Subgroup.mem_bot.1 (lin_mem ⊥ g)
  rw [← natCard_ker_lin_one (K := K) ⊥]
  exact Nat.card_congr ⟨fun g => ⟨g, hker g⟩, fun g => g.1, fun _ => rfl, fun _ => rfl⟩

end One

/-- A finite field with at least three elements has an element other than `0` and `1`. -/
theorem exists_ne_zero_ne_one {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h : 3 ≤ Fintype.card K) : ∃ α : K, α ≠ 0 ∧ α ≠ 1 := by
  by_contra hne
  simp only [not_exists, not_and, not_not] at hne
  have hsub : (Finset.univ : Finset K) ⊆ {0, 1} := fun α _ => by
    by_cases h0 : α = 0
    · simp [h0]
    · simp [hne α h0]
  have := Finset.card_le_card hsub
  rw [Finset.card_univ] at this
  have := Finset.card_le_two (a := (0 : K)) (b := 1)
  omega

/-- The scalar `1 × 1` matrix of a unit `α` as an element of `GL_1(K)`. -/
def scalarGL {K : Type*} [Field K] (α : Kˣ) : GL (Fin 1) K :=
  Units.map (Matrix.scalar (Fin 1) : K →+* _).toMonoidHom α

/-- The scalar matrix of a unit `α ≠ 1` is not the identity. -/
theorem scalarGL_ne_one {K : Type*} [Field K] {α : Kˣ} (h : α ≠ 1) : scalarGL α ≠ 1 := by
  intro e
  have := congrArg (fun x : GL (Fin 1) K => (x : Matrix (Fin 1) (Fin 1) K) 0 0) e
  change (Matrix.scalar (Fin 1) (α : K) : Matrix (Fin 1) (Fin 1) K) 0 0 =
    (1 : Matrix (Fin 1) (Fin 1) K) 0 0 at this
  rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at this
  exact h (Units.ext this)

end Catalogue.Properties.GroupFamiliesAffine
