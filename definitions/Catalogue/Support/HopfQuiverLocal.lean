import Catalogue.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.BigOperators.Fin

/-! Helpers shared by the definitions of the Hopf, quiver, and local algebras and their maps.

* `relTensor P c` is the structure tensor on an index type `ι` in which the product of the basis
  elements `i` and `j` is `c i j` times the basis element `k` with `P i j k`, and zero when there
  is none. For a relation `P` with at most one such `k`, it satisfies the associativity equations
  when the partial product is associative and `c` satisfies the cocycle condition
  (`relTensor_assoc`, and `optionTensor_assoc` for a partial product given as a function to
  `Option ι`); `relTensor_isLeftUnit` and `relTensor_isRightUnit` give identities that are sums of
  basis elements through a count that `decide` can check.
* `assocCheck T i` checks the associativity equations with first index `i` by evaluation, for
  `decide` on small examples (`isAssoc_of_assocCheck`).
* `numbered e T` is the tensor on `Fin d` of a tensor `T` on `ι`, through a numbering
  `e : Fin d ≃ ι` of the basis; associativity and identities transfer along it.
* `StructAlg.mul_of_isLeftUnit` and `StructAlg.mul_of_isRightUnit` give identities whose
  coordinates are a vector `u`, such as a sum of idempotents, and `diagonalPolynomial_structAlg`
  writes the squaring polynomials of `StructAlg R T` through `T`.
* `tensorSquareBasis b` is the basis `b i ⊗ b j` of `A ⊗ A`, ordered lexicographically by
  `(i, j)`, and `tensorSquareMap b D` is the linear map that sends `b i` to
  `∑ j k, D i j k • b j ⊗ b k`, the form of the comultiplications. -/

namespace Catalogue.HopfQuiverLocal

open OpenTanuki Finset Module

open scoped TensorProduct

section Tensors

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- A tensor `T` on `ι` satisfies the associativity equations
`∑ m, T i j m * T m k l = ∑ m, T j k m * T i m l`. -/
def IsAssoc (T : ι → ι → ι → R) : Prop :=
  ∀ i j k l, ∑ m, T i j m * T m k l = ∑ m, T j k m * T i m l

/-- The vector `u` gives a left identity of the tensor `T`: `∑ i, u i * T i j k` is `1` when
`j = k` and `0` otherwise. -/
def IsLeftUnit [DecidableEq ι] (T : ι → ι → ι → R) (u : ι → R) : Prop :=
  ∀ j k, ∑ i, u i * T i j k = if j = k then 1 else 0

/-- The vector `u` gives a right identity of the tensor `T`: `∑ j, u j * T i j k` is `1` when
`i = k` and `0` otherwise. -/
def IsRightUnit [DecidableEq ι] (T : ι → ι → ι → R) (u : ι → R) : Prop :=
  ∀ i k, ∑ j, u j * T i j k = if i = k then 1 else 0

/-- The tensor on `ι` in which the product of the basis elements `i` and `j` is `c i j` times the
basis element `k` with `P i j k`, and zero when there is none. -/
def relTensor (P : ι → ι → ι → Prop) [∀ i j k, Decidable (P i j k)] (c : ι → ι → R) :
    ι → ι → ι → R :=
  fun i j k => if P i j k then c i j else 0

/-- The tensor of a partial product `P` with at most one product of each pair satisfies the
associativity equations when the partial product is associative and the coefficients satisfy the
cocycle condition `c i j * c m k = c j k * c i m'` for `m = ij`, `m' = jk`. -/
theorem relTensor_assoc (P : ι → ι → ι → Prop) [∀ i j k, Decidable (P i j k)] (c : ι → ι → R)
    (hfun : ∀ i j k k', P i j k → P i j k' → k = k')
    (hP : ∀ i j k l, (∃ m, P i j m ∧ P m k l) ↔ ∃ m, P j k m ∧ P i m l)
    (hc : ∀ i j k l m m', P i j m → P m k l → P j k m' → P i m' l →
      c i j * c m k = c j k * c i m') :
    IsAssoc (relTensor P c) := by
  intro i j k l
  by_cases h : ∃ m, P i j m ∧ P m k l
  · obtain ⟨m, h1, h2⟩ := h
    obtain ⟨m', h3, h4⟩ := (hP i j k l).1 ⟨m, h1, h2⟩
    rw [sum_eq_single m (fun b _ hb => by
        simp [relTensor, show ¬ P i j b from fun h => hb (hfun _ _ _ _ h h1)]) (by simp),
      sum_eq_single m' (fun b _ hb => by
        simp [relTensor, show ¬ P j k b from fun h => hb (hfun _ _ _ _ h h3)]) (by simp)]
    simp only [relTensor, h1, h2, h3, h4, ↓reduceIte]
    exact hc i j k l m m' h1 h2 h3 h4
  · have h' : ¬ ∃ m, P j k m ∧ P i m l := fun h'' => h ((hP i j k l).2 h'')
    rw [sum_eq_zero fun m _ => ?_, sum_eq_zero fun m _ => ?_]
    · simp only [relTensor]
      split_ifs with h1 h2
      · exact absurd ⟨m, h1, h2⟩ h'
      all_goals simp
    · simp only [relTensor]
      split_ifs with h1 h2
      · exact absurd ⟨m, h1, h2⟩ h
      all_goals simp

/-- The tensor of a partial product `μ : ι → ι → Option ι`, in which the product of `i` and `j`
is `c i j` times `k` when `μ i j = some k` and zero when `μ i j = none`, satisfies the
associativity equations when `μ` is associative and `c` satisfies the cocycle condition. -/
theorem optionTensor_assoc [DecidableEq ι] (μ : ι → ι → Option ι) (c : ι → ι → R)
    (hμ : ∀ i j k, (μ i j).bind (fun m => μ m k) = (μ j k).bind (fun m => μ i m))
    (hc : ∀ i j k m m', μ i j = some m → μ j k = some m' → c i j * c m k = c j k * c i m') :
    IsAssoc (relTensor (fun i j k => μ i j = some k) c) :=
  relTensor_assoc _ _ (fun i j k k' h h' => Option.some.inj (h.symm.trans h'))
    (fun i j k l => by
      have h := hμ i j k
      constructor
      · rintro ⟨m, h1, h2⟩
        have : (μ j k).bind (fun m => μ i m) = some l := by rw [← h, h1]; exact h2
        obtain ⟨m', h3, h4⟩ := Option.bind_eq_some_iff.1 this
        exact ⟨m', h3, h4⟩
      · rintro ⟨m, h1, h2⟩
        have : (μ i j).bind (fun m => μ m k) = some l := by rw [h, h1]; exact h2
        obtain ⟨m', h3, h4⟩ := Option.bind_eq_some_iff.1 this
        exact ⟨m', h3, h4⟩)
    (fun i j k _ m m' h1 _ h3 _ => hc i j k m m' h1 h3)

/-- A vector `u` with entries `0` and `1`, the indicator of `U`, gives a left identity of the
tensor of a partial product with coefficients `1` when, for all `j` and `k`, exactly one `i` with
`U i` has `ij = k` if `j = k`, and none does otherwise. -/
theorem relTensor_isLeftUnit [DecidableEq ι] (P : ι → ι → ι → Prop) [∀ i j k, Decidable (P i j k)]
    (U : ι → Prop) [DecidablePred U]
    (h : ∀ j k, (univ.filter fun i => U i ∧ P i j k).card = if j = k then 1 else 0) :
    IsLeftUnit (relTensor P fun _ _ => (1 : R)) (fun i => if U i then 1 else 0) := by
  intro j k
  have e : ∑ i, (if U i then (1 : R) else 0) * relTensor P (fun _ _ => (1 : R)) i j k =
      ((univ.filter fun i => U i ∧ P i j k).card : R) := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp only [relTensor]
    split_ifs <;> simp_all
  rw [e, h]
  split_ifs <;> simp

/-- A vector `u` with entries `0` and `1`, the indicator of `U`, gives a right identity of the
tensor of a partial product with coefficients `1` when, for all `i` and `k`, exactly one `j` with
`U j` has `ij = k` if `i = k`, and none does otherwise. -/
theorem relTensor_isRightUnit [DecidableEq ι] (P : ι → ι → ι → Prop) [∀ i j k, Decidable (P i j k)]
    (U : ι → Prop) [DecidablePred U]
    (h : ∀ i k, (univ.filter fun j => U j ∧ P i j k).card = if i = k then 1 else 0) :
    IsRightUnit (relTensor P fun _ _ => (1 : R)) (fun j => if U j then 1 else 0) := by
  intro i k
  have e : ∑ j, (if U j then (1 : R) else 0) * relTensor P (fun _ _ => (1 : R)) i j k =
      ((univ.filter fun j => U j ∧ P i j k).card : R) := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    simp only [relTensor]
    split_ifs <;> simp_all
  rw [e, h]
  split_ifs <;> simp

/-- Associativity passes along a ring homomorphism applied to the structure constants, such as
the cast of an integer tensor to a field. -/
theorem isAssoc_map {S : Type*} [CommRing S] (f : R →+* S) {T : ι → ι → ι → R} (h : IsAssoc T) :
    IsAssoc (fun i j k => f (T i j k)) := by
  intro i j k l
  have := congrArg f (h i j k l)
  simpa only [map_sum, map_mul] using this

/-- A left identity passes along a ring homomorphism applied to the structure constants and to the
coordinates of the identity. -/
theorem isLeftUnit_map [DecidableEq ι] {S : Type*} [CommRing S] (f : R →+* S) {T : ι → ι → ι → R}
    {u : ι → R} (h : IsLeftUnit T u) : IsLeftUnit (fun i j k => f (T i j k)) (fun i => f (u i)) := by
  intro j k
  have := congrArg f (h j k)
  simp only [map_sum, map_mul] at this
  rw [this]
  split_ifs <;> simp

/-- A right identity passes along a ring homomorphism applied to the structure constants and to
the coordinates of the identity. -/
theorem isRightUnit_map [DecidableEq ι] {S : Type*} [CommRing S] (f : R →+* S) {T : ι → ι → ι → R}
    {u : ι → R} (h : IsRightUnit T u) : IsRightUnit (fun i j k => f (T i j k)) (fun i => f (u i)) := by
  intro i k
  have := congrArg f (h i k)
  simp only [map_sum, map_mul] at this
  rw [this]
  split_ifs <;> simp

/-- The tensor on `Fin d` of a tensor `T` on `ι` through the numbering `e`, in which the basis
element with index `a` is the basis element `e a` of `ι`. -/
def numbered {d : ℕ} (e : Fin d ≃ ι) (T : ι → ι → ι → R) : Tensor d d d R :=
  fun a b c => T (e a) (e b) (e c)

/-- Associativity passes from a tensor on `ι` to its numbered tensor. -/
theorem numbered_assoc {d : ℕ} (e : Fin d ≃ ι) {T : ι → ι → ι → R} (h : IsAssoc T) :
    IsAssoc (numbered e T) := by
  intro a b c l
  simp only [numbered]
  rw [e.sum_comp (fun m => T (e a) (e b) m * T m (e c) (e l)),
    e.sum_comp (fun m => T (e b) (e c) m * T (e a) m (e l))]
  exact h _ _ _ _

/-- A left identity passes from a tensor on `ι` to its numbered tensor. -/
theorem numbered_isLeftUnit [DecidableEq ι] {d : ℕ} (e : Fin d ≃ ι) {T : ι → ι → ι → R}
    {u : ι → R} (h : IsLeftUnit T u) : IsLeftUnit (numbered e T) (u ∘ e) := by
  intro b c
  simp only [numbered, Function.comp_apply]
  rw [e.sum_comp (fun m => u m * T m (e b) (e c)), h]
  simp only [e.injective.eq_iff]

/-- A right identity passes from a tensor on `ι` to its numbered tensor. -/
theorem numbered_isRightUnit [DecidableEq ι] {d : ℕ} (e : Fin d ≃ ι) {T : ι → ι → ι → R}
    {u : ι → R} (h : IsRightUnit T u) : IsRightUnit (numbered e T) (u ∘ e) := by
  intro a c
  simp only [numbered, Function.comp_apply]
  rw [e.sum_comp (fun m => u m * T (e a) m (e c)), h]
  simp only [e.injective.eq_iff]

/-- The associativity equations of a tensor on `Fin d` with first index `i`, checked by evaluation:
`∑ m, T i j m * T m k l = ∑ m, T j k m * T i m l` for all `j`, `k`, `l`, with the sums written over
`List.finRange d`. -/
def assocCheck {R : Type*} [CommRing R] [DecidableEq R] {d : ℕ} (T : Fin d → Fin d → Fin d → R)
    (i : Fin d) : Bool :=
  (List.finRange d).all fun j => (List.finRange d).all fun k => (List.finRange d).all fun l =>
    ((List.finRange d).map fun m => T i j m * T m k l).sum ==
      ((List.finRange d).map fun m => T j k m * T i m l).sum

/-- A tensor whose associativity equations pass `assocCheck` for every first index satisfies them. -/
theorem isAssoc_of_assocCheck {R : Type*} [CommRing R] [DecidableEq R] {d : ℕ}
    {T : Fin d → Fin d → Fin d → R} (h : ∀ i, assocCheck T i = true) : IsAssoc T := by
  intro i j k l
  have := h i
  simp only [assocCheck, List.all_eq_true, List.mem_finRange, forall_const, beq_iff_eq] at this
  rw [Fin.sum_univ_def, Fin.sum_univ_def]
  exact this j k l

end Tensors

/-! ### Identities and associativity in `StructAlg` -/

section StructAlg

variable {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}

/-- The element with coordinates `u` is a left identity when `u` gives a left identity of the
structure tensor. -/
theorem StructAlg.mul_of_isLeftUnit {u : Fin d → R} (h : IsLeftUnit T u) (x : StructAlg R T) :
    (show StructAlg R T from u) * x = x := by
  refine StructAlg.ext fun k => ?_
  rw [StructAlg.mul_apply, sum_comm]
  have key : ∀ j, ∑ i, T i j k * u i * x j = (if j = k then 1 else 0) * x j := fun j => by
    rw [← h j k, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have hsum : ∀ y : Fin d → R, ∑ j, (if j = k then (1 : R) else 0) * y j = y k := fun y => by
    simp
  rw [sum_congr rfl fun j _ => key j]
  exact hsum x

/-- The element with coordinates `u` is a right identity when `u` gives a right identity of the
structure tensor. -/
theorem StructAlg.mul_of_isRightUnit {u : Fin d → R} (h : IsRightUnit T u)
    (x : StructAlg R T) : x * (show StructAlg R T from u) = x := by
  refine StructAlg.ext fun k => ?_
  rw [StructAlg.mul_apply]
  have key : ∀ i, ∑ j, T i j k * x i * u j = (if i = k then 1 else 0) * x i := fun i => by
    rw [← h i k, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  have hsum : ∀ y : Fin d → R, ∑ i, (if i = k then (1 : R) else 0) * y i = y k := fun y => by
    simp
  rw [sum_congr rfl fun i _ => key i]
  exact hsum x

/-- The product of `StructAlg R T` is associative when `T` satisfies the associativity
equations. -/
theorem StructAlg.mul_assoc_of_isAssoc (h : IsAssoc T) (x y z : StructAlg R T) :
    x * y * z = x * (y * z) :=
  StructAlg.mul_assoc_of_tensor h x y z

/-- The squaring polynomials of `StructAlg R T` in its standard basis are
`∑ i j, T i j o X_i X_j`. -/
theorem diagonalPolynomial_structAlg (o : Fin d) :
    diagonalPolynomial StructAlg.basis StructAlg.basis (LinearMap.mul R (StructAlg R T)) o =
      ∑ i, ∑ j, MvPolynomial.C (T i j o) * MvPolynomial.X i * MvPolynomial.X j := by
  simp only [diagonalPolynomial, bilinearTensor, LinearMap.mul_apply', StructAlg.basis_repr,
    StructAlg.basis_mul_basis_apply]

/-- Evaluating the squaring polynomials of `StructAlg R T` at the coordinates of `x` gives the
coordinates of `x * x`. -/
theorem eval_diagonalPolynomial_structAlg (x : StructAlg R T) (o : Fin d) :
    MvPolynomial.eval (show Fin d → R from x)
      (diagonalPolynomial StructAlg.basis StructAlg.basis (LinearMap.mul R (StructAlg R T)) o) =
      (x * x) o := by
  have := eval_diagonalPolynomial (StructAlg.basis : Basis (Fin d) R (StructAlg R T))
    StructAlg.basis (LinearMap.mul R (StructAlg R T)) x o
  exact this

end StructAlg

/-! ### Tensor squares -/

section TensorSquare

variable {R : Type*} [CommRing R] {A : Type*} [AddCommGroup A] [Module R A] {d : ℕ}

/-- The basis `b i ⊗ b j` of `A ⊗ A`, ordered lexicographically by `(i, j)`: the element with
index `d i + j` is `b i ⊗ b j`. -/
noncomputable def tensorSquareBasis {R : Type*} [CommRing R] {A : Type*} [AddCommGroup A]
    [Module R A] {d : ℕ} (b : Basis (Fin d) R A) : Basis (Fin (d * d)) R (A ⊗[R] A) :=
  (b.tensorProduct b).reindex finProdFinEquiv

/-- The element of `tensorSquareBasis b` with index `d i + j` is `b i ⊗ b j`. -/
theorem tensorSquareBasis_apply (b : Basis (Fin d) R A) (i j : Fin d) :
    tensorSquareBasis b (finProdFinEquiv (i, j)) = b i ⊗ₜ b j := by
  simp [tensorSquareBasis]

/-- The coordinate with index `d j + k` of `x ⊗ y` in `tensorSquareBasis b` is the product of the
coordinates `j` of `x` and `k` of `y`. -/
theorem tensorSquareBasis_repr_tmul (b : Basis (Fin d) R A) (x y : A) (j k : Fin d) :
    (tensorSquareBasis b).repr (x ⊗ₜ[R] y) (finProdFinEquiv (j, k)) = b.repr x j * b.repr y k := by
  rw [tensorSquareBasis, Basis.repr_reindex_apply, Equiv.symm_apply_apply,
    Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]

/-- The linear map `A → A ⊗ A` that sends `b i` to `∑ j k, D i j k • b j ⊗ b k`. -/
noncomputable def tensorSquareMap {R : Type*} [CommRing R] {A : Type*} [AddCommGroup A]
    [Module R A] {d : ℕ} (b : Basis (Fin d) R A) (D : Fin d → Fin d → Fin d → R) :
    A →ₗ[R] A ⊗[R] A :=
  b.constr R fun i => ∑ j, ∑ k, D i j k • (b j ⊗ₜ[R] b k)

/-- The image of a basis element under `tensorSquareMap b D`. -/
theorem tensorSquareMap_basis (b : Basis (Fin d) R A) (D : Fin d → Fin d → Fin d → R)
    (i : Fin d) : tensorSquareMap b D (b i) = ∑ j, ∑ k, D i j k • (b j ⊗ₜ[R] b k) := by
  rw [tensorSquareMap, Basis.constr_basis]

/-- The coordinate with index `d j + k` of the image of `b i` under `tensorSquareMap b D` is
`D i j k`. -/
theorem tensorSquareMap_repr (b : Basis (Fin d) R A) (D : Fin d → Fin d → Fin d → R)
    (i j k : Fin d) :
    (tensorSquareBasis b).repr (tensorSquareMap b D (b i)) (finProdFinEquiv (j, k)) = D i j k := by
  classical
  rw [tensorSquareMap_basis, tensorSquareBasis, Basis.repr_reindex_apply,
    Equiv.symm_apply_apply]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
    Pi.smul_apply, Basis.tensorProduct_repr_tmul_apply, Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul]
  rw [sum_eq_single j (fun a _ ha => by simp [ha]) (by simp),
    sum_eq_single k (fun a _ ha => by simp [ha]) (by simp)]
  simp

end TensorSquare

end Catalogue.HopfQuiverLocal
