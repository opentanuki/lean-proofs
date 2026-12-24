import Catalogue.Properties.Transfer
import Catalogue.Support.HopfQuiverLocal

/-! Helpers for the properties of the local, quiver, and Hopf algebras, for algebras given by
structure constants `StructAlg R T`.

* The coordinates of `x e_j` are `∑ i, T i j k * x i` (`mul_basis_apply`), and those of `e_i x`
  are `∑ j, T i j k * x j` (`basis_mul_apply`).
* A ring is unital and associative (`isUnital_ring`, `isAssociative_ring`), which gives these
  properties to every `StructAlg R T` with a ring structure `StructAlg.ring`.
* Weights on the basis that the product does not lower, `T i j k ≠ 0 → w i + w j ≤ w k`, make
  the elements without coordinates of weight `0` an ideal (`mul_apply_eq_zero_of_weight`) of
  nilpotent elements (`pow_apply_eq_zero_of_weight`, `isNilpotent_of_weight`), so
  that the algebra is local when every nonzero element supported in weight `0` is a unit
  (`isLocal_of_weight`), in particular over a field when only the identity has weight `0`
  (`isLocal_of_weight_field`).
* Over a field, a linear form `φ(x) := ∑ k, c k * x k` and a partner `p i` for every basis element
  `e_i`, with `φ(e_i e_{p(i)}) ≠ 0` and `φ(e_{i'} e_{p(i)}) = 0` for `i' ≠ i`, make the algebra
  Frobenius (`isFrobenius_of_partner`, and `isFrobenius_of_partner_numbered` for a basis numbered
  by another index type); for a partial product, the sums `∑ k, c k * T i j k` reduce to one term
  or vanish (`sum_mul_relTensor_of_unique`, `sum_mul_relTensor_eq_zero`).
* Two basis elements whose products in the two orders have different coordinates do not commute
  (`not_isCommutative_of_tensor`); for the algebra of a partial product `P` with coefficients `1`,
  commutativity follows from the symmetry of `P` (`isCommutative_relTensor`) and fails at a product
  `ij = k` with `ji ≠ k` (`not_isCommutative_relTensor`).
* Associativity of a table of terms (`sparseVal`, `sparseMul`) follows from a term-by-term check of
  the associativity equations (`sparseCheck`, `assoc_of_sparseCheck`), and over a field from the associativity with a set of generators on the
  right when every other basis element is reached from earlier ones (`isAssociative_of_generators`). -/

namespace Catalogue.Properties.LocalQuiverHopf

open OpenTanuki Finset Module HopfQuiverLocal

variable {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}

/-! ### Coordinates of products with basis elements -/

/-- The coordinates of `x e_j` are `(x e_j)_k = ∑ i, T i j k * x i`. -/
theorem mul_basis_apply (x : StructAlg R T) (j k : Fin d) :
    (x * StructAlg.basis j : StructAlg R T) k = ∑ i, T i j k * x i := by
  rw [StructAlg.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single j (fun b _ hb => by rw [StructAlg.basis_apply, ite_eq_right (Ne.symm hb), mul_zero])
    (fun h => absurd (mem_univ j) h), StructAlg.basis_apply, ite_eq_left rfl, mul_one]

/-- The coordinates of `e_i x` are `(e_i x)_k = ∑ j, T i j k * x j`. -/
theorem basis_mul_apply (x : StructAlg R T) (i k : Fin d) :
    (StructAlg.basis i * x : StructAlg R T) k = ∑ j, T i j k * x j := by
  rw [StructAlg.mul_apply, sum_eq_single i (fun a _ ha => sum_eq_zero fun b _ => by
    rw [StructAlg.basis_apply, ite_eq_right (Ne.symm ha), mul_zero, zero_mul])
    (fun h => absurd (mem_univ i) h)]
  refine sum_congr rfl fun j _ => ?_
  rw [StructAlg.basis_apply, ite_eq_left rfl, mul_one]

/-! ### Rings given by structure constants -/

section Ring

variable (e : StructAlg R T) (h1 : ∀ x : StructAlg R T, e * x = x)
  (h2 : ∀ x : StructAlg R T, x * e = x) (h3 : ∀ x y z : StructAlg R T, x * y * z = x * (y * z))

/-- A ring is unital, with its identity. -/
theorem isUnital_ring {A : Type*} [Ring A] : Properties.IsUnital A :=
  ⟨⟨1, fun x => ⟨one_mul x, mul_one x⟩⟩⟩

/-- A ring is associative. -/
theorem isAssociative_ring {A : Type*} [Ring A] : IsAssociative A :=
  isAssociative_iff.2 mul_assoc

/-- For weights `w` on the basis that the product does not lower, in the sense that
`T i j k ≠ 0` forces `w i + w j ≤ w k`, the left product `y x` has no coordinate of weight `0`
when `x` has none. -/
theorem mul_apply_eq_zero_of_weight (w : Fin d → ℕ) (hT : ∀ i j k, T i j k ≠ 0 → w i + w j ≤ w k)
    (y x : StructAlg R T) (hx : ∀ k, w k = 0 → x k = 0) (k : Fin d) (hk : w k = 0) :
    (y * x : StructAlg R T) k = 0 := by
  rw [StructAlg.mul_apply]
  refine sum_eq_zero fun a _ => sum_eq_zero fun c _ => ?_
  by_cases hT0 : T a c k = 0
  · rw [hT0, zero_mul, zero_mul]
  · have := hT a c k hT0
    rw [hx c (by omega), mul_zero]

/-- For weights `w` on the basis that the product does not lower, the power `x^m` of an element
`x` without coordinates of weight `0` has no coordinates of weight less than `m`. -/
theorem pow_apply_eq_zero_of_weight (w : Fin d → ℕ) (hT : ∀ i j k, T i j k ≠ 0 → w i + w j ≤ w k)
    (x : StructAlg R T) (hx : ∀ k, w k = 0 → x k = 0) (m : ℕ) (k : Fin d) (hk : w k < m) :
    (letI := StructAlg.ring e h1 h2 h3; x ^ m) k = 0 := by
  let _ := StructAlg.ring e h1 h2 h3
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, StructAlg.mul_apply]
    refine sum_eq_zero fun a _ => sum_eq_zero fun c _ => ?_
    by_cases hT0 : T a c k = 0
    · rw [hT0, zero_mul, zero_mul]
    · have := hT a c k hT0
      by_cases hc : w c = 0
      · rw [hx c hc, mul_zero]
      · rw [ih a (by omega), mul_zero, zero_mul]

/-- For weights `w` on the basis that the product does not lower, an element without coordinates
of weight `0` is nilpotent. -/
theorem isNilpotent_of_weight (w : Fin d → ℕ) (hT : ∀ i j k, T i j k ≠ 0 → w i + w j ≤ w k)
    (x : StructAlg R T) (hx : ∀ k, w k = 0 → x k = 0) :
    letI := StructAlg.ring e h1 h2 h3; IsNilpotent x := by
  let _ := StructAlg.ring e h1 h2 h3
  refine ⟨∑ k, w k + 1, StructAlg.ext fun k => ?_⟩
  rw [pow_apply_eq_zero_of_weight e h1 h2 h3 w hT x hx _ k
    (Nat.lt_succ_of_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ k)))]
  rfl

/-- `StructAlg R T` with an associative product and an identity `e` is local when the basis has
weights `w` that the product does not lower (`T i j k ≠ 0 → w i + w j ≤ w k`), `e ≠ 0` has no
coordinates of positive weight, and every nonzero element without coordinates of positive weight
is a unit: the elements without coordinates of weight `0` form a nilpotent ideal, and an element
with a nonzero part of weight `0` is that part, a unit, times one plus a nilpotent element. -/
theorem isLocal_of_weight (w : Fin d → ℕ) (hT : ∀ i j k, T i j k ≠ 0 → w i + w j ≤ w k)
    (he : ∀ k, w k ≠ 0 → e k = 0) (hne : e ≠ 0)
    (hB : ∀ x : StructAlg R T, (∀ k, w k ≠ 0 → x k = 0) → x ≠ 0 →
      letI := StructAlg.ring e h1 h2 h3; IsUnit x) :
    letI := StructAlg.ring e h1 h2 h3; IsLocal (StructAlg R T) := by
  let _ := StructAlg.ring e h1 h2 h3
  -- the part of weight `0`
  let π : StructAlg R T → StructAlg R T := fun x k => if w k = 0 then x k else 0
  have hπ : ∀ x k, π x k = if w k = 0 then x k else 0 := fun _ _ => rfl
  have hπadd : ∀ x y, π (x + y) = π x + π y := fun x y => StructAlg.ext fun k => by
    rw [StructAlg.add_apply, hπ, hπ, hπ, StructAlg.add_apply]
    split_ifs <;> simp
  have hπone : π 1 = 1 := StructAlg.ext fun k => by
    rw [hπ]
    split_ifs with hk
    · rfl
    · exact (he k hk).symm
  have hunit : ∀ a : StructAlg R T, π a ≠ 0 → IsUnit a := by
    intro a ha
    obtain ⟨u, hu⟩ := hB (π a) (fun k hk => by rw [hπ, ite_eq_right hk]) ha
    have hn : ∀ k, w k = 0 → (a - π a) k = 0 := fun k hk => by
      rw [StructAlg.sub_apply, hπ, ite_eq_left hk, sub_self]
    have hnil : IsNilpotent ((↑u⁻¹ : StructAlg R T) * (a - π a)) :=
      isNilpotent_of_weight e h1 h2 h3 w hT _
        (mul_apply_eq_zero_of_weight w hT _ _ hn)
    have ha' : a = ↑u * (1 + ↑u⁻¹ * (a - π a)) := by
      rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul, hu, add_sub_cancel]
    rw [ha']
    exact u.isUnit.mul hnil.isUnit_one_add
  have : Nontrivial (StructAlg R T) := ⟨⟨1, 0, hne⟩⟩
  refine ⟨fun {a b} hab => ?_⟩
  by_cases ha : π a = 0
  · right
    refine hunit b fun hb => ?_
    have h := congrArg π hab
    rw [hπadd, ha, hb, add_zero, hπone] at h
    exact hne h.symm
  · exact Or.inl (hunit a ha)

/-- Over a field `K`, `StructAlg K T` with an associative product and the identity `e = e_{i₀}` is
local when the basis has weights `w` that the product does not lower
(`T i j k ≠ 0 → w i + w j ≤ w k`) and `i₀` is the only basis element of weight `0`. -/
theorem isLocal_of_weight_field {K : Type*} [Field K] {T : Tensor d d d K} (e : StructAlg K T)
    (h1 : ∀ x : StructAlg K T, e * x = x) (h2 : ∀ x : StructAlg K T, x * e = x)
    (h3 : ∀ x y z : StructAlg K T, x * y * z = x * (y * z)) (i₀ : Fin d)
    (he : ∀ k, e k = if k = i₀ then 1 else 0) (w : Fin d → ℕ) (hw : ∀ k, w k = 0 ↔ k = i₀)
    (hT : ∀ i j k, T i j k ≠ 0 → w i + w j ≤ w k) :
    letI := StructAlg.ring e h1 h2 h3; IsLocal (StructAlg K T) := by
  let _ := StructAlg.ring e h1 h2 h3
  refine isLocal_of_weight e h1 h2 h3 w hT (fun k hk => by
      rw [he k, ite_eq_right (fun h => hk ((hw k).2 h))])
    (fun h0 => by
      have := congrArg (fun x : StructAlg K T => x i₀) h0
      simp only [he, StructAlg.zero_apply] at this
      exact one_ne_zero this) (fun x hx hx0 => ?_)
  -- `x = c • 1` with `c := x i₀ ≠ 0`
  have hxe : x = x i₀ • (1 : StructAlg K T) := StructAlg.ext fun k => by
    rw [StructAlg.smul_apply]
    show x k = x i₀ * e k
    rw [he k]
    by_cases hk : k = i₀
    · rw [ite_eq_left hk, mul_one, hk]
    · rw [ite_eq_right hk, mul_zero]
      exact hx k (fun h => hk ((hw k).1 h))
  have hc : x i₀ ≠ 0 := fun h => hx0 (by rw [hxe, h, zero_smul])
  set c := x i₀ with hcdef
  refine ⟨⟨x, c⁻¹ • 1, ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, mul_one, hxe, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · rw [smul_mul_assoc, one_mul, hxe, smul_smul, inv_mul_cancel₀ hc, one_smul]

end Ring

/-! ### Frobenius algebras -/

/-- Over a field `K`, `StructAlg K T` is Frobenius when the linear form `φ(x) := ∑ k, c k * x k`
pairs each basis element `e_i` with a partner `e_{p(i)}`: `φ(e_i e_{p(i)}) ≠ 0` and
`φ(e_{i'} e_{p(i)}) = 0` for every `i' ≠ i`. Then `φ(x e_{p(i)}) = x_i φ(e_i e_{p(i)})`, so
`φ(xy) = 0` for every `y` forces `x = 0`. -/
theorem isFrobenius_of_partner {K : Type*} [Field K] {T : Tensor d d d K} (c : Fin d → K)
    (p : Fin d → Fin d) (hdiag : ∀ i, ∑ k, c k * T i (p i) k ≠ 0)
    (hoff : ∀ i i', i' ≠ i → ∑ k, c k * T i' (p i) k = 0) :
    IsFrobenius K (StructAlg K T) := by
  let φ : StructAlg K T →ₗ[K] K :=
    { toFun := fun x => ∑ k, c k * x k
      map_add' := fun x y => by
        simp only [StructAlg.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun r x => by
        simp only [StructAlg.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun k _ => by ring }
  have hφ : ∀ x, φ x = ∑ k, c k * x k := fun _ => rfl
  refine isFrobenius_of_left φ fun a ha => StructAlg.ext fun i => ?_
  have h := ha (StructAlg.basis (p i))
  rw [hφ] at h
  simp only [mul_basis_apply, mul_sum] at h
  rw [sum_comm] at h
  have h' : ∑ i', a i' * ∑ k, c k * T i' (p i) k = 0 := by
    rw [← h]
    exact sum_congr rfl fun i' _ => by rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  rw [sum_eq_single i (fun i' _ hi' => by rw [hoff i i' hi', mul_zero])
    (fun h => absurd (mem_univ i) h)] at h'
  exact (mul_eq_zero.1 h').resolve_right (hdiag i)

/-- The Frobenius criterion `isFrobenius_of_partner` for a tensor `numbered E T'` read through a
numbering `E : Fin d ≃ ι` of the basis by an index type `ι`, with the linear form and the partners
given on `ι`. -/
theorem isFrobenius_of_partner_numbered {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (E : Fin d ≃ ι) (T' : ι → ι → ι → K) (c : ι → K) (p : ι → ι)
    (hdiag : ∀ i, ∑ k, c k * T' i (p i) k ≠ 0)
    (hoff : ∀ i i', i' ≠ i → ∑ k, c k * T' i' (p i) k = 0) :
    IsFrobenius K (StructAlg K (numbered E T')) := by
  refine isFrobenius_of_partner (c ∘ E) (E.symm ∘ p ∘ E) (fun i => ?_) (fun i i' hi' => ?_)
  · simp only [numbered, Function.comp_apply, Equiv.apply_symm_apply]
    rw [E.sum_comp (fun k => c k * T' (E i) (p (E i)) k)]
    exact hdiag (E i)
  · simp only [numbered, Function.comp_apply, Equiv.apply_symm_apply]
    rw [E.sum_comp (fun k => c k * T' (E i') (p (E i)) k)]
    exact hoff (E i) (E i') (fun h => hi' (E.injective h))

/-- For a partial product `P` with coefficients `c`, when `ij = k` holds exactly for `k = k₀`,
`∑ k, a k * (relTensor P c) i j k = a k₀ * c i j`. -/
theorem sum_mul_relTensor_of_unique {ι : Type*} [Fintype ι] (P : ι → ι → ι → Prop)
    [∀ i j k, Decidable (P i j k)] (c : ι → ι → R) (a : ι → R) (i j k₀ : ι)
    (hP : ∀ k, P i j k ↔ k = k₀) : ∑ k, a k * relTensor P c i j k = a k₀ * c i j := by
  rw [sum_eq_single k₀ (fun k _ hk => by rw [relTensor, ite_eq_right (fun h => hk ((hP k).1 h)),
    mul_zero]) (fun h => absurd (mem_univ k₀) h), relTensor, ite_eq_left ((hP k₀).2 rfl)]

/-- For a partial product `P` with coefficients `c`, `∑ k, a k * (relTensor P c) i j k = 0` when
`a k = 0` for every product `ij = k`. -/
theorem sum_mul_relTensor_eq_zero {ι : Type*} [Fintype ι] (P : ι → ι → ι → Prop)
    [∀ i j k, Decidable (P i j k)] (c : ι → ι → R) (a : ι → R) (i j : ι)
    (h : ∀ k, P i j k → a k = 0) : ∑ k, a k * relTensor P c i j k = 0 :=
  sum_eq_zero fun k _ => by
    by_cases hk : P i j k
    · rw [h k hk, zero_mul]
    · rw [relTensor, ite_eq_right hk, mul_zero]

/-! ### Commutativity -/

/-- `StructAlg R T` is not commutative when `T i j k ≠ T j i k` for some `i`, `j`, and `k`. -/
theorem not_isCommutative_of_tensor {i j k : Fin d} (h : T i j k ≠ T j i k) :
    ¬IsCommutative (StructAlg R T) :=
  fun hc => h (StructAlg.isCommutative_iff_tensor.1 hc i j k)

/-- The algebra of a partial product `P` on an index type `ι`, numbered by `E : Fin d ≃ ι`, with all
coefficients `1`, is commutative when `P` is symmetric in its first two arguments. -/
theorem isCommutative_relTensor {ι : Type*} [Fintype ι] (E : Fin d ≃ ι) (P : ι → ι → ι → Prop)
    [∀ i j k, Decidable (P i j k)] (hP : ∀ i j k, P i j k ↔ P j i k) :
    IsCommutative (StructAlg R (numbered E (relTensor P fun _ _ => (1 : R)))) :=
  StructAlg.isCommutative_iff_tensor.2 fun a b c => by
    simp only [numbered, relTensor, hP (E a) (E b) (E c)]

/-- Over a nonzero commutative ring, the algebra of a partial product `P` on an index type `ι`,
numbered by `E : Fin d ≃ ι`, with all coefficients `1`, is not commutative when `P i j k` holds
and `P j i k` does not. -/
theorem not_isCommutative_relTensor [Nontrivial R] {ι : Type*} [Fintype ι] (E : Fin d ≃ ι)
    (P : ι → ι → ι → Prop) [∀ i j k, Decidable (P i j k)] {i j k : ι} (h1 : P i j k)
    (h2 : ¬P j i k) : ¬IsCommutative (StructAlg R (numbered E (relTensor P fun _ _ => (1 : R)))) :=
  not_isCommutative_of_tensor (i := E.symm i) (j := E.symm j) (k := E.symm k) (by
    simp only [numbered, relTensor, Equiv.apply_symm_apply, h1, h2, ite_true, ite_false]
    exact one_ne_zero)

/-! ### Associativity of sparse tables, checked by evaluation

A sparse table lists, for each pair `(i, j)` of basis indices, the terms `(k, c, e)` of the product
`e_i e_j`: an index `k`, an integer coefficient `c`, and a key `e` standing for a monomial `ev e`
in some parameters, such as `α_1^{e_1} α_2^{e_2}`, the term contributing `c ev(e)` to the
coefficient of `e_k`. The products `(e_i e_j) e_k` and `e_i (e_j e_k)` are then lists of terms
computed from the table, and associativity at `(i, j, k)` follows when, in the difference of the two
lists, the coefficients of the terms with each index and key add up to `0`, which `sparseCheck`
decides. -/

section Sparse

variable {κ : Type*} [DecidableEq κ]

/-- The coefficient of `e_l` in the element given by a list of terms `(k, c, e)`:
`∑_{k = l} c ev(e)`. -/
def sparseVal (ev : κ → R) (L : List (ℕ × ℤ × κ)) (l : ℕ) : R :=
  ((L.filter fun t => t.1 = l).map fun t => (t.2.1 : R) * ev t.2.2).sum

/-- The terms of the product of the element with terms `L` and the basis element `e_k`, where the
products of the basis elements are `S`: each term `(m, c, e)` of `L` and each term `(l, c', e')`
of `S m k` give the term `(l, c c', e e')`, with the product of keys `mulK`. -/
def sparseMul (mulK : κ → κ → κ) (L : List (ℕ × ℤ × κ)) (S : ℕ → List (ℕ × ℤ × κ)) :
    List (ℕ × ℤ × κ) :=
  L.flatMap fun t => (S t.1).map fun u => (u.1, t.2.1 * u.2.1, mulK t.2.2 u.2.2)

/-- The associativity check of a sparse table `S` at the indices `(i, j, k)`: in the list of the
terms of `(e_i e_j) e_k` followed by the negated terms of `e_i (e_j e_k)`, the coefficients of the
terms with the index and key of each term add up to `0`. -/
def sparseCheck (mulK : κ → κ → κ) (S : ℕ → ℕ → List (ℕ × ℤ × κ)) (i j k : ℕ) : Bool :=
  let C := sparseMul mulK (S i j) (fun m => S m k) ++
    (sparseMul mulK (S j k) (fun m => S i m)).map fun t => (t.1, -t.2.1, t.2.2)
  C.all fun p => ((C.filter fun q => q.1 = p.1 ∧ q.2.2 = p.2.2).map fun q => q.2.1).sum == 0

omit [DecidableEq κ] in
/-- A sum over a list splits into the sums over the elements that satisfy a predicate and those
that do not. -/
theorem list_sum_filter_add {α : Type*} (L : List α) (P : α → Prop) [DecidablePred P]
    (f : α → R) : (L.map f).sum = ((L.filter P).map f).sum + ((L.filter fun a => ¬P a).map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases ha : P a
    · simp [ha, ih, add_assoc]
    · simp [ha, ih]
      ring

omit [DecidableEq κ] in
/-- The sum of the negatives is the negative of the sum. -/
theorem list_sum_map_neg {α : Type*} (L : List α) (f : α → R) :
    (L.map fun a => -f a).sum = -(L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, add_comm]

omit [DecidableEq κ] in
/-- When the coefficients `c(a)` of the elements of each class of a list `C` (the elements with a
given key) add up to `0`, the sum `∑_{a ∈ C} c(a) w(key a)` vanishes. -/
theorem list_sum_eq_zero_of_classes {α K : Type*} [DecidableEq K] (key : α → K) (coef : α → ℤ)
    (w : K → R) (C : List α)
    (H : ∀ p ∈ C, ((C.filter fun q => key q = key p).map coef).sum = 0) :
    (C.map fun a => (coef a : R) * w (key a)).sum = 0 := by
  induction hC : C.length using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    match C, hC with
    | [], _ => simp
    | p :: C', hC =>
      rw [list_sum_filter_add _ (fun q => key q = key p)]
      have hA : (((p :: C').filter fun q => key q = key p).map fun a => (coef a : R) * w (key a)).sum
          = 0 := by
        have h1 : (((p :: C').filter fun q => key q = key p).map fun a => (coef a : R) * w (key a))
            = ((p :: C').filter fun q => key q = key p).map fun a => (coef a : R) * w (key p) :=
          List.map_congr_left fun a ha => by rw [(List.of_mem_filter ha : _ = true) |> of_decide_eq_true]
        rw [h1, List.sum_map_mul_right,
          show (((p :: C').filter fun q => key q = key p).map fun a => ((coef a : ℤ) : R)) =
            (((p :: C').filter fun q => key q = key p).map coef).map (Int.cast) from
            (List.map_map ..).symm, ← Int.cast_list_sum, H p List.mem_cons_self, Int.cast_zero,
          zero_mul]
      rw [hA, zero_add]
      refine ih _ ?_ _ ?_ rfl
      · rw [← hC]
        refine lt_of_lt_of_le (List.length_filter_lt_length_iff_exists.2 ⟨p, List.mem_cons_self,
          by simp⟩) le_rfl
      · intro q hq
        have hqp : key q ≠ key p := by simpa using (List.of_mem_filter hq)
        have hq' : q ∈ p :: C' := List.mem_of_mem_filter hq
        rw [List.filter_filter, ← H q hq']
        congr 2
        refine List.filter_congr fun r _ => ?_
        by_cases hr : key r = key q
        · simp [hr, hqp]
        · simp [hr]

/-- A sum over the basis indices `m < d` of the sums over the terms of `L` with index `m` is the
sum over all terms, when every term has an index below `d`. -/
theorem sum_fiberwise_list {d : ℕ} {β : Type*} (L : List (ℕ × β)) (hL : ∀ t ∈ L, t.1 < d)
    (f : ℕ × β → Fin d → R) :
    ∑ m : Fin d, ((L.filter fun t => t.1 = (m : ℕ)).map fun t => f t m).sum =
      (L.map fun t => if h : t.1 < d then f t ⟨t.1, h⟩ else 0).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
    have ht := hL t List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ← ih fun u hu => hL u (List.mem_cons_of_mem t hu),
      dite_eq_left ht]
    simp only [List.filter_cons]
    rw [show (∑ m : Fin d, ((if decide (t.1 = (m : ℕ)) = true then t :: L.filter fun t => t.1 = (m : ℕ)
          else L.filter fun t => t.1 = (m : ℕ)).map fun u => f u m).sum) =
        ∑ m : Fin d, ((if t.1 = (m : ℕ) then f t m else 0) +
          ((L.filter fun t => t.1 = (m : ℕ)).map fun u => f u m).sum) from
      sum_congr rfl fun m _ => by split_ifs with h1 h2 h2 <;> simp_all,
      sum_add_distrib, sum_eq_single ⟨t.1, ht⟩ (fun m _ hm => by
        rw [ite_eq_right]; intro h; exact hm (Fin.ext h.symm)) (fun h => absurd (mem_univ _) h),
      ite_eq_left rfl]

omit [DecidableEq κ] in
/-- The coefficients of the product of the element with terms `L` and the basis element `e_k`:
`sparseVal (sparseMul L S) l = ∑_{(m, c, e) ∈ L} c ev(e) sparseVal (S m) l`. -/
theorem sparseVal_sparseMul (ev : κ → R) (mulK : κ → κ → κ)
    (hev : ∀ a b, ev (mulK a b) = ev a * ev b) (L : List (ℕ × ℤ × κ))
    (S : ℕ → List (ℕ × ℤ × κ)) (l : ℕ) :
    sparseVal ev (sparseMul mulK L S) l =
      (L.map fun t => (t.2.1 : R) * ev t.2.2 * sparseVal ev (S t.1) l).sum := by
  induction L with
  | nil => simp [sparseVal, sparseMul]
  | cons t L ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [sparseVal, sparseMul, List.flatMap_cons, List.filter_append, List.map_append,
      List.sum_append]
    congr 1
    rw [List.filter_map, List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun u _ => ?_
    simp only [Function.comp_apply, hev, Int.cast_mul]
    ring

/-- A sparse table `S` that gives the structure constants `T i j k = sparseVal ev (S i j) k`, with
indices below `d` and a multiplicative evaluation `ev` of the keys, satisfies the associativity
equations at `(i, j, k)` when `sparseCheck` holds there. -/
theorem assoc_of_sparseCheck {d : ℕ} (T : Fin d → Fin d → Fin d → R) (ev : κ → R)
    (mulK : κ → κ → κ) (hev : ∀ a b, ev (mulK a b) = ev a * ev b) (S : ℕ → ℕ → List (ℕ × ℤ × κ))
    (hT : ∀ i j k : Fin d, T i j k = sparseVal ev (S i j) k)
    (hS : ∀ i j : Fin d, ∀ t ∈ S i j, t.1 < d) (i j k : Fin d)
    (hc : sparseCheck mulK S i j k = true) (l : Fin d) :
    ∑ m, T i j m * T m k l = ∑ m, T j k m * T i m l := by
  -- both sides as sums over the terms of `(e_i e_j) e_k` and `e_i (e_j e_k)`
  have side : ∀ (a b : Fin d) (U : ℕ → List (ℕ × ℤ × κ)) (V : Fin d → R),
      (∀ m : Fin d, V m = sparseVal ev (U m) l) →
      ∑ m, T a b m * V m = sparseVal ev (sparseMul mulK (S a b) U) l := by
    intro a b U V hV
    rw [sparseVal_sparseMul ev mulK hev]
    simp only [hT, sparseVal, ← List.sum_map_mul_right]
    rw [sum_fiberwise_list (S a b) (hS a b) fun t m => (t.2.1 : R) * ev t.2.2 * V m]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    rw [dite_eq_left (hS a b t ht), hV]
    rfl
  rw [side i j (fun m => S m k) (fun m => T m k l) (fun m => hT m k l),
    show ∑ m, T j k m * T i m l = ∑ m, T j k m * (fun m => T i m l) m from rfl,
    side j k (fun m => S i m) (fun m => T i m l) (fun m => hT i m l), ← sub_eq_zero]
  -- the difference vanishes class by class
  simp only [sparseCheck, List.all_eq_true, beq_iff_eq] at hc
  set C := sparseMul mulK (S i j) (fun m => S m k) ++
    (sparseMul mulK (S j k) (fun m => S i m)).map fun t => (t.1, -t.2.1, t.2.2) with hCdef
  have hdiff : sparseVal ev (sparseMul mulK (S i j) (fun m => S m k)) l -
      sparseVal ev (sparseMul mulK (S j k) (fun m => S i m)) l = sparseVal ev C l := by
    simp only [hCdef, sparseVal, List.filter_append, List.map_append, List.sum_append,
      List.filter_map, List.map_map]
    rw [sub_eq_add_neg, ← list_sum_map_neg]
    congr 2
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, Int.cast_neg, neg_mul]
  rw [hdiff, sparseVal]
  refine list_sum_eq_zero_of_classes (fun q : ℕ × ℤ × κ => (q.1, q.2.2))
    (fun q : ℕ × ℤ × κ => q.2.1) (fun e => ev e.2) _ fun p hp => ?_
  have hp' := List.mem_of_mem_filter hp
  have hpl : p.1 = l := by simpa using List.of_mem_filter hp
  rw [List.filter_filter, ← hc p hp']
  congr 2
  refine List.filter_congr fun (q : ℕ × ℤ × κ) _ => ?_
  by_cases h1 : q.1 = p.1 <;> by_cases h2 : q.2.2 = p.2.2 <;> simp [h1, h2, hpl]

end Sparse

/-! ### Associativity from generators -/

/-- Over a field `K`, `StructAlg K T` is associative when the basis elements `e_g` of a set `G`
associate on the right with all pairs of basis elements, `(e_i e_j) e_g = e_i (e_j e_g)`, and every
other basis element `e_k` is reached from earlier ones: some `i, j < k` have `T i j k ≠ 0` and
`T i j l = 0` for all `l > k`. The elements `z` with `(xy)z = x(yz)` for all `x, y` form a subspace
closed under the product, which then contains every basis element by induction on `k`. -/
theorem isAssociative_of_generators {K : Type*} [Field K] {T : Tensor d d d K} (G : Fin d → Prop)
    (hG : ∀ g, G g → ∀ i j : Fin d, (StructAlg.basis i * StructAlg.basis j * StructAlg.basis g :
      StructAlg K T) = StructAlg.basis i * (StructAlg.basis j * StructAlg.basis g))
    (hW : ∀ k, ¬G k → ∃ i j, i < k ∧ j < k ∧ T i j k ≠ 0 ∧ ∀ l, l ≠ k → T i j l ≠ 0 → l < k) :
    IsAssociative (StructAlg K T) := by
  let b : Module.Basis (Fin d) K (StructAlg K T) := StructAlg.basis
  -- the elements that associate on the right with every pair
  let S : Submodule K (StructAlg K T) :=
    { carrier := {z | ∀ x y : StructAlg K T, x * y * z = x * (y * z)}
      add_mem' := fun {z w} hz hw x y => by
        rw [mul_add, mul_add, mul_add, hz x y, hw x y]
      zero_mem' := fun x y => by simp only [mul_zero]
      smul_mem' := fun c z hz x y => by
        rw [mul_smul_comm, mul_smul_comm, mul_smul_comm, hz x y] }
  have hS : ∀ z, z ∈ S ↔ ∀ x y : StructAlg K T, x * y * z = x * (y * z) := fun _ => Iff.rfl
  have hmul : ∀ z w, z ∈ S → w ∈ S → z * w ∈ S := by
    intro z w hz hw x y
    rw [← (hS w).1 hw (x * y) z, (hS z).1 hz x y, (hS w).1 hw x (y * z), (hS w).1 hw y z]
  have hbasisG : ∀ g, G g → b g ∈ S := by
    intro g hg x y
    have h : ∀ i j, b i * b j * b g = b i * (b j * b g) := hG g hg
    rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, h]
  have hexp : ∀ i j : Fin d, b i * b j = ∑ l, T i j l • b l := by
    intro i j
    conv_lhs => rw [← b.sum_repr (b i * b j)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [StructAlg.basis_repr, StructAlg.basis_mul_basis_apply]
  have hall : ∀ k : Fin d, b k ∈ S := by
    intro k
    obtain ⟨n, hn⟩ := k
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hk : G ⟨n, hn⟩
      · exact hbasisG _ hk
      obtain ⟨i, j, hi, hj, hc, hl⟩ := hW ⟨n, hn⟩ hk
      have hij : b i * b j ∈ S := hmul _ _ (ih i hi i.isLt) (ih j hj j.isLt)
      have hrest : ∑ l ∈ Finset.univ.erase ⟨n, hn⟩, T i j l • b l ∈ S := by
        refine Submodule.sum_mem _ fun l hl' => ?_
        by_cases h0 : T i j l = 0
        · rw [h0, zero_smul]; exact S.zero_mem
        · exact S.smul_mem _ (ih l (hl l (Finset.ne_of_mem_erase hl') h0) l.isLt)
      have hk' : T i j ⟨n, hn⟩ • b ⟨n, hn⟩ ∈ S := by
        have h := S.sub_mem hij hrest
        rwa [hexp, ← Finset.add_sum_erase _ _ (Finset.mem_univ _), add_sub_cancel_right] at h
      have := S.smul_mem (T i j ⟨n, hn⟩)⁻¹ hk'
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  refine isAssociative_iff.2 fun x y z => ?_
  have hz : z ∈ S := by
    rw [← b.sum_repr z]
    exact Submodule.sum_mem _ fun k _ => S.smul_mem _ (hall k)
  exact (hS z).1 hz x y

end Catalogue.Properties.LocalQuiverHopf
