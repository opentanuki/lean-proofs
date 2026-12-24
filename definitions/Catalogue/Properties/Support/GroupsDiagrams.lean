import Catalogue.Properties.Transfer

/-! Helpers for the properties of the group, Hecke-type, diagram, and association scheme algebras.

* An algebra `StructAlg R T` whose structure constants are those of an algebra `A` in a basis `b`,
  `T i j k = (b.repr (b i * b j)) k`, is isomorphic to `A` by the coordinate map
  `x ↦ ∑ i, x_i b_i`, a linear equivalence that preserves products (`coordEquiv`,
  `coordEquiv_mul`).
* For structure constants that are natural numbers, `T i j k = N i j k` for `N : ℕ`-valued, the
  equations of associativity and of an identity element hold in every commutative ring once they
  hold in `ℕ` (`isAssociative_of_nat`, `isUnital_of_nat`,
  `isCommutative_of_nat`), so that for small algebras they can be checked by evaluation;
  an identity that is a sum of basis elements is handled by `isUnital_of_nat_sum`, and the
  versions `isAssociative_of_natTable`, `isUnital_of_natTable`, and `isCommutative_of_natTable`
  take the structure constants from a table checked against the definition.
* For structure constants of a multiplicative basis with weights,
  `e_a e_b = w(a, b) e_{P(a, b)}`, as for the diagram algebras with `w(a, b) = δ^κ(a, b)`,
  associativity, an identity, and noncommutativity follow from equations between the tables `P`
  and `w` (`isAssociative_of_table`, `isUnital_of_table`,
  `not_isCommutative_of_table`), which for small algebras can be checked by evaluation. -/

namespace Catalogue.Properties.GroupsDiagrams

open OpenTanuki Properties Module StructAlg

variable {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}

section Coord

variable {A : Type*} [NonUnitalNonAssocRing A] [Module R A]

/-- For a basis `b` of an algebra `A`, the coordinate map `x ↦ ∑ i, x_i b_i` from `StructAlg R T`
to `A`, a linear equivalence. -/
noncomputable def coordEquiv (b : Basis (Fin d) R A) : StructAlg R T ≃ₗ[R] A :=
  equivFun.trans b.equivFun.symm

/-- The coordinate map sends `x` to `∑ i, x_i b_i`. -/
theorem coordEquiv_apply (b : Basis (Fin d) R A) (x : StructAlg R T) :
    coordEquiv b x = ∑ i, x i • b i :=
  b.equivFun_symm_apply (x : Fin d → R)

/-- For a basis `b` of an algebra `A` in which the structure constants of `A` are `T`, that is,
`b_i b_j = ∑ k, T i j k b_k`, the coordinate map `StructAlg R T → A` preserves products. -/
theorem coordEquiv_mul [IsScalarTower R A A] [SMulCommClass R A A] (b : Basis (Fin d) R A) (hT : ∀ i j k, T i j k = b.repr (b i * b j) k)
    (x y : StructAlg R T) : coordEquiv b (x * y) = coordEquiv b x * coordEquiv b y := by
  have hb : ∀ i j, b i * b j = ∑ k, T i j k • b k := fun i j => by
    conv_lhs => rw [← b.sum_equivFun (b i * b j)]
    exact Finset.sum_congr rfl fun k _ => by rw [Basis.equivFun_apply, hT]
  rw [coordEquiv_apply, coordEquiv_apply, coordEquiv_apply, Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_smul_comm, hb, Finset.smul_sum, smul_smul, StructAlg.mul_apply,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  ring

end Coord

/-! ### Structure constants that are natural numbers -/

/-- If the structure constants of `StructAlg R T` are natural numbers, `T i j k = N i j k`, and the
associativity equations `∑ m, N i j m N m k l = ∑ m, N j k m N i m l` hold in `ℕ`, then
`StructAlg R T` is associative. -/
theorem isAssociative_of_nat (N : Fin d → Fin d → Fin d → ℕ) (hT : ∀ i j k, T i j k = N i j k)
    (h : ∀ i j k l, ∑ m, N i j m * N m k l = ∑ m, N j k m * N i m l) :
    IsAssociative (StructAlg R T) :=
  isAssociative_iff_tensor.2 fun i j k l => by
    have e := congrArg (Nat.cast : ℕ → R) (h i j k l)
    push_cast at e
    simpa only [hT] using e

/-- If the structure constants of `StructAlg R T` are natural numbers, `T i j k = N i j k`, and the
row and the column of `N` at `i₀` are identity matrices, then `e_{i₀}` is an identity and
`StructAlg R T` is unital. -/
theorem isUnital_of_nat (N : Fin d → Fin d → Fin d → ℕ) (hT : ∀ i j k, T i j k = N i j k)
    (i₀ : Fin d) (hl : ∀ j k, N i₀ j k = if j = k then 1 else 0)
    (hr : ∀ i k, N i i₀ k = if i = k then 1 else 0) : Properties.IsUnital (StructAlg R T) :=
  isUnital_of_tensor i₀ (fun j k => by rw [hT, hl]; split_ifs <;> simp)
    (fun i k => by rw [hT, hr]; split_ifs <;> simp)

/-- If the structure constants of `StructAlg R T` are natural numbers, `T i j k = N i j k`, and
`N i j k = N j i k`, then `StructAlg R T` is commutative. -/
theorem isCommutative_of_nat (N : Fin d → Fin d → Fin d → ℕ) (hT : ∀ i j k, T i j k = N i j k)
    (h : ∀ i j k, N i j k = N j i k) : IsCommutative (StructAlg R T) :=
  isCommutative_iff_tensor.2 fun i j k => by rw [hT, hT, h]

/-- The coordinates of a finite sum are the sums of the coordinates. -/
theorem finset_sum_apply {ι : Type*} (S : Finset ι) (f : ι → StructAlg R T) (k : Fin d) :
    (∑ i ∈ S, f i) k = ∑ i ∈ S, f i k := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, StructAlg.zero_apply]
  | insert a S ha ih => rw [Finset.sum_insert ha, StructAlg.add_apply, ih, Finset.sum_insert ha]

/-- If the structure constants of `StructAlg R T` are natural numbers, `T i j k = N i j k`, and the
element `u := ∑ i ∈ S, e_i` satisfies `∑ i ∈ S, N i j k = δ_{jk}` and `∑ i ∈ S, N j i k = δ_{jk}`,
then `u` is an identity and `StructAlg R T` is unital. -/
theorem isUnital_of_nat_sum (N : Fin d → Fin d → Fin d → ℕ) (hT : ∀ i j k, T i j k = N i j k)
    (S : Finset (Fin d)) (hl : ∀ j k, ∑ i ∈ S, N i j k = if j = k then 1 else 0)
    (hr : ∀ j k, ∑ i ∈ S, N j i k = if j = k then 1 else 0) :
    Properties.IsUnital (StructAlg R T) := by
  refine ⟨⟨∑ i ∈ S, basis i, fun x => ⟨StructAlg.ext fun k => ?_, StructAlg.ext fun k => ?_⟩⟩⟩
  · rw [Finset.sum_mul, finset_sum_apply]
    have hbx : ∀ i, ((basis i : StructAlg R T) * x) k = ∑ j, T i j k * x j := fun i => by
      rw [StructAlg.mul_apply, Finset.sum_eq_single i (fun a _ ha => by simp [StructAlg.basis_apply, Ne.symm ha])
        (by simp)]
      simp [StructAlg.basis_apply]
    simp only [hbx, hT]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    have : ∀ j, (∑ i ∈ S, (N i j k : R)) = if j = k then 1 else 0 := fun j => by
      rw [← Nat.cast_sum, hl]; split_ifs <;> simp
    simp only [this, ite_mul, one_mul, zero_mul]
    exact Fintype.sum_ite_eq' k fun j => x j
  · rw [Finset.mul_sum, finset_sum_apply]
    have hxb : ∀ i, (x * (basis i : StructAlg R T)) k = ∑ j, T j i k * x j := fun i => by
      rw [StructAlg.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [StructAlg.basis_apply, Ne.symm hb]) (by simp)]
      simp [StructAlg.basis_apply]
    simp only [hxb, hT]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    have : ∀ j, (∑ i ∈ S, (N j i k : R)) = if j = k then 1 else 0 := fun j => by
      rw [← Nat.cast_sum, hr]; split_ifs <;> simp
    simp only [this, ite_mul, one_mul, zero_mul]
    exact Fintype.sum_ite_eq' k fun j => x j

/-- A sum over `Fin N` of a function of the index is the sum of the list of its values at
`0, …, N - 1`. -/
theorem sum_fin_eq_list_sum {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∀ N : ℕ, ∑ m : Fin N, g m = ((List.range N).map g).sum
  | 0 => by rw [Finset.univ_eq_empty, Finset.sum_empty, List.range_zero, List.map_nil, List.sum_nil]
  | N + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_fin_eq_list_sum g N, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]

/-- If the structure constants of `StructAlg R T` are the natural numbers `f a b c`, given by a
function `f` on indices, and `f a b c = t a b c` for a table `t` whose associativity equations
`∑ m, t i j m t m k l = ∑ m, t j k m t i m l` hold, then `StructAlg R T` is associative. -/
theorem isAssociative_of_natTable {N : ℕ} {T : Tensor N N N R} (f t : ℕ → ℕ → ℕ → ℕ)
    (hT : ∀ a b c : Fin N, T a b c = f a b c)
    (hft : ∀ a < N, ∀ b < N, ∀ c < N, f a b c = t a b c)
    (h : ∀ i < N, ∀ j < N, ∀ k < N, ∀ l < N,
      ((List.range N).map fun m => t i j m * t m k l).sum =
        ((List.range N).map fun m => t j k m * t i m l).sum) :
    IsAssociative (StructAlg R T) :=
  isAssociative_of_nat (fun a b c => f a b c) hT fun i j k l => by
    have e1 : ∑ m : Fin N, f i j m * f m k l = ((List.range N).map fun m => t i j m * t m k l).sum := by
      rw [sum_fin_eq_list_sum (fun m => f i j m * f m k l)]
      congr 1
      refine List.map_congr_left fun m hm => ?_
      have hm := List.mem_range.1 hm
      rw [hft i i.2 j j.2 m hm, hft m hm k k.2 l l.2]
    have e2 : ∑ m : Fin N, f j k m * f i m l = ((List.range N).map fun m => t j k m * t i m l).sum := by
      rw [sum_fin_eq_list_sum (fun m => f j k m * f i m l)]
      congr 1
      refine List.map_congr_left fun m hm => ?_
      have hm := List.mem_range.1 hm
      rw [hft j j.2 k k.2 m hm, hft i i.2 m hm l l.2]
    rw [e1, e2]
    exact h i i.2 j j.2 k k.2 l l.2

/-- If the structure constants of `StructAlg R T` are the natural numbers `f a b c`, `f a b c =
t a b c` for a table `t`, and for a set of indices given by a test `p` the element `∑_{p(i)} e_i`
satisfies `∑_{p(i)} t i j k = δ_{jk}` and `∑_{p(i)} t j i k = δ_{jk}`, then that element is an
identity and `StructAlg R T` is unital. -/
theorem isUnital_of_natTable {N : ℕ} {T : Tensor N N N R} (f t : ℕ → ℕ → ℕ → ℕ)
    (hT : ∀ a b c : Fin N, T a b c = f a b c)
    (hft : ∀ a < N, ∀ b < N, ∀ c < N, f a b c = t a b c) (p : ℕ → Bool)
    (hl : ∀ j < N, ∀ k < N,
      ((List.range N).map fun i => if p i then t i j k else 0).sum = if j = k then 1 else 0)
    (hr : ∀ j < N, ∀ k < N,
      ((List.range N).map fun i => if p i then t j i k else 0).sum = if j = k then 1 else 0) :
    Properties.IsUnital (StructAlg R T) := by
  refine isUnital_of_nat_sum (fun a b c => f a b c) hT (Finset.univ.filter fun i : Fin N => p i)
    (fun j k => ?_) (fun j k => ?_)
  · rw [Finset.sum_filter, sum_fin_eq_list_sum (fun i => if p i = true then f i j k else 0),
      show (if j = k then 1 else 0) = (if (j : ℕ) = k then 1 else 0) from
        if_congr Fin.ext_iff rfl rfl, ← hl j j.2 k k.2]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [hft i (List.mem_range.1 hi) j j.2 k k.2]
  · rw [Finset.sum_filter, sum_fin_eq_list_sum (fun i => if p i = true then f j i k else 0),
      show (if j = k then 1 else 0) = (if (j : ℕ) = k then 1 else 0) from
        if_congr Fin.ext_iff rfl rfl, ← hr j j.2 k k.2]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [hft j j.2 i (List.mem_range.1 hi) k k.2]

/-- If the structure constants of `StructAlg R T` are the natural numbers `f a b c`, `f a b c =
t a b c` for a table `t`, and `t a b c = t b a c` for all indices, then `StructAlg R T` is
commutative. -/
theorem isCommutative_of_natTable {N : ℕ} {T : Tensor N N N R} (f t : ℕ → ℕ → ℕ → ℕ)
    (hT : ∀ a b c : Fin N, T a b c = f a b c)
    (hft : ∀ a < N, ∀ b < N, ∀ c < N, f a b c = t a b c)
    (h : ∀ a < N, ∀ b < N, ∀ c < N, t a b c = t b a c) : IsCommutative (StructAlg R T) :=
  isCommutative_of_nat (fun a b c => f a b c) hT fun a b c => by
    rw [hft a a.2 b b.2 c c.2, hft b b.2 a a.2 c c.2, h a a.2 b b.2 c c.2]

/-! ### Multiplicative bases with weights -/

section Table

variable {F : Type*} [Field F] {N : ℕ} {T : Tensor N N N F}

/-- If `e_a e_b = w(a, b) e_{P(a, b)}` for tables `P` and `w` on the indices `0, …, N - 1`, with
`P(P(a, b), c) = P(a, P(b, c))` and `w(a, b) w(P(a, b), c) = w(b, c) w(a, P(b, c))`, then
`StructAlg F T` is associative. -/
theorem isAssociative_of_table (w : ℕ → ℕ → F) (P : ℕ → ℕ → ℕ)
    (hT : ∀ a b c : Fin N, T a b c = if P a b = c then w a b else 0)
    (hP : ∀ a b : Fin N, P a b < N)
    (h : ∀ a b c : Fin N, P (P a b) c = P a (P b c) ∧
      w a b * w (P a b) c = w b c * w a (P b c)) :
    IsAssociative (StructAlg F T) := by
  refine isAssociative_iff_tensor.2 fun i j k l => ?_
  rw [Finset.sum_eq_single ⟨P i j, hP i j⟩
      (fun m _ hm => by
        rw [hT i j m, ite_eq_right (fun h' : P i j = m => hm (Fin.ext h'.symm)), zero_mul])
      (by simp),
    Finset.sum_eq_single ⟨P j k, hP j k⟩
      (fun m _ hm => by
        rw [hT j k m, ite_eq_right (fun h' : P j k = m => hm (Fin.ext h'.symm)), zero_mul])
      (by simp)]
  rw [hT, hT, hT, hT]
  simp only [ite_true]
  obtain ⟨h1, h2⟩ := h i j k
  rw [h1]
  split_ifs
  · rw [h2]
  · rw [mul_zero, mul_zero]

/-- If `e_a e_b = w(a, b) e_{P(a, b)}` for tables `P` and `w` on the indices `0, …, N - 1`, and
`P(i₀, a) = P(a, i₀) = a` and `w(i₀, a) = w(a, i₀) = 1` for every `a`, then `e_{i₀}` is an identity
and `StructAlg F T` is unital. -/
theorem isUnital_of_table (w : ℕ → ℕ → F) (P : ℕ → ℕ → ℕ)
    (hT : ∀ a b c : Fin N, T a b c = if P a b = c then w a b else 0) (i₀ : Fin N)
    (h : ∀ a : Fin N, P i₀ a = a ∧ P a i₀ = a ∧ w i₀ a = 1 ∧ w a i₀ = 1) :
    Properties.IsUnital (StructAlg F T) :=
  isUnital_of_tensor i₀ (fun j k => by
      rw [hT, (h j).1, (h j).2.2.1]
      exact if_congr Fin.val_inj rfl rfl)
    (fun i k => by
      rw [hT, (h i).2.1, (h i).2.2.2]
      exact if_congr Fin.val_inj rfl rfl)

/-- If `e_a e_b = w(a, b) e_{P(a, b)}` for tables `P` and `w` on the indices `0, …, N - 1`, and for
some `a` and `b`, `P(a, b) ≠ P(b, a)` and `w(a, b) ≠ 0`, then `StructAlg F T` is not
commutative. -/
theorem not_isCommutative_of_table (w : ℕ → ℕ → F) (P : ℕ → ℕ → ℕ)
    (hT : ∀ a b c : Fin N, T a b c = if P a b = c then w a b else 0)
    (hP : ∀ a b : Fin N, P a b < N) (a b : Fin N) (hab : P a b ≠ P b a) (hw : w a b ≠ 0) :
    ¬IsCommutative (StructAlg F T) := by
  rw [isCommutative_iff_tensor]
  intro hc
  have := hc a b ⟨P a b, hP a b⟩
  rw [hT, hT, ite_eq_left rfl, ite_eq_right (fun h' => hab h'.symm)] at this
  exact hw this

/-- If `e_a e_b = w(a, b) e_{P(a, b)}` for tables `P` and `w` on the indices `0, …, N - 1`, with
`P(a, b) = P(b, a)` and `w(a, b) = w(b, a)` for all `a` and `b`, then `StructAlg F T` is
commutative. -/
theorem isCommutative_of_table (w : ℕ → ℕ → F) (P : ℕ → ℕ → ℕ)
    (hT : ∀ a b c : Fin N, T a b c = if P a b = c then w a b else 0)
    (h : ∀ a b : Fin N, P a b = P b a ∧ w a b = w b a) : IsCommutative (StructAlg F T) :=
  isCommutative_iff_tensor.2 fun a b c => by rw [hT, hT, (h a b).1, (h a b).2]

end Table

end Catalogue.Properties.GroupsDiagrams
