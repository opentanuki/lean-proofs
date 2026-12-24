import Catalogue.Properties.Support.Nonassociative
import Catalogue.Support.JordanNonassociative

/-! Lemmas shared by the Jordan algebras of the catalogue.

* A commutative algebra with identity `e` in which the square of every element `x` is a linear
  combination `t x + s e` satisfies the Jordan identity (`isJordan_of_mul_self_eq`): both sides of
  `(xy)(xx) = x(y(xx))` become `t (xy)x + s xy`, since `(xy)x = x(yx)` in a commutative algebra.
* Matrix Jordan algebras are given by structure constants `T a b k = κ_k(c (E_a E_b + E_b E_a))`
  for matrices `E_a` and coordinate forms `κ_k` with `κ_k(E_a) = δ_ak`. When `∑ k, κ_k(M) E_k = M`
  for the matrices `M = c (E_a E_b + E_b E_a)`, the map `x ↦ ∑ a, x_a E_a` is injective
  (`embed_injective`) and carries the product to the symmetrized product,
  `f(xy) = c (f(x) f(y) + f(y) f(x))` (`embed_mul`). Such an algebra is then a Jordan algebra by
  `Nonassoc.isJordan_of_symmetrized`, it is unital when the identity matrix is an `f(e)` and
  `2c = 1` (`isUnital_of_embed`), and it is not associative when an idempotent `P = f(x)` and an
  `S = f(s) ≠ 0` with `PS + SP = S` exist and `2c = 1` (`not_isAssociative_of_embed`), since
  `(xx)s` and `x(xs)` are carried to `cS` and `c^2 S`.
* The basis of the Hermitian `n × n` matrices over an algebra `D` with units `u_0 = 1, …, u_{k-1}`
  that `hermitianBasisMatrix` lists is indexed by the diagonal positions `i < n` and the pairs
  `(t, r)` of a unit and an index of `upperPairs n`, the pairs `p < q < n` (`mem_upperPairs`,
  `nodup_upperPairs`, `length_upperPairs`, `hermEquiv`, `hermitianPosition_symm`). Its
  coordinates `hermitianCoord` are dual to it (`hermitian_dual`), every Hermitian matrix with real
  diagonal is the combination of the basis with its coordinates (`hermitian_reconstruct`), and the
  Hermitian matrices with real diagonal contain the basis and are closed under the symmetrized
  product (`isHermReal_basis`, `IsHermReal.symm_mul`). -/

namespace Catalogue.Properties.JordanAlgebras

open OpenTanuki Finset Properties

/-- Let `A` be a commutative algebra over a commutative ring `R` with identity `e`, in which the
square of every element `x` is a linear combination `t x + s e`. Then `A` has the property
`jordan`. -/
theorem isJordan_of_mul_self_eq {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (e : A) (he : ∀ x : A, e * x = x ∧ x * e = x)
    (hcomm : ∀ x y : A, x * y = y * x) (h : ∀ x : A, ∃ t s : R, x * x = t • x + s • e) :
    IsJordan A := by
  refine ⟨hcomm, fun x y => ?_⟩
  obtain ⟨t, s, hx⟩ := h x
  simp only [hx, mul_add, mul_smul_comm, (he _).2]
  rw [hcomm (x * y) x, hcomm y x]

/-! ### Symmetrized products of matrices -/

section Embedding

variable {S A : Type*} [CommRing S] [Ring A] [Module S A] [IsScalarTower S A A]
  [SMulCommClass S A A] {N : ℕ} {T : Tensor N N N S} (E : Fin N → A) (κ : Fin N → A →ₗ[S] S)
  (c : S)

/-- The element `∑ a, x_a E_a` of `A` with coordinates `x`. -/
def embed (x : StructAlg S T) : A := ∑ a, x a • E a

omit [IsScalarTower S A A] [SMulCommClass S A A] in
/-- The map `x ↦ ∑ a, x_a E_a` is injective when coordinate forms `κ_k` with `κ_k(E_a) = δ_ak`
exist. -/
theorem embed_injective (hdual : ∀ a k, κ k (E a) = if a = k then 1 else 0) :
    Function.Injective (embed (T := T) E) := by
  intro x y h
  refine StructAlg.ext fun k => ?_
  have := congrArg (κ k) h
  simp only [embed, map_sum, map_smul, hdual, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
  rwa [Fintype.sum_ite_eq' k fun j => x j, Fintype.sum_ite_eq' k fun j => y j] at this

omit [IsScalarTower S A A] [SMulCommClass S A A] in
/-- The basis element `e_a` is carried to `E_a`. -/
theorem embed_basis (a : Fin N) : embed (T := T) E (StructAlg.basis a) = E a := by
  simp only [embed, StructAlg.basis_apply, ite_smul, one_smul, zero_smul]
  exact Fintype.sum_ite_eq a E

/-- For structure constants `T a b k = κ_k(c (E_a E_b + E_b E_a))` with
`∑ k, κ_k(c (E_a E_b + E_b E_a)) E_k = c (E_a E_b + E_b E_a)`, the map `f(x) = ∑ a, x_a E_a`
carries the product to the symmetrized product, `f(xy) = c (f(x) f(y) + f(y) f(x))`. -/
theorem embed_mul (hT : ∀ a b k, T a b k = κ k (c • (E a * E b + E b * E a)))
    (hrec : ∀ a b, ∑ k, κ k (c • (E a * E b + E b * E a)) • E k = c • (E a * E b + E b * E a))
    (x y : StructAlg S T) :
    embed E (x * y) = c • (embed E x * embed E y + embed E y * embed E x) := by
  have h1 : ∀ a b, ∑ k, T a b k • E k = c • (E a * E b + E b * E a) := fun a b => by
    simp only [hT]; exact hrec a b
  calc embed E (x * y) = ∑ a, ∑ b, (x a * y b) • ∑ k, T a b k • E k := by
        simp only [embed, StructAlg.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
        ring_nf
    _ = ∑ a, ∑ b, (x a * y b) • (c • (E a * E b + E b * E a)) := by simp only [h1]
    _ = c • (embed E x * embed E y + embed E y * embed E x) := by
        have hxy : embed E x * embed E y = ∑ a, ∑ b, (x a * y b) • (E a * E b) := by
          simp only [embed, Finset.sum_mul_sum, smul_mul_smul_comm]
        have hyx : embed E y * embed E x = ∑ a, ∑ b, (x a * y b) • (E b * E a) := by
          simp only [embed, Finset.sum_mul_sum, smul_mul_smul_comm]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
        rw [hxy, hyx, ← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [smul_comm, smul_add]

end Embedding

section Consequences

variable {S A B : Type*} [CommRing S] [Ring A] [Module S A] [IsScalarTower S A A]
  [SMulCommClass S A A] [Mul B] (f : B → A) (c : S) (hf : Function.Injective f)
  (hmul : ∀ x y, f (x * y) = c • (f x * f y + f y * f x))
include hf hmul

omit [IsScalarTower S A A] [SMulCommClass S A A] in
/-- An algebra with an injective map `f` into an associative algebra with
`f(xy) = c (f(x) f(y) + f(y) f(x))` and `2c = 1` is unital when the identity is an `f(e)`. -/
theorem isUnital_of_embed (hc : (2 : S) * c = 1) (e : B) (he : f e = 1) :
    Properties.IsUnital B := by
  have key : ∀ x, c • (f x + f x) = f x := fun x => by
    rw [← two_smul S (f x), smul_smul, mul_comm, hc, one_smul]
  exact ⟨⟨e, fun x => ⟨hf (by rw [hmul, he, one_mul, mul_one, key]),
    hf (by rw [hmul, he, one_mul, mul_one, key])⟩⟩⟩

end Consequences

/-- An algebra over a field `S` with an injective map `f` into an associative algebra with
`f(xy) = c (f(x) f(y) + f(y) f(x))` and `2c = 1` is not associative when it has elements `x` and
`s` such that `P := f(x)` is idempotent, `S := f(s)` is not zero, and `PS + SP = S`: `(xx)s` and
`x(xs)` are carried to `cS` and `c^2 S`. -/
theorem not_isAssociative_of_embed {S A B : Type*} [Field S] [Ring A] [Module S A]
    [IsScalarTower S A A] [SMulCommClass S A A] [Mul B] (f : B → A) (c : S)
    (hmul : ∀ x y, f (x * y) = c • (f x * f y + f y * f x)) (hc : (2 : S) * c = 1) (x s : B)
    (hP : f x * f x = f x) (hS : f x * f s + f s * f x = f s) (hs : f s ≠ 0) :
    ¬IsAssociative B := by
  intro h
  have h1 := congrArg f ((isAssociative_iff.1 h) x x s)
  have hxx : f (x * x) = f x := by
    rw [hmul, hP, ← two_smul S (f x), smul_smul, mul_comm, hc, one_smul]
  rw [hmul, hxx, hS, hmul, hmul, smul_mul_assoc, mul_smul_comm, ← smul_add, smul_smul] at h1
  simp only [hS] at h1
  have hc0 : c ≠ 0 := fun h0 => by rw [h0, mul_zero] at hc; exact zero_ne_one hc
  have h2 : (c - c * c) • f s = 0 := by rw [sub_smul, h1, sub_self]
  have h3 : c - c * c = c * c := by linear_combination (-c) * hc
  rw [h3] at h2
  exact hs ((smul_eq_zero.1 h2).resolve_left (mul_ne_zero hc0 hc0))


/-! ### Positions in Hermitian matrices -/

/-- The pairs listed by `upperPairs n` are the pairs `i < j < n`. -/
theorem mem_upperPairs {n i j : ℕ} : (i, j) ∈ upperPairs n ↔ i < j ∧ j < n := by
  simp only [upperPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab⟩, rfl, rfl⟩
    exact ⟨hab, hb⟩
  · rintro ⟨hij, hj⟩
    exact ⟨i, by omega, j, ⟨hj, hij⟩, rfl, rfl⟩

/-- Every listed pair `(i, j)` has `i < j < n`. -/
theorem lt_of_mem_upperPairs {n : ℕ} {p : ℕ × ℕ} (h : p ∈ upperPairs n) : p.1 < p.2 ∧ p.2 < n :=
  mem_upperPairs.1 (by simpa using h)

/-- Each pair is listed once. -/
theorem nodup_upperPairs (n : ℕ) : (upperPairs n).Nodup := by
  unfold upperPairs
  refine List.nodup_flatMap.2 ⟨fun i _ => (List.nodup_range.filter _).map fun a b h => ?_, ?_⟩
  · exact (Prod.mk.inj h).2
  · refine List.pairwise_lt_range.imp fun {a b} hab => ?_
    simp only [List.disjoint_left, List.mem_map, List.mem_filter]
    rintro _ ⟨c, -, rfl⟩ ⟨d, -, h⟩
    exact absurd (Prod.mk.inj h).1 (by omega)

/-- There are `n - 1 - i` numbers `j < n` with `i < j`. -/
private theorem length_filter_lt (n i : ℕ) :
    ((List.range n).filter (fun j => decide (i < j))).length = n - 1 - i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : i < n
    · simp [h]; omega
    · simp [h]; omega

/-- There are `n(n - 1)/2` pairs `i < j < n`. -/
theorem length_upperPairs (n : ℕ) : 2 * (upperPairs n).length = n * (n - 1) := by
  induction n with
  | zero => simp [upperPairs]
  | succ n ih =>
    have : (upperPairs (n + 1)).length = (upperPairs n).length + n := by
      simp only [upperPairs, List.length_flatMap, List.length_map, length_filter_lt]
      rw [List.range_succ, List.map_append, List.sum_append]
      have h1 : (List.range n).map (fun a => n + 1 - 1 - a) =
          (List.range n).map (fun a => (n - 1 - a) + 1) :=
        List.map_congr_left fun a ha => by simp at ha; omega
      rw [h1, List.sum_map_add]
      simp
    rw [this, mul_add, ih]
    cases n with
    | zero => simp
    | succ n => simp; ring

variable (n k : ℕ)

/-- The positions of the basis of the Hermitian matrices. -/
abbrev HermPos := Fin n ⊕ (Fin k × Fin (upperPairs n).length)

/-- The row, column, and unit of a position. -/
def hermPos : HermPos n k → ℕ × ℕ × ℕ
  | .inl i => (i, i, 0)
  | .inr (t, r) => ((upperPairs n)[(r : ℕ)].1, (upperPairs n)[(r : ℕ)].2, t)

/-- The indices of the basis listed by positions. -/
def hermEquiv {N : ℕ} (hN : N = n + k * (upperPairs n).length) : Fin N ≃ HermPos n k :=
  (finCongr hN).trans (finSumFinEquiv.symm.trans
    (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm))

/-- The index of a diagonal position `i` is `i`. -/
theorem hermEquiv_symm_inl {N : ℕ} (hN : N = n + k * (upperPairs n).length) (i : Fin n) :
    (((hermEquiv n k hN).symm (.inl i) : Fin N) : ℕ) = i := by
  simp [hermEquiv]

/-- The index of an off-diagonal position `(t, r)` is `n + r + L t`, for `L` the number of
pairs. -/
theorem hermEquiv_symm_inr {N : ℕ} (hN : N = n + k * (upperPairs n).length) (t : Fin k)
    (r : Fin (upperPairs n).length) :
    (((hermEquiv n k hN).symm (.inr (t, r)) : Fin N) : ℕ) =
      n + (r + (upperPairs n).length * t) := by
  simp [hermEquiv, finProdFinEquiv]

/-- The position of the basis element with the index of `x` is `hermPos x`. -/
theorem hermitianPosition_symm {N : ℕ} (hN : N = n + k * (upperPairs n).length) (x : HermPos n k) :
    hermitianPosition n ((hermEquiv n k hN).symm x) = hermPos n k x := by
  rcases x with i | ⟨t, r⟩
  · have hi := i.2
    simp [hermEquiv, hermitianPosition, hermPos, hi]
  · have hr := r.2
    have hval : (((hermEquiv n k hN).symm (.inr (t, r)) : Fin N) : ℕ) =
        n + (r + (upperPairs n).length * t) := by
      simp [hermEquiv, finProdFinEquiv]
    unfold hermitianPosition
    rw [hval, ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, zero_add,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
    rfl


/-- Every position lies in the matrix. -/
theorem hermPos_lt (x : HermPos n k) : (hermPos n k x).1 < n ∧ (hermPos n k x).2.1 < n := by
  rcases x with i | ⟨t, r⟩
  · exact ⟨i.2, i.2⟩
  · have := lt_of_mem_upperPairs (List.getElem_mem r.2)
    exact ⟨by simp only [hermPos]; omega, this.2⟩

/-- Each pair `p < q < n` is listed at exactly one index of `upperPairs n`. -/
theorem upperPairs_index {p q : ℕ} (h : p < q) (hq : q < n) :
    ∃ r₀ : Fin (upperPairs n).length, ∀ r : Fin (upperPairs n).length,
      (upperPairs n)[(r : ℕ)] = (p, q) ↔ r = r₀ := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 (mem_upperPairs.2 ⟨h, hq⟩)
  refine ⟨⟨i, hi⟩, fun r => ⟨fun hr => Fin.ext ?_, fun hr => by rw [hr]; exact hget⟩⟩
  exact (nodup_upperPairs n).getElem_inj_iff.1 (hr.trans hget.symm)

/-- A double sum over `Fin n` that picks one entry. -/
theorem sum_sum_ite_eq {M : Type*} [AddCommMonoid M] (i j : ℕ) (hi : i < n) (hj : j < n)
    (f : Fin n → Fin n → M) :
    ∑ p : Fin n, ∑ q : Fin n, (if (p : ℕ) = i ∧ (q : ℕ) = j then f p q else 0) =
      f ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [Finset.sum_eq_single ⟨i, hi⟩ (fun b _ hb => Finset.sum_eq_zero fun c _ => by
    rw [ite_eq_right fun h => hb (Fin.ext h.1)]) (by simp)]
  rw [Finset.sum_eq_single ⟨j, hj⟩ (fun c _ hc => by rw [ite_eq_right fun h => hc (Fin.ext h.2)])
    (by simp)]
  simp

section Herm

variable {F D : Type*} [Field F] [Ring D] [Module F D] (u : ℕ → D) (conj : D → D)
  (comp : ℕ → D → F) {N : ℕ} (hN : N = n + k * (upperPairs n).length)

omit [Module F D] in
/-- The coordinate of the basis element at position `x` at position `y` is `1` for `x = y` and `0`
otherwise. -/
theorem hermitian_dual (hk : 0 < k)
    (hunit : ∀ s t, s < k → t < k → comp s (u t) = if s = t then 1 else 0)
    (hzero : ∀ t, comp t 0 = 0) (x y : HermPos n k) :
    hermitianCoord n comp ((hermEquiv n k hN).symm y) (hermitianBasisMatrix n u conj
      ((hermEquiv n k hN).symm x)) = if x = y then 1 else 0 := by
  obtain ⟨hy1, hy2⟩ := hermPos_lt n k y
  unfold hermitianCoord hermitianBasisMatrix
  simp only [hermitianPosition_symm n k hN]
  rw [sum_sum_ite_eq n _ _ hy1 hy2]
  have h00 := hunit 0 0 hk hk
  rcases x with i | ⟨t, r⟩ <;> rcases y with i' | ⟨t', r'⟩
  · split_ifs <;> simp only [hermPos, Sum.inl.injEq, Fin.ext_iff] at * <;>
      first | omega | rw [hzero] | rw [hunit 0 0 hk hk, ite_eq_left rfl]
  · have := lt_of_mem_upperPairs (List.getElem_mem r'.2)
    split_ifs <;> simp only [hermPos] at * <;> first | omega | rw [hzero]
  · have := lt_of_mem_upperPairs (List.getElem_mem r.2)
    split_ifs <;> simp only [hermPos] at * <;> first | omega | rw [hzero]
  · have h1 := lt_of_mem_upperPairs (List.getElem_mem r.2)
    have h2 := lt_of_mem_upperPairs (List.getElem_mem r'.2)
    have hinj : ((upperPairs n)[(r' : ℕ)].1 = (upperPairs n)[(r : ℕ)].1 ∧
        (upperPairs n)[(r' : ℕ)].2 = (upperPairs n)[(r : ℕ)].2) → (r' : ℕ) = r :=
      fun e => (nodup_upperPairs n).getElem_inj_iff.1 (Prod.ext e.1 e.2)
    split_ifs with c1 c2 c3 c4 c5 <;>
      simp only [hermPos, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at *
    · rw [hunit _ _ t'.2 t.2, ite_eq_left c2.1.symm]
    · rw [hunit _ _ t'.2 t.2, ite_eq_right fun e => c2 ⟨e.symm, (hinj c1).symm⟩]
    · omega
    · omega
    · have hrr : r = r' := Fin.ext c5.2
      subst hrr
      exact absurd ⟨rfl, rfl⟩ c1
    · rw [hzero]

omit [Ring D] [Module F D] in
/-- The coordinate at a diagonal position `i` is the component `0` of the entry `M_ii`. -/
theorem hermitianCoord_inl (i : Fin n) (M : Matrix (Fin n) (Fin n) D) :
    hermitianCoord n comp ((hermEquiv n k hN).symm (.inl i)) M = comp 0 (M i i) := by
  unfold hermitianCoord
  simp only [hermitianPosition_symm n k hN, hermPos]
  exact sum_sum_ite_eq n _ _ i.2 i.2 _

omit [Ring D] [Module F D] in
/-- The coordinate at an off-diagonal position `(t, r)` is the component `t` of the entry at the
pair `r`. -/
theorem hermitianCoord_inr (t : Fin k) (r : Fin (upperPairs n).length)
    (M : Matrix (Fin n) (Fin n) D) :
    hermitianCoord n comp ((hermEquiv n k hN).symm (.inr (t, r))) M =
      comp t (M ⟨(upperPairs n)[(r : ℕ)].1, (hermPos_lt n k (.inr (t, r))).1⟩
        ⟨(upperPairs n)[(r : ℕ)].2, (hermPos_lt n k (.inr (t, r))).2⟩) := by
  unfold hermitianCoord
  simp only [hermitianPosition_symm n k hN, hermPos]
  exact sum_sum_ite_eq n _ _ _ _ _

omit [Module F D] in
/-- The entries of the basis element at a diagonal position `i`. -/
theorem hermitianBasisMatrix_inl (i : Fin n) (p q : Fin n) :
    hermitianBasisMatrix n u conj ((hermEquiv n k hN).symm (.inl i)) p q =
      if (p : ℕ) = i ∧ (q : ℕ) = i then u 0
      else if (q : ℕ) = i ∧ (p : ℕ) = i then conj (u 0) else 0 := by
  simp only [hermitianBasisMatrix, hermitianPosition_symm n k hN, hermPos]

omit [Module F D] in
/-- The entries of the basis element at an off-diagonal position `(t, r)`. -/
theorem hermitianBasisMatrix_inr (t : Fin k) (r : Fin (upperPairs n).length) (p q : Fin n) :
    hermitianBasisMatrix n u conj ((hermEquiv n k hN).symm (.inr (t, r))) p q =
      if (p : ℕ) = (upperPairs n)[(r : ℕ)].1 ∧ (q : ℕ) = (upperPairs n)[(r : ℕ)].2 then u t
      else if (q : ℕ) = (upperPairs n)[(r : ℕ)].1 ∧ (p : ℕ) = (upperPairs n)[(r : ℕ)].2 then
        conj (u t)
      else 0 := by
  simp only [hermitianBasisMatrix, hermitianPosition_symm n k hN, hermPos]

include hN in
/-- A Hermitian matrix `M`, with `M_qp = conj(M_pq)` and real diagonal, is the combination
`∑ c, κ_c(M) E_c` of the basis with its coordinates. -/
theorem hermitian_reconstruct (hu0 : u 0 = 1)
    (hdec : ∀ z : D, ∑ t : Fin k, comp t z • u t = z)
    (hconj : ∀ z : D, conj (∑ t : Fin k, comp t z • u t) = ∑ t : Fin k, comp t z • conj (u t))
    (M : Matrix (Fin n) (Fin n) D) (hherm : ∀ p q, M q p = conj (M p q))
    (hreal : ∀ p, M p p = comp 0 (M p p) • 1) :
    ∑ c : Fin N, hermitianCoord n comp c M • hermitianBasisMatrix n u conj c = M := by
  rw [← (hermEquiv n k hN).symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  ext p q
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, hermitianCoord_inl n k comp hN,
    hermitianCoord_inr n k comp hN, hermitianBasisMatrix_inl n k u conj hN,
    hermitianBasisMatrix_inr n k u conj hN]
  rcases lt_trichotomy (p : ℕ) q with hpq | hpq | hpq
  · -- above the diagonal
    obtain ⟨r₀, hr₀⟩ := upperPairs_index n hpq q.2
    rw [Finset.sum_eq_zero fun i _ => by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), smul_zero], zero_add]
    rw [← hdec (M p q)]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h₀ : (upperPairs n)[(r₀ : ℕ)] = ((p : ℕ), (q : ℕ)) := (hr₀ r₀).2 rfl
    have key : ∀ (x : ℕ × ℕ) (ha : x.1 < n) (hb : x.2 < n), x = ((p : ℕ), (q : ℕ)) →
        comp t (M ⟨x.1, ha⟩ ⟨x.2, hb⟩) • u t = comp t (M p q) • u t := by
      rintro x ha hb rfl; rfl
    rw [Finset.sum_eq_single r₀]
    · rw [ite_eq_left (by rw [h₀]; exact ⟨rfl, rfl⟩)]
      exact key _ _ _ h₀
    · intro r _ hr
      have := lt_of_mem_upperPairs (List.getElem_mem r.2)
      have hne : (upperPairs n)[(r : ℕ)] ≠ ((p : ℕ), (q : ℕ)) := fun e => hr ((hr₀ r).1 e)
      rw [ite_eq_right fun e => hne (Prod.ext e.1.symm e.2.symm), ite_eq_right (by omega),
        smul_zero]
    · simp
  · -- on the diagonal
    have hpq' : p = q := Fin.ext hpq
    subst hpq'
    rw [Finset.sum_eq_single p (fun i _ hi => by
      rw [ite_eq_right fun e => hi (Fin.ext e.1.symm), ite_eq_right fun e => hi (Fin.ext e.1.symm),
        smul_zero]) (by simp)]
    rw [ite_eq_left ⟨rfl, rfl⟩, hu0, ← hreal p]
    rw [Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun r _ => by
      have := lt_of_mem_upperPairs (List.getElem_mem r.2)
      rw [ite_eq_right (by omega), ite_eq_right (by omega), smul_zero], add_zero]
  · -- below the diagonal
    obtain ⟨r₀, hr₀⟩ := upperPairs_index n hpq p.2
    rw [Finset.sum_eq_zero fun i _ => by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), smul_zero], zero_add]
    rw [hherm q p, ← hdec (M q p), hconj]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h₀ : (upperPairs n)[(r₀ : ℕ)] = ((q : ℕ), (p : ℕ)) := (hr₀ r₀).2 rfl
    have key : ∀ (x : ℕ × ℕ) (ha : x.1 < n) (hb : x.2 < n), x = ((q : ℕ), (p : ℕ)) →
        comp t (M ⟨x.1, ha⟩ ⟨x.2, hb⟩) • conj (u t) = comp t (M q p) • conj (u t) := by
      rintro x ha hb rfl; rfl
    rw [Finset.sum_eq_single r₀]
    · rw [ite_eq_right (by rw [h₀]; omega), ite_eq_left (by rw [h₀]; exact ⟨rfl, rfl⟩)]
      exact key _ _ _ h₀
    · intro r _ hr
      have := lt_of_mem_upperPairs (List.getElem_mem r.2)
      have hne : (upperPairs n)[(r : ℕ)] ≠ ((q : ℕ), (p : ℕ)) := fun e => hr ((hr₀ r).1 e)
      rw [ite_eq_right (by omega), ite_eq_right fun e => hne (Prod.ext e.1.symm e.2.symm),
        smul_zero]
    · simp

end Herm


/-! ### Hermitian matrices with real diagonal -/

section Closure

variable {F D : Type*} [Field F] [Ring D] [Algebra F D] (conj : D → D)

/-- The Hermitian matrices over `D` with real diagonal, for the conjugation `conj`: `M_qp =
conj(M_pq)` for all `p` and `q`, and every diagonal entry is a multiple of `1`. -/
def IsHermReal {n : ℕ} (M : Matrix (Fin n) (Fin n) D) : Prop :=
  (∀ p q, M q p = conj (M p q)) ∧ ∀ p, ∃ r : F, M p p = r • 1

/-- For a conjugation `conj` that is additive, `F`-linear, involutive, and reverses products, and
for which every `z + conj(z)` is real, the symmetrized product `c (XY + YX)` of Hermitian matrices
with real diagonal is again one. -/
theorem IsHermReal.symm_mul {n : ℕ} (hadd : ∀ z w, conj (z + w) = conj z + conj w)
    (hzero : conj 0 = 0) (hsmul : ∀ (r : F) z, conj (r • z) = r • conj z)
    (hmul : ∀ z w, conj (z * w) = conj w * conj z) (hinv : ∀ z, conj (conj z) = z)
    (hreal : ∀ z, ∃ r : F, z + conj z = r • 1) (c : F) {X Y : Matrix (Fin n) (Fin n) D}
    (hX : IsHermReal (F := F) conj X) (hY : IsHermReal (F := F) conj Y) :
    IsHermReal (F := F) conj (c • (X * Y + Y * X)) := by
  let conjHom : D →+ D := ⟨⟨conj, hzero⟩, hadd⟩
  have hsum : ∀ (s : Finset (Fin n)) (g : Fin n → D), conj (∑ j ∈ s, g j) = ∑ j ∈ s, conj (g j) :=
    fun s g => map_sum conjHom g s
  -- `(XY)_qp = conj((YX)_pq)` for Hermitian `X` and `Y`
  have hprod : ∀ (X Y : Matrix (Fin n) (Fin n) D), (∀ p q, X q p = conj (X p q)) →
      (∀ p q, Y q p = conj (Y p q)) → ∀ p q, (X * Y) q p = conj ((Y * X) p q) := by
    intro X Y hX hY p q
    simp only [Matrix.mul_apply, hsum, hmul]
    exact Finset.sum_congr rfl fun j _ => by rw [hX j q, hY p j]
  choose ρ hρ using hreal
  refine ⟨fun p q => ?_, fun p => ⟨c * ∑ j, ρ (X p j * Y j p), ?_⟩⟩
  · simp only [Matrix.smul_apply, Matrix.add_apply]
    rw [hsmul, hadd, hprod X Y hX.1 hY.1 p q, hprod Y X hY.1 hX.1 p q, add_comm]
  · simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    rw [mul_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hρ, hmul, hY.1 p j, hX.1 p j, hinv]

variable (u : ℕ → D) (n k : ℕ) {N : ℕ} (hN : N = n + k * (upperPairs n).length)

include hN in
/-- The basis elements of the Hermitian matrices are Hermitian with real diagonal, when `u_0 = 1`
is fixed by `conj` and `conj` is involutive. -/
theorem isHermReal_basis (hu0 : u 0 = 1) (hconj1 : conj 1 = 1) (hzero : conj 0 = 0)
    (hinv : ∀ z, conj (conj z) = z) (a : Fin N) :
    IsHermReal (F := F) conj (hermitianBasisMatrix n u conj a) := by
  obtain ⟨x, rfl⟩ := (hermEquiv n k hN).symm.surjective a
  rcases x with i | ⟨t, r⟩
  · refine ⟨fun p q => ?_, fun p => ?_⟩
    · rw [hermitianBasisMatrix_inl n k u conj hN, hermitianBasisMatrix_inl n k u conj hN]
      split_ifs <;> first | omega | simp_all
    · rw [hermitianBasisMatrix_inl n k u conj hN]
      split_ifs <;> first | exact ⟨1, by rw [hu0, one_smul]⟩ | exact ⟨0, by rw [zero_smul]⟩
  · have := lt_of_mem_upperPairs (List.getElem_mem r.2)
    refine ⟨fun p q => ?_, fun p => ⟨0, ?_⟩⟩
    · rw [hermitianBasisMatrix_inr n k u conj hN, hermitianBasisMatrix_inr n k u conj hN]
      split_ifs <;> first | omega | simp_all
    · rw [hermitianBasisMatrix_inr n k u conj hN, zero_smul]
      split_ifs <;> first | omega | rfl

end Closure

/-! ### Matrix Jordan algebras of Hermitian matrices -/

section HermitianAlgebra

variable {F D : Type*} [Field F] [Ring D] [Algebra F D] (n k : ℕ) {N : ℕ}
  (hN : N = n + k * (upperPairs n).length) (u : ℕ → D) (conj : D → D) (comp : ℕ → D → F)

/-- The coordinate `hermitianCoord n comp a` as a linear form, for components `comp t` that are
linear. -/
def hermitianCoordₗ (hadd : ∀ t z w, comp t (z + w) = comp t z + comp t w)
    (hsmul : ∀ t (r : F) z, comp t (r • z) = r * comp t z) (a : ℕ) :
    Matrix (Fin n) (Fin n) D →ₗ[F] F where
  toFun := hermitianCoord n comp a
  map_add' M M' := by
    simp only [hermitianCoord, Matrix.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [hadd]
  map_smul' r M := by
    simp only [hermitianCoord, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [hsmul]

include hN in
/-- An algebra over `F` with structure constants
`T a b l = κ_l(c (E_a E_b + E_b E_a))` for the basis `E_a` of the Hermitian `n × n` matrices over
`D` that `hermitianBasisMatrix` lists, with `k` units `u_t` (`u_0 = 1`), components `comp t` dual to
them, and a conjugation `conj`, embeds into the matrices over `D`: `f(x) := ∑ a, x_a E_a` is
injective and `f(xy) = c (f(x) f(y) + f(y) f(x))`. -/
theorem hermitian_embed (c : F) {T : Tensor N N N F}
    (hT : ∀ a b l : Fin N, T a b l = hermitianCoord n comp l (c • (hermitianBasisMatrix n u conj a *
      hermitianBasisMatrix n u conj b + hermitianBasisMatrix n u conj b *
        hermitianBasisMatrix n u conj a)))
    (hk : 0 < k) (hu0 : u 0 = 1)
    (hunit : ∀ s t, s < k → t < k → comp s (u t) = if s = t then 1 else 0)
    (hcadd : ∀ t z w, comp t (z + w) = comp t z + comp t w)
    (hcsmul : ∀ t (r : F) z, comp t (r • z) = r * comp t z)
    (hdec : ∀ z : D, ∑ t : Fin k, comp t z • u t = z)
    (hadd : ∀ z w, conj (z + w) = conj z + conj w) (hzero : conj 0 = 0)
    (hsmul : ∀ (r : F) z, conj (r • z) = r • conj z) (hmul : ∀ z w, conj (z * w) = conj w * conj z)
    (hinv : ∀ z, conj (conj z) = z) (hconj1 : conj 1 = 1)
    (hreal : ∀ z, ∃ r : F, z + conj z = r • 1) :
    Function.Injective (embed (T := T) fun a => hermitianBasisMatrix n u conj a) ∧
      ∀ x y : StructAlg F T, embed (fun a => hermitianBasisMatrix n u conj a) (x * y) =
        c • (embed (fun a => hermitianBasisMatrix n u conj a) x *
          embed (fun a => hermitianBasisMatrix n u conj a) y +
          embed (fun a => hermitianBasisMatrix n u conj a) y *
          embed (fun a => hermitianBasisMatrix n u conj a) x) := by
  set E : Fin N → Matrix (Fin n) (Fin n) D := fun a => hermitianBasisMatrix n u conj a
  set κ : Fin N → Matrix (Fin n) (Fin n) D →ₗ[F] F := fun l => hermitianCoordₗ n comp hcadd hcsmul l
  have hczero : ∀ t, comp t 0 = 0 := fun t => by
    have := hcsmul t 0 0
    rwa [zero_smul, zero_mul] at this
  have hdual : ∀ a l, κ l (E a) = if a = l then 1 else 0 := fun a l => by
    obtain ⟨x, rfl⟩ := (hermEquiv n k hN).symm.surjective a
    obtain ⟨y, rfl⟩ := (hermEquiv n k hN).symm.surjective l
    show hermitianCoord n comp _ (hermitianBasisMatrix n u conj _) = _
    rw [hermitian_dual n k u conj comp hN hk hunit hczero]
    simp only [(hermEquiv n k hN).symm.injective.eq_iff]
  have hconjsum : ∀ z : D,
      conj (∑ t : Fin k, comp t z • u t) = ∑ t : Fin k, comp t z • conj (u t) :=
    fun z => by
      let conjHom : D →+ D := ⟨⟨conj, hzero⟩, hadd⟩
      rw [show conj (∑ t : Fin k, comp t z • u t) = conjHom (∑ t : Fin k, comp t z • u t) from rfl,
        map_sum]
      exact Finset.sum_congr rfl fun t _ => hsmul _ _
  have hcomp1 : ∀ r : F, comp 0 (r • 1) = r := fun r => by
    rw [hcsmul, ← hu0, hunit 0 0 hk hk, ite_eq_left rfl, mul_one]
  have hrec : ∀ a b, ∑ l, κ l (c • (E a * E b + E b * E a)) • E l = c • (E a * E b + E b * E a) :=
    fun a b => by
      have hM := IsHermReal.symm_mul conj hadd hzero hsmul hmul hinv hreal c
        (isHermReal_basis conj u n k hN hu0 hconj1 hzero hinv a)
        (isHermReal_basis conj u n k hN hu0 hconj1 hzero hinv b)
      exact hermitian_reconstruct n k u conj comp hN hu0 hdec hconjsum _ hM.1 fun p => by
        obtain ⟨r, hr⟩ := hM.2 p
        rw [hr, hcomp1]
  exact ⟨embed_injective E κ hdual, embed_mul E κ c hT hrec⟩

include hN in
/-- The element with coordinate `1` at the diagonal positions and `0` elsewhere is carried to the
identity matrix, when `u_0 = 1`. -/
theorem embed_hermitian_one {T : Tensor N N N F} (hu0 : u 0 = 1) :
    embed (T := T) (fun a => hermitianBasisMatrix n u conj a)
      (StructAlg.equivFun.symm fun a => if (a : ℕ) < n then 1 else 0) = 1 := by
  unfold embed
  rw [← (hermEquiv n k hN).symm.sum_comp, Fintype.sum_sum_type]
  ext p q
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, StructAlg.equivFun_symm_apply,
    hermitianBasisMatrix_inl n k u conj hN, hermitianBasisMatrix_inr n k u conj hN]
  simp only [hermEquiv_symm_inl n k hN, hermEquiv_symm_inr n k hN, Fin.is_lt, ↓reduceIte, one_smul]
  simp only [show ∀ x : Fin k × Fin (upperPairs n).length,
      ¬(n + ((x.2 : ℕ) + (upperPairs n).length * x.1) < n) from fun x => by omega, ↓reduceIte,
    zero_smul, Finset.sum_const_zero, add_zero]
  rw [Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq
    rw [Finset.sum_eq_single p (fun i _ hi => by
      rw [ite_eq_right fun e => hi (Fin.ext e.1.symm), ite_eq_right fun e => hi (Fin.ext e.1.symm)])
      (by simp), ite_eq_left ⟨rfl, rfl⟩, hu0, ite_eq_left rfl]
  · rw [ite_eq_right hpq]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ite_eq_right fun e => hpq (Fin.ext (e.1.trans e.2.symm)),
      ite_eq_right fun e => hpq (Fin.ext (e.2.trans e.1.symm))]

omit [Algebra F D] in
include hN in
/-- For `n ≥ 2` and `k ≥ 1`, with `u_0 = 1` and `conj(1) = 1`, the basis of the Hermitian matrices
contains `E_11` and `E_12 + E_21`. -/
theorem hermitianBasisMatrix_witness (hu0 : u 0 = 1) (hconj1 : conj 1 = 1) (hn : 2 ≤ n)
    (hk : 0 < k) : ∃ a s : Fin N,
      hermitianBasisMatrix n u conj a = Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 ∧
      hermitianBasisMatrix n u conj s = Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1 +
        Matrix.single ⟨1, by omega⟩ ⟨0, by omega⟩ 1 := by
  obtain ⟨r₀, hr₀⟩ := upperPairs_index n (show 0 < 1 by omega) (show 1 < n by omega)
  have h₀ : (upperPairs n)[(r₀ : ℕ)] = (0, 1) := (hr₀ r₀).2 rfl
  refine ⟨(hermEquiv n k hN).symm (.inl ⟨0, by omega⟩),
    (hermEquiv n k hN).symm (.inr (⟨0, hk⟩, r₀)), ?_, ?_⟩
  · ext p q
    rw [hermitianBasisMatrix_inl n k u conj hN, Matrix.single_apply]
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | rfl
  · ext p q
    rw [hermitianBasisMatrix_inr n k u conj hN, Matrix.add_apply, Matrix.single_apply,
      Matrix.single_apply, h₀]
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | (rw [hu0, hconj1]; simp) | (rw [hu0]; simp) | simp

end HermitianAlgebra

/-- For `n ≥ 2` over a ring `D` with `1 ≠ 0`, the matrices `P := E_11` and `S := E_12 + E_21`
satisfy `PP = P`, `PS + SP = S`, and `S ≠ 0`. -/
theorem single_witness {D : Type*} [Ring D] [Nontrivial D] {n : ℕ} (hn : 2 ≤ n) :
    let P : Matrix (Fin n) (Fin n) D := Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1
    let S : Matrix (Fin n) (Fin n) D := Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1 +
      Matrix.single ⟨1, by omega⟩ ⟨0, by omega⟩ 1
    P * P = P ∧ P * S + S * P = S ∧ S ≠ 0 := by
  intro P S
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by simp [Fin.ext_iff] at h
  refine ⟨by simp [P], ?_, fun h => ?_⟩
  · have e1 : P * Matrix.single ⟨1, by omega⟩ ⟨0, by omega⟩ 1 = 0 :=
      Matrix.single_mul_single_of_ne 1 _ _ _ h01 1
    have e2 : Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1 * P = 0 :=
      Matrix.single_mul_single_of_ne 1 _ _ _ h01.symm 1
    simp only [S, mul_add, add_mul, e1, e2]
    simp only [P, Matrix.single_mul_single_same, one_mul]
    abel
  · have := congrFun (congrFun h ⟨0, by omega⟩) ⟨1, by omega⟩
    simp [S, h01] at this


end Catalogue.Properties.JordanAlgebras
