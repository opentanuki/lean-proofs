import Catalogue.PrimaryMatrixCentralizerAlgebras
import Catalogue.Properties.Support.MatricesSemigroups

/-! The properties of the primary matrix centralizer algebras `C(X) ≅ End_{L[t]}(M)` that the
record O000107 asserts, for `L := K[y]/(g)` with `g` monic of degree `d` and
`M := ⊕_i L[t]/(t^{λ_i})`, with the basis `y^a φ^k_ij`, `max(0, λ_i - λ_j) ≤ k < λ_i`, and the
structure constants `(y^a φ^k_ij)(y^b φ^l_st) := δ_js y^{a+b} φ^{k+l}_it`.

* The basis indices are listed without repetitions (`nodup_indices`), and the tuple `(a, i, j, k)`
  is one exactly when `max(0, λ_i - λ_j) ≤ k < λ_i` (`mem_indices_iff`), so a sum over the basis of
  terms supported on fixed `i, j, k` is a sum over `a < d` (`sum_indices`).
* The algebra is associative (`isAssociative`): both bracketings of a triple product of basis
  elements reduce to the coefficients of `y^{a_1+a_2+a_3} mod g` (`sum_coeff_mul`) at
  `φ^{k_1+k_2+k_3}_{i_1 j_3}`, the intermediate index `φ^{k_1+k_2}_{i_1 j_2}` or
  `φ^{k_2+k_3}_{j_1 j_3}` being valid whenever the result is.
* The algebra is unital, with the identity `∑_i y^0 φ^0_ii` (`isUnital`), which gives its ring
  structure (`ring`).
* For `r ≤ 1` the structure constants are symmetric, so the algebra is commutative
  (`isCommutative`). For `r ≥ 2`, positive `λ_1, λ_2`, and `d ≥ 1`, the basis elements `φ^0_11`
  and `φ^k_12` with `k := max(0, λ_1 - λ_2)` satisfy `φ^0_11 φ^k_12 = φ^k_12` and
  `φ^k_12 φ^0_11 = 0`, so the algebra is not commutative (`not_isCommutative`), and the idempotent
  `φ^0_11`, other than `0` and `1`, shows that it is not local (`not_isLocal`).
* For `r = 1`, `λ_1 ≥ 1`, and `g` irreducible, the algebra is `L[t]/(t^{λ_1})` and is local
  (`isLocal`): products raise the level `k` of `y^a φ^k_11` (`mul_apply_eq_zero_of_level`), so an
  element without level-0 part is nilpotent, and an element whose level-0 part `ε(x) ∈ L` is not
  zero is the unit `ε(x)`, embedded at level `0`, plus a nilpotent element. -/

namespace Catalogue

open OpenTanuki Properties Polynomial

namespace PrimaryMatrixCentralizerAlgebras

/-- The centralizer algebra is commutative for `r ≤ 1`: its structure constants are symmetric. -/
theorem isCommutative {r : ℕ} (hr : r ≤ 1) (K : Type*) [Field K] (g : K[X]) (d : ℕ)
    (parts : Fin r → ℕ) : IsCommutative (PrimaryMatrixCentralizerAlgebras K g d r parts) := by
  have : Subsingleton (Fin r) := Fin.subsingleton_iff_le_one.2 hr
  refine StructAlg.isCommutative_iff_tensor.2 fun x y z => ?_
  simp only [tensor, Subsingleton.elim (α := Fin r) _ ((indices d r parts).get x).2.1,
    true_and, Nat.add_comm (((indices d r parts).get x).1 : ℕ), Nat.add_comm
      ((indices d r parts).get x).2.2.2]

/-- The tuple `(a, i, j, k)` is the index of a basis element when `max(0, λ_i - λ_j) ≤ k < λ_i`. -/
theorem mem_indices {d r : ℕ} {parts : Fin r → ℕ} {a : Fin d} {i j : Fin r} {k : ℕ}
    (h1 : parts i - parts j ≤ k) (h2 : k < parts i - parts j + min (parts i) (parts j)) :
    (a, i, j, k) ∈ indices d r parts := by
  simp only [indices, List.mem_flatMap, List.mem_finRange, List.mem_map, List.mem_range'_1,
    true_and]
  exact ⟨a, i, j, k, ⟨h1, h2⟩, rfl⟩

/-- The centralizer algebra is not commutative for `r ≥ 2` when the first two parts are positive
and `g` is monic of degree `d ≥ 1`: with `k := max(0, λ_1 - λ_2)`, the basis elements satisfy
`φ^0_11 φ^k_12 = φ^k_12` and `φ^k_12 φ^0_11 = 0`. -/
theorem not_isCommutative {r : ℕ} (hr : 2 ≤ r) (K : Type*) [Field K] {g : K[X]} {d : ℕ}
    (hd : 0 < d) (hmon : g.Monic) (hdeg : g.natDegree = d) {parts : Fin r → ℕ}
    (h0 : 0 < parts ⟨0, by omega⟩) (h1 : 0 < parts ⟨1, by omega⟩) :
    ¬IsCommutative (PrimaryMatrixCentralizerAlgebras K g d r parts) := by
  intro h
  have hT := StructAlg.isCommutative_iff_tensor.1 h
  obtain ⟨x, hx⟩ := List.get_of_mem (mem_indices (parts := parts) (a := ⟨0, hd⟩)
    (i := ⟨0, by omega⟩) (j := ⟨0, by omega⟩) (k := 0) (by simp) (by simp; omega))
  obtain ⟨y, hy⟩ := List.get_of_mem (mem_indices (parts := parts) (a := ⟨0, hd⟩)
    (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (k := parts ⟨0, by omega⟩ - parts ⟨1, by omega⟩)
    le_rfl (by have := Nat.lt_min.2 ⟨h0, h1⟩; omega))
  have hdegX : (X ^ 0 : K[X]).degree < g.degree := by
    rw [degree_X_pow, degree_eq_natDegree hmon.ne_zero, hdeg]
    exact_mod_cast hd
  have hone : ((X ^ 0 : K[X]) %ₘ g).coeff 0 = 1 := by
    rw [(modByMonic_eq_self_iff hmon).2 hdegX, coeff_X_pow, ite_eq_left rfl]
  have := hT x y y
  simp only [tensor, hx, hy] at this
  rw [ite_eq_left (by simp), ite_eq_right (by simp [Fin.ext_iff])] at this
  exact one_ne_zero (hone.symm.trans (by simpa using this))

/-! ### The list of basis indices -/

/-- The tuple `(a, i, j, k)` indexes a basis element exactly when `max(0, λ_i - λ_j) ≤ k < λ_i`. -/
theorem mem_indices_iff {d r : ℕ} {parts : Fin r → ℕ} {p : Fin d × Fin r × Fin r × ℕ} :
    p ∈ indices d r parts ↔
      parts p.2.1 - parts p.2.2.1 ≤ p.2.2.2 ∧ p.2.2.2 < parts p.2.1 := by
  obtain ⟨a, i, j, k⟩ := p
  simp only [indices, List.mem_flatMap, List.mem_finRange, List.mem_map, List.mem_range'_1,
    true_and]
  constructor
  · rintro ⟨a', i', j', k', ⟨h1, h2⟩, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨a, i, j, k, ⟨h1, by omega⟩, rfl⟩

/-- A `flatMap` over a list without repetitions of lists without repetitions whose entries are
tagged by the element that produced them has no repetitions. -/
theorem nodup_flatMap_tag {α β : Type*} {l : List α} (hl : l.Nodup) {f : α → List β}
    (tag : β → α) (htag : ∀ a, ∀ b ∈ f a, tag b = a) (hf : ∀ a ∈ l, (f a).Nodup) :
    (l.flatMap f).Nodup :=
  List.nodup_flatMap.2 ⟨hf, hl.imp fun {a a'} haa' => List.disjoint_left.2 fun {b} hb hb' =>
    haa' ((htag a b hb).symm.trans (htag a' b hb'))⟩

/-- The basis indices are listed without repetitions. -/
theorem nodup_indices (d r : ℕ) (parts : Fin r → ℕ) : (indices d r parts).Nodup := by
  refine nodup_flatMap_tag (List.nodup_finRange d) Prod.fst (fun a b hb => ?_) fun a _ => ?_
  · simp only [List.mem_flatMap, List.mem_map] at hb
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hb
    rfl
  refine nodup_flatMap_tag (List.nodup_finRange r) (fun b => b.2.1) (fun i b hb => ?_)
    fun i _ => ?_
  · simp only [List.mem_flatMap, List.mem_map] at hb
    obtain ⟨_, _, _, _, rfl⟩ := hb
    rfl
  refine nodup_flatMap_tag (List.nodup_finRange r) (fun b => b.2.2.1) (fun j b hb => ?_)
    fun j _ => ?_
  · simp only [List.mem_map] at hb
    obtain ⟨_, _, rfl⟩ := hb
    rfl
  exact List.Nodup.map (fun k k' h => by simpa using h) List.nodup_range'

/-- A sum over the basis indices of a function supported on the tuples `(a, i, t, k)` with fixed
`i, t, k`, for a valid `k`, is the sum over `a < d`. -/
theorem sum_indices {d r : ℕ} {parts : Fin r → ℕ} {M : Type*} [AddCommMonoid M]
    {F : Fin d × Fin r × Fin r × ℕ → M} {i t : Fin r} {k : ℕ}
    (hF : ∀ p, F p ≠ 0 → p.2 = (i, t, k)) (h1 : parts i - parts t ≤ k) (h2 : k < parts i) :
    ∑ w : Fin (indices d r parts).length, F ((indices d r parts).get w) = ∑ a : Fin d, F (a, i, t, k) := by
  classical
  have hsum : ∑ w : Fin (indices d r parts).length, F ((indices d r parts).get w) =
      ∑ p ∈ (indices d r parts).toFinset, F p := by
    rw [List.sum_toFinset _ (nodup_indices d r parts), ← Fin.sum_univ_fun_getElem]
    rfl
  rw [hsum, ← Finset.sum_image (g := fun a : Fin d => (a, i, t, k)) (fun a _ a' _ h => by
    simpa using h)]
  refine (Finset.sum_subset (fun p hp => ?_) fun p hp hp' => ?_).symm
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hp
    exact List.mem_toFinset.2 (mem_indices_iff.2 ⟨h1, h2⟩)
  · by_contra hne
    exact hp' (Finset.mem_image.2 ⟨p.1, Finset.mem_univ _, by rw [← hF p hne]⟩)

/-! ### Associativity -/

/-- The structure constants on the tuples `(a, i, j, k)` that index the basis. -/
noncomputable def tupleTensor (K : Type*) [Field K] (g : K[X]) {d r : ℕ} (p q o : Fin d × Fin r × Fin r × ℕ) :
    K :=
  if p.2.2.1 = q.2.1 ∧ o.2.1 = p.2.1 ∧ o.2.2.1 = q.2.2.1 ∧ o.2.2.2 = p.2.2.2 + q.2.2.2 then
    ((X ^ ((p.1 : ℕ) + q.1)) %ₘ g).coeff o.1
  else 0

/-- The structure tensor reads the tuples of its indices. -/
theorem tensor_eq_tupleTensor {K : Type*} [Field K] {g : K[X]} {d r : ℕ} {parts : Fin r → ℕ}
    (x y z : Fin (indices d r parts).length) :
    tensor K g d r parts x y z = tupleTensor K g ((indices d r parts).get x)
      ((indices d r parts).get y) ((indices d r parts).get z) :=
  rfl

/-- For `g` monic of degree `d`, multiplying the remainders of `y^A` and `y^C` modulo `g` is
compatible with the coordinates: `∑_a [y^A]_a [y^{a+C}]_e = [y^{A+C}]_e`, where `[p]_e` is the
coefficient of `y^e` in the remainder of `p` modulo `g`. -/
theorem sum_coeff_mul {K : Type*} [Field K] {g : K[X]} {d : ℕ} (hmon : g.Monic)
    (hdeg : g.natDegree = d) (A C e : ℕ) :
    ∑ a : Fin d, ((X ^ A : K[X]) %ₘ g).coeff a * ((X ^ ((a : ℕ) + C) : K[X]) %ₘ g).coeff e =
      ((X ^ (A + C) : K[X]) %ₘ g).coeff e := by
  subst hdeg
  let b : Module.Basis (Fin g.natDegree) K (AdjoinRoot g) := (AdjoinRoot.powerBasis' hmon).basis
  have hcoeff : ∀ (N : ℕ) (a : Fin g.natDegree), ((X ^ N : K[X]) %ₘ g).coeff a =
      b.repr (AdjoinRoot.root g ^ N) a := fun N a => by
    rw [← AdjoinRoot.mk_X, ← map_pow]
    show _ = (AdjoinRoot.powerBasisAux' hmon).repr _ a
    rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.modByMonicHom_mk]
  have hb : ∀ a : Fin g.natDegree, b a = AdjoinRoot.root g ^ (a : ℕ) := fun a =>
    (AdjoinRoot.powerBasis' hmon).basis_eq_pow a
  by_cases he : e < g.natDegree
  · have key : b.repr (AdjoinRoot.root g ^ A * AdjoinRoot.root g ^ C) =
        ∑ a, b.repr (AdjoinRoot.root g ^ A) a • b.repr (b a * AdjoinRoot.root g ^ C) := by
      conv_lhs => rw [← b.sum_repr (AdjoinRoot.root g ^ A)]
      rw [Finset.sum_mul, map_sum]
      simp only [smul_mul_assoc, map_smul]
    have h := congrArg (fun f => f ⟨e, he⟩) key
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at h
    rw [show ((X ^ (A + C) : K[X]) %ₘ g).coeff e = ((X ^ (A + C) : K[X]) %ₘ g).coeff
      ((⟨e, he⟩ : Fin g.natDegree) : ℕ) from rfl, hcoeff, pow_add, h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hcoeff A a, show ((X ^ ((a : ℕ) + C) : K[X]) %ₘ g).coeff e = ((X ^ ((a : ℕ) + C) : K[X]) %ₘ
      g).coeff ((⟨e, he⟩ : Fin g.natDegree) : ℕ) from rfl, hcoeff, hb, pow_add]
  · have hz : ∀ N, ((X ^ N : K[X]) %ₘ g).coeff e = 0 := fun N => by
      rcases eq_or_ne g 1 with rfl | hg1
      · simp
      · exact coeff_eq_zero_of_natDegree_lt
          (lt_of_lt_of_le (natDegree_modByMonic_lt _ hmon hg1) (not_lt.1 he))
    simp [hz]

/-- A nonzero structure constant forces the indices to match. -/
theorem tupleTensor_ne_zero {K : Type*} [Field K] {g : K[X]} {d r : ℕ}
    {p q o : Fin d × Fin r × Fin r × ℕ} (h : tupleTensor K g p q o ≠ 0) :
    p.2.2.1 = q.2.1 ∧ o.2.1 = p.2.1 ∧ o.2.2.1 = q.2.2.1 ∧ o.2.2.2 = p.2.2.2 + q.2.2.2 := by
  unfold tupleTensor at h
  by_contra hc
  exact h (ite_eq_right hc)

/-- The structure constant of matching indices. -/
theorem tupleTensor_of {K : Type*} [Field K] {g : K[X]} {d r : ℕ}
    {p q o : Fin d × Fin r × Fin r × ℕ}
    (hc : p.2.2.1 = q.2.1 ∧ o.2.1 = p.2.1 ∧ o.2.2.1 = q.2.2.1 ∧ o.2.2.2 = p.2.2.2 + q.2.2.2) :
    tupleTensor K g p q o = ((X ^ ((p.1 : ℕ) + q.1)) %ₘ g).coeff o.1 :=
  ite_eq_left hc

/-- The structure constant of `y^a φ^k_ij`, `y^b φ^l_jt`, and `y^c φ^m_it`. -/
theorem tupleTensor_mk {K : Type*} [Field K] {g : K[X]} {d r : ℕ} (a b c : Fin d) (i j t : Fin r)
    (k l m : ℕ) : tupleTensor K g (a, i, j, k) (b, j, t, l) (c, i, t, m) =
      if m = k + l then ((X ^ ((a : ℕ) + b)) %ₘ g).coeff c else 0 := by
  simp [tupleTensor]

/-- The centralizer algebra is associative for every `g` monic of degree `d` and every list of
parts: both bracketings of `(y^{a_1} φ^{k_1}_{i_1 j_1})(y^{a_2} φ^{k_2}_{j_1 j_2})
(y^{a_3} φ^{k_3}_{j_2 j_3})` have the coefficient of `y^{a_1+a_2+a_3} mod g` at
`φ^{k_1+k_2+k_3}_{i_1 j_3}`, the intermediate index `φ^{k_1+k_2}_{i_1 j_2}` or
`φ^{k_2+k_3}_{j_1 j_3}` being valid whenever the result is. -/
theorem isAssociative (K : Type*) [Field K] {g : K[X]} {d : ℕ} (hmon : g.Monic)
    (hdeg : g.natDegree = d) (r : ℕ) (parts : Fin r → ℕ) :
    IsAssociative (PrimaryMatrixCentralizerAlgebras K g d r parts) := by
  refine isAssociative_iff.2 (StructAlg.mul_assoc_of_tensor fun x y z v => ?_)
  simp only [tensor_eq_tupleTensor]
  have hmem := fun u => mem_indices_iff.1 (List.get_mem (indices d r parts) u)
  have hx := hmem x
  have hy := hmem y
  have hz := hmem z
  have hv := hmem v
  rcases hpx : (indices d r parts).get x with ⟨a₁, i₁, j₁, k₁⟩
  rcases hpy : (indices d r parts).get y with ⟨a₂, i₂, j₂, k₂⟩
  rcases hpz : (indices d r parts).get z with ⟨a₃, i₃, j₃, k₃⟩
  rcases hpv : (indices d r parts).get v with ⟨a₄, i₄, j₄, k₄⟩
  rw [hpx] at hx
  rw [hpy] at hy
  rw [hpz] at hz
  rw [hpv] at hv
  by_cases hC : j₁ = i₂ ∧ j₂ = i₃ ∧ i₄ = i₁ ∧ j₄ = j₃ ∧ k₄ = k₁ + k₂ + k₃
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hC
    subst h1 h2 h3 h4 h5
    have hL := sum_indices (parts := parts) (i := i₄) (t := j₂) (k := k₁ + k₂)
      (F := fun w => tupleTensor K g (a₁, i₄, j₁, k₁) (a₂, j₁, j₂, k₂) w *
        tupleTensor K g w (a₃, j₂, j₄, k₃) (a₄, i₄, j₄, k₁ + k₂ + k₃))
      (fun p hp => by
        obtain ⟨-, h2, h3, h4⟩ := tupleTensor_ne_zero (left_ne_zero_of_mul hp)
        exact Prod.ext h2 (Prod.ext h3 h4)) (by simp only at hx hy; omega)
        (by simp only at hv; omega)
    have hR := sum_indices (parts := parts) (i := j₁) (t := j₄) (k := k₂ + k₃)
      (F := fun w => tupleTensor K g (a₂, j₁, j₂, k₂) (a₃, j₂, j₄, k₃) w *
        tupleTensor K g (a₁, i₄, j₁, k₁) w (a₄, i₄, j₄, k₁ + k₂ + k₃))
      (fun p hp => by
        obtain ⟨-, h2, h3, h4⟩ := tupleTensor_ne_zero (left_ne_zero_of_mul hp)
        exact Prod.ext h2 (Prod.ext h3 h4)) (by simp only at hy hz; omega)
        (by simp only at hx hv; omega)
    rw [hL, hR]
    have e1 : ∑ a : Fin d, tupleTensor K g (a₁, i₄, j₁, k₁) (a₂, j₁, j₂, k₂) (a, i₄, j₂, k₁ + k₂) *
        tupleTensor K g (a, i₄, j₂, k₁ + k₂) (a₃, j₂, j₄, k₃) (a₄, i₄, j₄, k₁ + k₂ + k₃) =
        ∑ a : Fin d, ((X ^ ((a₁ : ℕ) + a₂)) %ₘ g).coeff a * ((X ^ ((a : ℕ) + a₃)) %ₘ g).coeff a₄ :=
      Finset.sum_congr rfl fun a _ => by
        rw [tupleTensor_mk, tupleTensor_mk, ite_eq_left rfl, ite_eq_left rfl]
    have e2 : ∑ a : Fin d, tupleTensor K g (a₂, j₁, j₂, k₂) (a₃, j₂, j₄, k₃) (a, j₁, j₄, k₂ + k₃) *
        tupleTensor K g (a₁, i₄, j₁, k₁) (a, j₁, j₄, k₂ + k₃) (a₄, i₄, j₄, k₁ + k₂ + k₃) =
        ∑ a : Fin d, ((X ^ ((a₂ : ℕ) + a₃)) %ₘ g).coeff a * ((X ^ ((a : ℕ) + a₁)) %ₘ g).coeff a₄ :=
      Finset.sum_congr rfl fun a _ => by
        rw [tupleTensor_mk, tupleTensor_mk, ite_eq_left rfl, ite_eq_left (Nat.add_assoc _ _ _),
          Nat.add_comm (a₁ : ℕ)]
    rw [e1, e2, sum_coeff_mul hmon hdeg, sum_coeff_mul hmon hdeg, Nat.add_assoc,
      Nat.add_comm (a₁ : ℕ)]
  · rw [Finset.sum_eq_zero fun w _ => ?_, Finset.sum_eq_zero fun w _ => ?_]
    · by_contra hne
      obtain ⟨h1, h2, h3, h4⟩ := tupleTensor_ne_zero (right_ne_zero_of_mul hne)
      obtain ⟨h5, h6, h7, h8⟩ := tupleTensor_ne_zero (left_ne_zero_of_mul hne)
      simp only at h1 h2 h3 h4 h5 h6 h7 h8
      exact hC ⟨h1.trans h6, h5, h2, h3.trans h7, by omega⟩
    · by_contra hne
      obtain ⟨h1, h2, h3, h4⟩ := tupleTensor_ne_zero (left_ne_zero_of_mul hne)
      obtain ⟨h5, h6, h7, h8⟩ := tupleTensor_ne_zero (right_ne_zero_of_mul hne)
      simp only at h1 h2 h3 h4 h5 h6 h7 h8
      exact hC ⟨h1, h3.symm.trans h5, h6.trans h2, h7, by omega⟩

/-- For `g` monic of degree `d` and `n < d`, the coefficient of `y^c` in `y^n mod g` is `1` for
`c = n` and `0` otherwise. -/
theorem X_pow_modByMonic_coeff {K : Type*} [Field K] {g : K[X]} {d n : ℕ} (hmon : g.Monic)
    (hdeg : g.natDegree = d) (hn : n < d) (c : ℕ) :
    ((X ^ n : K[X]) %ₘ g).coeff c = if c = n then 1 else 0 := by
  rw [(modByMonic_eq_self_iff hmon).2 (by
    rw [degree_X_pow, degree_eq_natDegree hmon.ne_zero, hdeg]; exact_mod_cast hn), coeff_X_pow]

/-! ### The identity -/

/-- The coordinates of the identity `∑_i y^0 φ^0_ii` on the tuples: `1` at `(0, i, i, 0)` and `0`
elsewhere. -/
noncomputable def oneTuple (K : Type*) [Field K] {d r : ℕ} (p : Fin d × Fin r × Fin r × ℕ) : K :=
  if (p.1 : ℕ) = 0 ∧ p.2.1 = p.2.2.1 ∧ p.2.2.2 = 0 then 1 else 0

/-- The identity `∑_i y^0 φ^0_ii` of the centralizer algebra. -/
noncomputable def one (K : Type*) [Field K] (g : K[X]) (d r : ℕ) (parts : Fin r → ℕ) :
    PrimaryMatrixCentralizerAlgebras K g d r parts :=
  fun w => oneTuple K ((indices d r parts).get w)

/-- Distinct positions of the list of basis indices carry distinct tuples. -/
theorem get_eq_get_iff {d r : ℕ} {parts : Fin r → ℕ} {w w' : Fin (indices d r parts).length} :
    (indices d r parts).get w = (indices d r parts).get w' ↔ w = w' :=
  (nodup_indices d r parts).get_inj_iff

/-- For `g` monic of degree `d`, the identity times the basis element `w'` has the coordinate `1` at
`w'` and `0` elsewhere. -/
theorem sum_tensor_one_left {K : Type*} [Field K] {g : K[X]} {d r : ℕ} {parts : Fin r → ℕ}
    (hmon : g.Monic) (hdeg : g.natDegree = d) (w' o : Fin (indices d r parts).length) :
    ∑ w, tensor K g d r parts w w' o * one K g d r parts w = if w' = o then 1 else 0 := by
  have hv := mem_indices_iff.1 (List.get_mem (indices d r parts) w')
  rcases hpw : (indices d r parts).get w' with ⟨a', i', j', k'⟩
  rw [hpw] at hv
  simp only at hv
  have hd : 0 < d := Fin.pos a'
  have hS := sum_indices (parts := parts) (i := i') (t := i') (k := 0)
    (F := fun p => tupleTensor K g p (a', i', j', k') ((indices d r parts).get o) * oneTuple K p)
    (fun p hp => by
      have h1 := tupleTensor_ne_zero (left_ne_zero_of_mul hp)
      have h2 := right_ne_zero_of_mul hp
      unfold oneTuple at h2
      by_cases hc : (p.1 : ℕ) = 0 ∧ p.2.1 = p.2.2.1 ∧ p.2.2.2 = 0
      · exact Prod.ext (hc.2.1.trans h1.1) (Prod.ext h1.1 hc.2.2)
      · exact absurd (ite_eq_right hc) h2) (by simp) (by omega)
  simp only [tensor_eq_tupleTensor, one, hpw]
  refine hS.trans ((Finset.sum_eq_single ⟨0, hd⟩ (fun a _ ha => ?_) (by simp)).trans ?_)
  · have : (a : ℕ) ≠ 0 := fun h => ha (Fin.ext h)
    simp [oneTuple, this]
  · rcases hpo : (indices d r parts).get o with ⟨c, i'', j'', m⟩
    have heq : (indices d r parts).get w' = (indices d r parts).get o ↔ w' = o := get_eq_get_iff
    rw [hpw, hpo] at heq
    simp only [oneTuple, tupleTensor, and_self, true_and, ↓reduceIte, mul_one, Nat.zero_add,
      X_pow_modByMonic_coeff hmon hdeg a'.2]
    by_cases hwo : w' = o
    · have h := heq.2 hwo
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      simp [hwo]
    · have hne : ¬((a', i', j', k') = (c, i'', j'', m)) := fun h => hwo (heq.1 h)
      simp only [Prod.mk.injEq] at hne
      rw [ite_eq_right hwo]
      split_ifs with h1 h2
      · exact absurd ⟨Fin.ext h2.symm, h1.1.symm, h1.2.1.symm, h1.2.2.symm⟩ hne
      · rfl
      · rfl

/-- For `g` monic of degree `d`, the basis element `w` times the identity has the coordinate `1`
at `w` and `0` elsewhere. -/
theorem sum_tensor_one_right {K : Type*} [Field K] {g : K[X]} {d r : ℕ} {parts : Fin r → ℕ}
    (hmon : g.Monic) (hdeg : g.natDegree = d) (w o : Fin (indices d r parts).length) :
    ∑ w', tensor K g d r parts w w' o * one K g d r parts w' = if w = o then 1 else 0 := by
  have hv := mem_indices_iff.1 (List.get_mem (indices d r parts) w)
  rcases hpw : (indices d r parts).get w with ⟨a, i, j, k⟩
  rw [hpw] at hv
  simp only at hv
  have hd : 0 < d := Fin.pos a
  have hS := sum_indices (parts := parts) (i := j) (t := j) (k := 0)
    (F := fun p => tupleTensor K g (a, i, j, k) p ((indices d r parts).get o) * oneTuple K p)
    (fun p hp => by
      have h1 := tupleTensor_ne_zero (left_ne_zero_of_mul hp)
      have h2 := right_ne_zero_of_mul hp
      unfold oneTuple at h2
      by_cases hc : (p.1 : ℕ) = 0 ∧ p.2.1 = p.2.2.1 ∧ p.2.2.2 = 0
      · exact Prod.ext h1.1.symm (Prod.ext (hc.2.1.symm.trans h1.1.symm) hc.2.2)
      · exact absurd (ite_eq_right hc) h2) (by simp) (by omega)
  simp only [tensor_eq_tupleTensor, one, hpw]
  refine hS.trans ((Finset.sum_eq_single ⟨0, hd⟩ (fun b _ hb => ?_) (by simp)).trans ?_)
  · have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
    simp [oneTuple, this]
  · rcases hpo : (indices d r parts).get o with ⟨c, i'', j'', m⟩
    have heq : (indices d r parts).get w = (indices d r parts).get o ↔ w = o := get_eq_get_iff
    rw [hpw, hpo] at heq
    simp only [oneTuple, tupleTensor, and_self, true_and, ↓reduceIte, mul_one, Nat.add_zero,
      X_pow_modByMonic_coeff hmon hdeg a.2]
    by_cases hwo : w = o
    · have h := heq.2 hwo
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      simp [hwo]
    · have hne : ¬((a, i, j, k) = (c, i'', j'', m)) := fun h => hwo (heq.1 h)
      simp only [Prod.mk.injEq] at hne
      rw [ite_eq_right hwo]
      split_ifs with h1 h2
      · exact absurd ⟨Fin.ext h2.symm, h1.1.symm, h1.2.1.symm, h1.2.2.symm⟩ hne
      · rfl
      · rfl

/-- For `g` monic of degree `d`, `∑_i y^0 φ^0_ii` is a left identity. -/
theorem one_mul {K : Type*} [Field K] {g : K[X]} {d r : ℕ} {parts : Fin r → ℕ} (hmon : g.Monic)
    (hdeg : g.natDegree = d) (x : PrimaryMatrixCentralizerAlgebras K g d r parts) :
    one K g d r parts * x = x := by
  refine StructAlg.ext fun o => ?_
  rw [StructAlg.mul_apply, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_tensor_one_left hmon hdeg, ite_mul, _root_.one_mul, zero_mul]
  exact (Finset.sum_ite_eq' Finset.univ o _).trans (ite_eq_left (Finset.mem_univ o))

/-- For `g` monic of degree `d`, `∑_i y^0 φ^0_ii` is a right identity. -/
theorem mul_one {K : Type*} [Field K] {g : K[X]} {d r : ℕ} {parts : Fin r → ℕ} (hmon : g.Monic)
    (hdeg : g.natDegree = d) (x : PrimaryMatrixCentralizerAlgebras K g d r parts) :
    x * one K g d r parts = x := by
  refine StructAlg.ext fun o => ?_
  rw [StructAlg.mul_apply]
  have h : ∀ w w', tensor K g d r parts w w' o * x w * one K g d r parts w' =
      x w * (tensor K g d r parts w w' o * one K g d r parts w') := fun _ _ => by ring
  simp_rw [h, ← Finset.mul_sum, sum_tensor_one_right hmon hdeg, mul_ite, _root_.mul_one,
    mul_zero]
  exact (Finset.sum_ite_eq' Finset.univ o _).trans (ite_eq_left (Finset.mem_univ o))

/-- The centralizer algebra is unital for every `g` monic of degree `d`, with the identity
`∑_i y^0 φ^0_ii`. -/
theorem isUnital (K : Type*) [Field K] {g : K[X]} {d : ℕ} (hmon : g.Monic) (hdeg : g.natDegree = d)
    (r : ℕ) (parts : Fin r → ℕ) :
    Properties.IsUnital (PrimaryMatrixCentralizerAlgebras K g d r parts) :=
  ⟨⟨one K g d r parts, fun x => ⟨one_mul hmon hdeg x, mul_one hmon hdeg x⟩⟩⟩

/-- The ring structure of the centralizer algebra for `g` monic of degree `d`, with the identity
`∑_i y^0 φ^0_ii` and the product of the algebra. -/
noncomputable abbrev ring (K : Type*) [Field K] {g : K[X]} {d : ℕ} (hmon : g.Monic)
    (hdeg : g.natDegree = d) (r : ℕ) (parts : Fin r → ℕ) :
    Ring (PrimaryMatrixCentralizerAlgebras K g d r parts) :=
  StructAlg.ring (one K g d r parts) (one_mul hmon hdeg) (mul_one hmon hdeg)
    (isAssociative_iff.1 (isAssociative K hmon hdeg r parts))

/-- The centralizer algebra is not local for `r ≥ 2`, positive parts `λ_1, λ_2`, and `g` monic of
degree `d ≥ 1`: the basis element `φ^0_11` is an idempotent other than `0` and `1`. -/
theorem not_isLocal {r : ℕ} (hr : 2 ≤ r) (K : Type*) [Field K] {g : K[X]} {d : ℕ} (hd : 0 < d)
    (hmon : g.Monic) (hdeg : g.natDegree = d) {parts : Fin r → ℕ}
    (h0 : 0 < parts ⟨0, by omega⟩) (h1 : 0 < parts ⟨1, by omega⟩) :
    letI := ring K hmon hdeg r parts
    ¬IsLocal (PrimaryMatrixCentralizerAlgebras K g d r parts) := by
  let _ := ring K hmon hdeg r parts
  obtain ⟨x, hx⟩ := List.get_of_mem (mem_indices (parts := parts) (a := ⟨0, hd⟩)
    (i := ⟨0, by omega⟩) (j := ⟨0, by omega⟩) (k := 0) (by simp) (by simp; omega))
  obtain ⟨y, hy⟩ := List.get_of_mem (mem_indices (parts := parts) (a := ⟨0, hd⟩)
    (i := ⟨1, by omega⟩) (j := ⟨1, by omega⟩) (k := 0) (by simp) (by simp; omega))
  have hxy : x ≠ y := fun h => by
    rw [h, hy] at hx
    simp [Fin.ext_iff] at hx
  refine not_isLocal_of_isIdempotentElem
    (StructAlg.basis x : PrimaryMatrixCentralizerAlgebras K g d r parts)
    (StructAlg.ext fun o => ?_) (fun h => ?_) fun h => ?_
  · rw [StructAlg.basis_mul_basis_apply, StructAlg.basis_apply, tensor_eq_tupleTensor, hx]
    rcases hpo : (indices d r parts).get o with ⟨c, i, j, m⟩
    have heq : (indices d r parts).get x = (indices d r parts).get o ↔ x = o := get_eq_get_iff
    rw [hx, hpo] at heq
    simp only [tupleTensor, Nat.add_zero, true_and, X_pow_modByMonic_coeff hmon hdeg hd]
    by_cases hxo : x = o
    · have h := heq.2 hxo
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      simp [hxo]
    · have hne : ¬((⟨0, hd⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, 0) = (c, i, j, m)) :=
        fun h => hxo (heq.1 h)
      simp only [Prod.mk.injEq] at hne
      rw [ite_eq_right hxo]
      split_ifs with h1 h2
      · exact absurd ⟨Fin.ext h2.symm, h1.1.symm, h1.2.1.symm, h1.2.2.symm⟩ hne
      · rfl
      · rfl
  · have := congrFun h x
    rw [StructAlg.basis_apply, ite_eq_left rfl] at this
    exact one_ne_zero this
  · have := congrFun h y
    rw [StructAlg.basis_apply, ite_eq_right hxy] at this
    have h1 : (1 : PrimaryMatrixCentralizerAlgebras K g d r parts) y = 1 := by
      show oneTuple K ((indices d r parts).get y) = 1
      rw [hy]
      simp [oneTuple]
    rw [h1] at this
    exact zero_ne_one this

/-! ### Locality for one elementary divisor -/

/-- The coordinate of `x` at the tuple `p`, which is `x_w` when `p` indexes the basis element `w`
and `0` when `p` indexes none. -/
noncomputable def tup {K : Type*} [Field K] {g : K[X]} {d r : ℕ} {parts : Fin r → ℕ}
    (x : PrimaryMatrixCentralizerAlgebras K g d r parts) (p : Fin d × Fin r × Fin r × ℕ) : K :=
  ∑ w, if (indices d r parts).get w = p then x w else 0

/-- The coordinate at the tuple of a basis index is the coordinate at that index. -/
theorem tup_get {K : Type*} [Field K] {g : K[X]} {d r : ℕ} {parts : Fin r → ℕ}
    (x : PrimaryMatrixCentralizerAlgebras K g d r parts) (w : Fin (indices d r parts).length) :
    tup x ((indices d r parts).get w) = x w := by
  rw [tup, Finset.sum_eq_single w (fun w' _ hw' => by rw [ite_eq_right (fun h =>
    hw' (get_eq_get_iff.1 h))]) (by simp), ite_eq_left rfl]

/-- Products raise the level `k` of the basis elements `y^a φ^k_ij`: if `x` vanishes below level
`p` and `y` below level `q`, then `xy` vanishes below level `p + q`. -/
theorem mul_apply_eq_zero_of_level {K : Type*} [Field K] {g : K[X]} {d r : ℕ}
    {parts : Fin r → ℕ} {x y : PrimaryMatrixCentralizerAlgebras K g d r parts} {p q : ℕ}
    (hx : ∀ w, ((indices d r parts).get w).2.2.2 < p → x w = 0)
    (hy : ∀ w, ((indices d r parts).get w).2.2.2 < q → y w = 0) (o : Fin (indices d r parts).length)
    (ho : ((indices d r parts).get o).2.2.2 < p + q) : (x * y) o = 0 := by
  rw [StructAlg.mul_apply]
  refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun w' _ => ?_
  by_cases h : tensor K g d r parts w w' o = 0
  · rw [h, zero_mul, zero_mul]
  · have hc := tupleTensor_ne_zero h
    by_cases hw : ((indices d r parts).get w).2.2.2 < p
    · rw [hx w hw, mul_zero, zero_mul]
    · rw [hy w' (by omega), mul_zero]

/-- For `g` monic irreducible of degree `d`, one elementary divisor with exponent `λ_1 ≥ 1`, and
`L := K[y]/(g)`, the centralizer algebra is local: it is `L[t]/(t^{λ_1})`, in which an element
whose constant term `ε(x) ∈ L` is not zero is a unit plus a nilpotent element. -/
theorem isLocal {r : ℕ} (hr0 : 0 < r) (hr : r ≤ 1) (K : Type*) [Field K] {g : K[X]} {d : ℕ}
    (hg : Irreducible g) (hmon : g.Monic) (hdeg : g.natDegree = d) {parts : Fin r → ℕ}
    (hparts : ∀ i, 0 < parts i) :
    letI := ring K hmon hdeg r parts
    IsLocal (PrimaryMatrixCentralizerAlgebras K g d r parts) := by
  subst hdeg
  let _ := ring K hmon rfl r parts
  have : Fact (Irreducible g) := ⟨hg⟩
  have : Subsingleton (Fin r) := Fin.subsingleton_iff_le_one.2 hr
  let i₀ : Fin r := ⟨0, hr0⟩
  have hi : ∀ i : Fin r, i = i₀ := fun i => Subsingleton.elim i i₀
  have hd : 0 < g.natDegree := Irreducible.natDegree_pos hg
  let b : Module.Basis (Fin g.natDegree) K (AdjoinRoot g) := (AdjoinRoot.powerBasis' hmon).basis
  have hb : ∀ a : Fin g.natDegree, b a = AdjoinRoot.root g ^ (a : ℕ) := fun a =>
    (AdjoinRoot.powerBasis' hmon).basis_eq_pow a
  have hcoeff : ∀ (N : ℕ) (a : Fin g.natDegree), ((X ^ N : K[X]) %ₘ g).coeff a =
      b.repr (AdjoinRoot.root g ^ N) a := fun N a => by
    rw [← AdjoinRoot.mk_X, ← map_pow]
    show _ = (AdjoinRoot.powerBasisAux' hmon).repr _ a
    rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.modByMonicHom_mk]
  have hmem0 : ∀ a : Fin g.natDegree, (a, i₀, i₀, 0) ∈ indices g.natDegree r parts := fun a =>
    mem_indices_iff.2 ⟨by simp, hparts i₀⟩
  -- the constant term `ε(x)` and the embedding `s` of `L` at level `0`
  let ε : (PrimaryMatrixCentralizerAlgebras K g g.natDegree r parts) → AdjoinRoot g := fun x => ∑ a : Fin g.natDegree, tup x (a, i₀, i₀, 0) • b a
  let s : AdjoinRoot g → (PrimaryMatrixCentralizerAlgebras K g g.natDegree r parts) := fun β w =>
    if ((indices g.natDegree r parts).get w).2.2.2 = 0 then b.repr β ((indices g.natDegree r parts).get w).1 else 0
  have htup_sub : ∀ (x y : (PrimaryMatrixCentralizerAlgebras K g g.natDegree r parts)) p, tup (x - y) p = tup x p - tup y p := fun x y p => by
    unfold tup
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs
    · exact StructAlg.sub_apply x y w
    · exact (sub_zero 0).symm
  have hε_sub : ∀ x y : (PrimaryMatrixCentralizerAlgebras K g g.natDegree r parts), ε (x - y) = ε x - ε y := fun x y => by
    simp only [ε, htup_sub, sub_smul, Finset.sum_sub_distrib]
  have htup_mem : ∀ (x : (PrimaryMatrixCentralizerAlgebras K g g.natDegree r parts)) (a : Fin g.natDegree), ∃ w, (indices g.natDegree r parts).get w = (a, i₀, i₀, 0) ∧
      tup x (a, i₀, i₀, 0) = x w := fun x a => by
    obtain ⟨w, hw⟩ := List.get_of_mem (hmem0 a)
    exact ⟨w, hw, by rw [← hw, tup_get]⟩
  have hε_s : ∀ β, ε (s β) = β := fun β => by
    conv_rhs => rw [← b.sum_repr β]
    refine Finset.sum_congr rfl fun a _ => ?_
    obtain ⟨w, hw, h⟩ := htup_mem (s β) a
    rw [h]
    simp only [s, hw, ↓reduceIte]
  have hone1 : (1 : (PrimaryMatrixCentralizerAlgebras K g g.natDegree r parts)) = one K g g.natDegree r parts := rfl
  have hone : ∀ w, (1 : (PrimaryMatrixCentralizerAlgebras K g g.natDegree r parts)) w = oneTuple K ((indices g.natDegree r parts).get w) := fun w => by rw [hone1]; rfl
  have hε_one : ε 1 = 1 := by
    rw [show (1 : AdjoinRoot g) = b ⟨0, hd⟩ by rw [hb]; rfl]
    refine (Finset.sum_eq_single ⟨0, hd⟩ (fun a _ ha => ?_) (by simp)).trans ?_
    · obtain ⟨w, hw, h⟩ := htup_mem 1 a
      have : (a : ℕ) ≠ 0 := fun h' => ha (Fin.ext h')
      rw [h, hone, hw]
      simp [oneTuple, this]
    · obtain ⟨w, hw, h⟩ := htup_mem 1 ⟨0, hd⟩
      rw [h, hone, hw]
      simp [oneTuple]
  -- the level-0 part of an element with `ε(x) = 0` vanishes, so the element is nilpotent
  have hli := b.linearIndependent
  have hlevel0 : ∀ x : (PrimaryMatrixCentralizerAlgebras K g g.natDegree r parts), ε x = 0 → ∀ w, ((indices g.natDegree r parts).get w).2.2.2 < 1 → x w = 0 := fun x hx w hw => by
    have h0 := Fintype.linearIndependent_iff.1 hli (fun a => tup x (a, i₀, i₀, 0)) hx
    rcases hpw : (indices g.natDegree r parts).get w with ⟨a, i, j, k⟩
    rw [hpw] at hw
    simp only at hw
    have h1 := tup_get x w
    rw [hpw, hi i, hi j, show k = 0 by omega] at h1
    exact h1.symm.trans (h0 a)
  have hnil : ∀ x : (PrimaryMatrixCentralizerAlgebras K g g.natDegree r parts), ε x = 0 → IsNilpotent x := fun x hx => by
    have hpow : ∀ j, ∀ w, ((indices g.natDegree r parts).get w).2.2.2 < j + 1 → (x ^ (j + 1)) w = 0 := by
      intro j
      induction j with
      | zero => simpa using hlevel0 x hx
      | succ j ih =>
        intro w hw
        rw [pow_succ]
        exact mul_apply_eq_zero_of_level ih (hlevel0 x hx) w hw
    refine ⟨parts i₀, StructAlg.ext fun w => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, parts i₀ = j + 1 := ⟨parts i₀ - 1, by have := hparts i₀; omega⟩
    rw [hj]
    have hw := mem_indices_iff.1 (List.get_mem (indices g.natDegree r parts) w)
    rw [hi ((indices g.natDegree r parts).get w).2.1] at hw
    exact hpow j w (by omega)
  -- the embedding `s` is multiplicative
  have hs_mul : ∀ β γ, s β * s γ = s (β * γ) := fun β γ => by
    let st : AdjoinRoot g → Fin g.natDegree × Fin r × Fin r × ℕ → K := fun β p =>
      if p.2.2.2 = 0 then b.repr β p.1 else 0
    have hsupp : ∀ (β : AdjoinRoot g) (p : Fin g.natDegree × Fin r × Fin r × ℕ), st β p ≠ 0 →
        p.2 = (i₀, i₀, 0) := fun β p hp => by
      have hk : p.2.2.2 = 0 := by
        by_contra h
        exact hp (by simp only [st, h, ↓reduceIte])
      exact Prod.ext (hi _) (Prod.ext (hi _) hk)
    refine StructAlg.ext fun o => ?_
    change ∑ w, ∑ w', tupleTensor K g ((indices g.natDegree r parts).get w)
        ((indices g.natDegree r parts).get w') ((indices g.natDegree r parts).get o) *
        st β ((indices g.natDegree r parts).get w) * st γ ((indices g.natDegree r parts).get w') =
      st (β * γ) ((indices g.natDegree r parts).get o)
    have inner : ∀ w, ∑ w', tupleTensor K g ((indices g.natDegree r parts).get w)
        ((indices g.natDegree r parts).get w') ((indices g.natDegree r parts).get o) *
        st β ((indices g.natDegree r parts).get w) * st γ ((indices g.natDegree r parts).get w') =
        ∑ b' : Fin g.natDegree, tupleTensor K g ((indices g.natDegree r parts).get w) (b', i₀, i₀, 0)
          ((indices g.natDegree r parts).get o) * st β ((indices g.natDegree r parts).get w) *
          st γ (b', i₀, i₀, 0) := fun w =>
      sum_indices (F := fun p => tupleTensor K g ((indices g.natDegree r parts).get w) p
          ((indices g.natDegree r parts).get o) * st β ((indices g.natDegree r parts).get w) *
          st γ p) (fun p hp => hsupp γ p (right_ne_zero_of_mul hp)) (by simp) (hparts i₀)
    have outer : ∑ w, ∑ b' : Fin g.natDegree, tupleTensor K g
        ((indices g.natDegree r parts).get w) (b', i₀, i₀, 0)
        ((indices g.natDegree r parts).get o) * st β ((indices g.natDegree r parts).get w) *
        st γ (b', i₀, i₀, 0) =
        ∑ a : Fin g.natDegree, ∑ b' : Fin g.natDegree, tupleTensor K g (a, i₀, i₀, 0)
          (b', i₀, i₀, 0) ((indices g.natDegree r parts).get o) * st β (a, i₀, i₀, 0) *
          st γ (b', i₀, i₀, 0) :=
      sum_indices (F := fun p => ∑ b' : Fin g.natDegree, tupleTensor K g p (b', i₀, i₀, 0)
          ((indices g.natDegree r parts).get o) * st β p * st γ (b', i₀, i₀, 0))
        (fun p hp => hsupp β p (fun h => hp (Finset.sum_eq_zero fun b' _ => by
          rw [h, mul_zero, zero_mul]))) (by simp) (hparts i₀)
    rw [Finset.sum_congr rfl fun w _ => inner w, outer]
    rcases hpo : (indices g.natDegree r parts).get o with ⟨c, i, j, m⟩
    obtain rfl := hi i
    obtain rfl := hi j
    by_cases hm : m = 0
    · subst hm
      simp only [st, tupleTensor, and_self, Nat.add_zero, ↓reduceIte]
      have key : b.repr (β * γ) c = ∑ a, ∑ b', b.repr β a * b.repr γ b' *
          b.repr (b a * b b') c := by
        conv_lhs => rw [← b.sum_repr β, ← b.sum_repr γ, Finset.sum_mul_sum]
        simp only [smul_mul_smul_comm, map_sum, map_smul, Finsupp.finsetSum_apply,
          Finsupp.smul_apply, smul_eq_mul]
      rw [key]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => ?_
      rw [hb, hb, ← pow_add, ← hcoeff]
      ring
    · simp [st, tupleTensor, hm]
  have hs_one : s 1 = 1 := by
    refine StructAlg.ext fun w => ?_
    rw [hone]
    rcases hpw : (indices g.natDegree r parts).get w with ⟨a, i, j, k⟩
    simp only [s, hpw, oneTuple, hi i, hi j, true_and]
    rw [show (1 : AdjoinRoot g) = b ⟨0, hd⟩ by rw [hb]; rfl, Module.Basis.repr_self]
    by_cases hk : k = 0
    · by_cases ha : (a : ℕ) = 0
      · obtain rfl : a = ⟨0, hd⟩ := Fin.ext ha
        simp [hk]
      · have hne : a ≠ ⟨0, hd⟩ := fun h => ha (by rw [h])
        rw [Finsupp.single_apply, ite_eq_right (Ne.symm hne)]
        simp [ha]
    · simp [hk]
  have hunit : ∀ x : (PrimaryMatrixCentralizerAlgebras K g g.natDegree r parts), ε x ≠ 0 → IsUnit x := fun x hx => by
    have hu : IsUnit (s (ε x)) := ⟨⟨s (ε x), s (ε x)⁻¹, by rw [hs_mul, mul_inv_cancel₀ hx, hs_one],
      by rw [hs_mul, inv_mul_cancel₀ hx, hs_one]⟩, rfl⟩
    have hn := hnil (x - s (ε x)) (by rw [hε_sub, hε_s, sub_self])
    have := hn.isUnit_add_left_of_commute hu
      (isCommutative_iff.1 (isCommutative hr K g g.natDegree parts) _ _)
    rwa [add_sub_cancel] at this
  have : Nontrivial (PrimaryMatrixCentralizerAlgebras K g g.natDegree r parts) := ⟨⟨1, 0, fun h => by
    have := congrArg ε h
    rw [hε_one] at this
    simp [ε, tup] at this⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  by_cases hx : ε x = 0
  · exact Or.inr (hunit _ (by rw [hε_sub, hε_one, hx, sub_zero]; exact one_ne_zero))
  · exact Or.inl (hunit x hx)

end PrimaryMatrixCentralizerAlgebras

end Catalogue
