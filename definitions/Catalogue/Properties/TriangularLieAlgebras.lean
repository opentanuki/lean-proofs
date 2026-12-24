import Catalogue.TriangularLieAlgebras
import Catalogue.Properties.Support.Lie

/-! The properties of the Lie algebras `𝔱_n(F)` of upper triangular matrices that the record
O000212 asserts: the strictly upper triangular matrices `𝔫_n(F)` (`strict` true) and the trace-zero
upper triangular matrices `𝔟_n(F)` (`strict` false).

The positions `(i, j)` with `i < j < n` are listed without repetition, `n(n - 1)/2` of them
(`mem_pairs`, `nodup_pairs`, `length_pairs`). Every basis matrix `B_a` is upper triangular
(`basisMatrix_upper`), so every commutator `[B_a, B_b]` is strictly upper triangular, and every
strictly upper triangular matrix is the combination of the basis matrices with its coordinates
(`sum_coord_smul_basisMat`); the coordinates of the basis matrices are the Kronecker delta
(`coord_basisMat`). Hence the structure constants express the commutators of the basis matrices,
and the map `x ↦ ∑ a, x_a B_a` to the matrices is injective and carries the bracket to the
commutator `XY - YX`.

* For every `n`, both choices of `strict`, and every field `F`, the bracket is a Lie bracket
  (`isLie`).
* For `strict` true, every basis matrix is strictly upper triangular, so every product of `n + 1`
  elements vanishes, and `𝔫_n(F)` is a nilpotent Lie algebra (`isNilpotentLie`); the module declares
  the Lie ring and Lie algebra structures on `𝔱_n(F)` (`instLieRing`, `instLieAlgebra`), which the
  definition leaves out because it does not prove the Jacobi identity. -/

namespace Catalogue

open OpenTanuki Properties

namespace TriangularLieAlgebras

variable {n : ℕ}

/-- The positions listed are the `(i, j)` with `i < j < n`. -/
theorem mem_pairs {p : ℕ × ℕ} : p ∈ pairs n ↔ p.1 < p.2 ∧ p.2 < n := by
  obtain ⟨i, j⟩ := p
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, _, b, ⟨hb, hab⟩, rfl, rfl⟩
    exact ⟨hab, hb⟩
  · rintro ⟨hij, hj⟩
    exact ⟨i, by omega, j, ⟨hj, hij⟩, rfl, rfl⟩

/-- The positions are listed without repetition. -/
theorem nodup_pairs (n : ℕ) : (pairs n).Nodup := by
  unfold pairs
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_range.filter _).map fun a b h => by simpa using h, ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun i _ j _ hij => ?_
  simp only [Function.onFun]
  intro p hp hq
  simp only [List.mem_map, List.mem_filter] at hp hq
  obtain ⟨_, _, rfl⟩ := hp
  obtain ⟨_, _, h⟩ := hq
  exact hij (congrArg Prod.fst h).symm

/-- There are `n(n - 1)/2` positions. -/
theorem length_pairs (n : ℕ) : (pairs n).length = n * (n - 1) / 2 := by
  rw [← List.toFinset_card_of_nodup (nodup_pairs n)]
  have hset : (pairs n).toFinset = (Finset.range n).offDiag.filter fun p => p.1 < p.2 := by
    ext ⟨i, j⟩
    simp only [List.mem_toFinset, mem_pairs, Finset.mem_filter, Finset.mem_offDiag,
      Finset.mem_range]
    omega
  have hswap : ((Finset.range n).offDiag.filter fun p => p.2 < p.1).card =
      ((Finset.range n).offDiag.filter fun p => p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ => p.swap) (fun p hp => ?_) (fun p _ q _ h => by simpa using h)
      (fun q hq => ⟨q.swap, ?_, by simp⟩)
    · simp only [Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      simp only [Prod.fst_swap, Prod.snd_swap]
      exact ⟨⟨hp.1.2.1, hp.1.1, Ne.symm hp.1.2.2⟩, hp.2⟩
    · simp only [Finset.mem_filter, Finset.mem_offDiag] at hq ⊢
      simp only [Prod.fst_swap, Prod.snd_swap]
      exact ⟨⟨hq.1.2.1, hq.1.1, Ne.symm hq.1.2.2⟩, hq.2⟩
  have hsplit : ((Finset.range n).offDiag.filter fun p => p.1 < p.2).card +
      ((Finset.range n).offDiag.filter fun p => p.2 < p.1).card = n * n - n := by
    rw [← Finset.card_union_of_disjoint]
    · have : ((Finset.range n).offDiag.filter fun p => p.1 < p.2) ∪
          ((Finset.range n).offDiag.filter fun p => p.2 < p.1) = (Finset.range n).offDiag := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro h; rcases lt_or_gt_of_ne h.2.2 with h' | h'
          · exact Or.inl ⟨h, h'⟩
          · exact Or.inr ⟨h, h'⟩
      rw [this, Finset.offDiag_card, Finset.card_range]
    · rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact lt_asymm h1 h2
  rw [hset]
  rw [hswap] at hsplit
  have : n * n - n = n * (n - 1) := by rw [Nat.mul_sub_one]
  omega

variable {R : Type*} [CommRing R]

/-- The position at an index below `n(n - 1)/2` is listed. -/
private theorem getD_mem {a : ℕ} (ha : a < n * (n - 1) / 2) :
    (pairs n).getD a (0, 0) ∈ pairs n := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_pairs]; exact ha),
    Option.getD_some]
  exact List.getElem_mem _

/-- The position at an index below `n(n - 1)/2` has `i < j < n`. -/
private theorem getD_lt {a : ℕ} (ha : a < n * (n - 1) / 2) :
    ((pairs n).getD a (0, 0)).1 < ((pairs n).getD a (0, 0)).2 ∧ ((pairs n).getD a (0, 0)).2 < n :=
  mem_pairs.mp (getD_mem ha)

/-- Distinct indices below `n(n - 1)/2` give distinct positions. -/
private theorem getD_injective {a b : ℕ} (ha : a < n * (n - 1) / 2) (hb : b < n * (n - 1) / 2)
    (h : (pairs n).getD a (0, 0) = (pairs n).getD b (0, 0)) : a = b := by
  have ha' : a < (pairs n).length := by rw [length_pairs]; exact ha
  have hb' : b < (pairs n).length := by rw [length_pairs]; exact hb
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha', Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb', Option.getD_some] at h
  exact (nodup_pairs n).getElem_inj_iff.mp h

/-- The entry of a matrix at a position inside it. -/
private theorem entry_eq (M : Matrix (Fin n) (Fin n) R) {i j : ℕ} (hi : i < n) (hj : j < n) :
    entry M i j = M ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [entry, Finset.sum_eq_single ⟨i, hi⟩ (fun r _ hr => Finset.sum_eq_zero fun s _ => by
    rw [ite_eq_right fun h => hr (Fin.ext h.1)]) (by simp)]
  rw [Finset.sum_eq_single ⟨j, hj⟩ (fun s _ hs => by
    rw [ite_eq_right fun h => hs (Fin.ext h.2)]) (by simp)]
  simp

/-- The entry of a matrix at a position outside it is `0`. -/
private theorem entry_eq_zero (M : Matrix (Fin n) (Fin n) R) {i j : ℕ} (h : ¬ (i < n ∧ j < n)) :
    entry M i j = 0 :=
  Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
    ite_eq_right fun (h' : (r : ℕ) = i ∧ (s : ℕ) = j) => h ⟨h'.1 ▸ r.2, h'.2 ▸ s.2⟩

/-- Entries of a sum. -/
private theorem entry_add (M N : Matrix (Fin n) (Fin n) R) (i j : ℕ) :
    entry (M + N) i j = entry M i j + entry N i j := by
  simp only [entry, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
    split_ifs <;> simp

/-- Entries of a multiple. -/
private theorem entry_smul (c : R) (M : Matrix (Fin n) (Fin n) R) (i j : ℕ) :
    entry (c • M) i j = c * entry M i j := by
  simp only [entry, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
    split_ifs <;> simp

/-- Entries of a difference. -/
private theorem entry_sub (M N : Matrix (Fin n) (Fin n) R) (i j : ℕ) :
    entry (M - N) i j = entry M i j - entry N i j := by
  simp only [entry, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
    split_ifs <;> simp

/-- Coordinates of a sum. -/
private theorem coord_add (c : ℕ) (M N : Matrix (Fin n) (Fin n) R) :
    coord c (M + N) = coord c M + coord c N := by
  unfold coord
  split_ifs
  · exact entry_add M N _ _
  · simp only [entry_add, Finset.sum_add_distrib]

/-- Coordinates of a multiple. -/
private theorem coord_smul (c : ℕ) (r : R) (M : Matrix (Fin n) (Fin n) R) :
    coord c (r • M) = r * coord c M := by
  unfold coord
  split_ifs
  · exact entry_smul r M _ _
  · simp only [entry_smul, Finset.mul_sum]

/-- Coordinates of a combination. -/
private theorem coord_sum {ι : Type*} (c : ℕ) (s : Finset ι) (g : ι → R)
    (M : ι → Matrix (Fin n) (Fin n) R) :
    coord c (∑ a ∈ s, g a • M a) = ∑ a ∈ s, g a * coord c (M a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := coord_smul (n := n) c (0 : R) 0
    simp only [zero_smul, zero_mul] at h0
    simpa using h0
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coord_add, coord_smul, ih]

/-- The number of positions plus `n - 1` is the dimension of `𝔟_n`. -/
private theorem dim_false : dim n false = n * (n - 1) / 2 + (n - 1) := by
  rcases n with _ | k
  · rfl
  · have e : (k + 1) * (k + 1 + 1) = (k + 1) * (k + 1 - 1) + (k + 1) * 2 := by
      rw [Nat.add_sub_cancel]; ring
    simp only [dim, Bool.false_eq_true, ↓reduceIte, e,
      Nat.add_mul_div_right _ _ (show 0 < 2 by norm_num)]
    omega

/-- The dimension is at least the number of positions. -/
private theorem le_dim (strict : Bool) : n * (n - 1) / 2 ≤ dim n strict := by
  cases strict
  · rw [dim_false]; omega
  · simp [dim]

/-- Every basis matrix is upper triangular. -/
theorem basisMat_upper (a : ℕ) (r s : Fin n) (hrs : s < r) : basisMat n R a r s = 0 := by
  unfold basisMat
  split_ifs with ha
  · have := getD_lt (n := n) ha
    simp only [unitMat]
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    rw [Fin.lt_def] at hrs
    omega
  · simp only [Matrix.sub_apply, unitMat]
    rw [ite_eq_right, ite_eq_right, sub_zero] <;> rintro ⟨h1, h2⟩ <;> rw [Fin.lt_def] at hrs <;>
      omega

/-- The basis matrices at the indices below `n(n - 1)/2` are strictly upper triangular. -/
theorem basisMat_strictUpper {a : ℕ} (ha : a < n * (n - 1) / 2) (r s : Fin n) (hrs : s ≤ r) :
    basisMat n R a r s = 0 := by
  have := getD_lt (n := n) ha
  simp only [basisMat, ha, ↓reduceIte, unitMat]
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  rw [Fin.le_def] at hrs
  omega

/-- The commutator of two upper triangular matrices is strictly upper triangular. -/
theorem comm_strictUpper (U V : Matrix (Fin n) (Fin n) R) (hU : ∀ r s, s < r → U r s = 0)
    (hV : ∀ r s, s < r → V r s = 0) (r s : Fin n) (hrs : s ≤ r) : (U * V - V * U) r s = 0 := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, sub_eq_zero]
  rcases lt_or_eq_of_le hrs with h | h
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero] <;> intro k _
    · by_cases hk : k < r
      · rw [hV r k hk, zero_mul]
      · rw [hU k s (lt_of_lt_of_le h (not_lt.mp hk)), mul_zero]
    · by_cases hk : k < r
      · rw [hU r k hk, zero_mul]
      · rw [hV k s (lt_of_lt_of_le h (not_lt.mp hk)), mul_zero]
  · subst h
    rw [Finset.sum_eq_single s (fun k _ hk => by
      rcases lt_or_gt_of_ne hk with h' | h'
      · rw [hU s k h', zero_mul]
      · rw [hV k s h', mul_zero]) (by simp)]
    rw [Finset.sum_eq_single s (fun k _ hk => by
      rcases lt_or_gt_of_ne hk with h' | h'
      · rw [hV s k h', zero_mul]
      · rw [hU k s h', mul_zero]) (by simp)]
    ring

/-- The coordinate of a matrix at an index below `n(n - 1)/2` is its entry at the position. -/
private theorem coord_of_lt (M : Matrix (Fin n) (Fin n) R) {c : ℕ} (hc : c < n * (n - 1) / 2) :
    coord c M = entry M ((pairs n).getD c (0, 0)).1 ((pairs n).getD c (0, 0)).2 := by
  simp only [coord, hc, ↓reduceIte]

/-- The coordinate of a matrix at an index `n(n - 1)/2 + t` is the sum of its first `t + 1`
diagonal entries. -/
private theorem coord_of_ge (M : Matrix (Fin n) (Fin n) R) {c : ℕ} (hc : n * (n - 1) / 2 ≤ c) :
    coord c M = ∑ l ∈ Finset.range (c - n * (n - 1) / 2 + 1), entry M l l := by
  simp only [coord, show ¬ c < n * (n - 1) / 2 by omega, ↓reduceIte]

/-- The basis matrix at an index below `n(n - 1)/2` is the matrix unit at the position. -/
private theorem basisMat_of_lt {a : ℕ} (ha : a < n * (n - 1) / 2) :
    basisMat n R a = unitMat n R ((pairs n).getD a (0, 0)).1 ((pairs n).getD a (0, 0)).2 := by
  simp only [basisMat, ha, ↓reduceIte]

/-- The basis matrix at an index `n(n - 1)/2 + t` is `E_tt - E_{t+1,t+1}`. -/
private theorem basisMat_of_ge {a : ℕ} (ha : n * (n - 1) / 2 ≤ a) :
    basisMat n R a = unitMat n R (a - n * (n - 1) / 2) (a - n * (n - 1) / 2) -
      unitMat n R (a - n * (n - 1) / 2 + 1) (a - n * (n - 1) / 2 + 1) := by
  simp only [basisMat, show ¬ a < n * (n - 1) / 2 by omega, ↓reduceIte]

/-- Entries of a matrix unit. -/
private theorem entry_unitMat (i j k l : ℕ) :
    entry (unitMat n R i j) k l = if k = i ∧ l = j ∧ k < n ∧ l < n then 1 else 0 := by
  by_cases h : k < n ∧ l < n
  · rw [entry_eq _ h.1 h.2, unitMat]
    simp only [h, and_true]
  · rw [entry_eq_zero _ h, ite_eq_right]
    rintro ⟨rfl, rfl, h1, h2⟩
    exact h ⟨h1, h2⟩

/-- Every strictly upper triangular matrix is the combination of the basis matrices with its
coordinates. -/
theorem sum_coord_smul_basisMat (strict : Bool) (M : Matrix (Fin n) (Fin n) R)
    (hM : ∀ r s, s ≤ r → M r s = 0) :
    ∑ c : Fin (dim n strict), coord (c : ℕ) M • basisMat n R c = M := by
  rw [Fin.sum_univ_eq_sum_range (fun c => coord c M • basisMat n R c) (dim n strict)]
  obtain ⟨e, he⟩ : ∃ e, dim n strict = n * (n - 1) / 2 + e :=
    ⟨dim n strict - n * (n - 1) / 2, by have := le_dim (n := n) strict; omega⟩
  rw [he, Finset.sum_range_add]
  have h2 : ∑ t ∈ Finset.range e, coord (n * (n - 1) / 2 + t) M • basisMat n R
      (n * (n - 1) / 2 + t) = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [coord_of_ge M (Nat.le_add_right _ _), Finset.sum_eq_zero, zero_smul]
    intro l _
    by_cases hl : l < n
    · rw [entry_eq M hl hl]
      exact hM _ _ le_rfl
    · exact entry_eq_zero M (by omega)
  rw [h2, add_zero]
  ext r s
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ c ∈ Finset.range (n * (n - 1) / 2), coord c M * basisMat n R c r s =
      if (pairs n).getD c (0, 0) = ((r : ℕ), (s : ℕ)) then M r s else 0 := by
    intro c hc
    rw [Finset.mem_range] at hc
    rw [coord_of_lt M hc, basisMat_of_lt hc, unitMat]
    by_cases hp : (pairs n).getD c (0, 0) = ((r : ℕ), (s : ℕ))
    · rw [hp, ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩, mul_one, entry_eq M r.2 s.2]
    · rw [ite_eq_right hp, ite_eq_right, mul_zero]
      rintro ⟨h1, h2⟩
      exact hp (Prod.ext h1.symm h2.symm)
  rw [Finset.sum_congr rfl hterm]
  by_cases hrs : (r : ℕ) < s
  · obtain ⟨c₀, hc₀, hget⟩ := List.getElem_of_mem (mem_pairs.mpr ⟨hrs, s.2⟩ :
      ((r : ℕ), (s : ℕ)) ∈ pairs n)
    have hc₀' : c₀ < n * (n - 1) / 2 := by rw [← length_pairs]; exact hc₀
    have hgd : (pairs n).getD c₀ (0, 0) = ((r : ℕ), (s : ℕ)) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc₀, Option.getD_some, hget]
    rw [Finset.sum_eq_single c₀ (fun c hc hne => ite_eq_right fun h =>
      hne (getD_injective (Finset.mem_range.mp hc) hc₀' (h.trans hgd.symm)))
      (fun h => absurd (Finset.mem_range.mpr hc₀') h), ite_eq_left hgd]
  · rw [hM r s (by rw [Fin.le_def]; omega)]
    refine Finset.sum_eq_zero fun c hc => ite_eq_right fun h => ?_
    have := getD_lt (n := n) (Finset.mem_range.mp hc)
    rw [h] at this
    exact hrs this.1

/-- The coordinates of the basis matrices are the Kronecker delta. -/
theorem coord_basisMat (strict : Bool) (a c : Fin (dim n strict)) :
    coord (c : ℕ) (basisMat n R a) = if c = a then 1 else 0 := by
  have hdim : (dim n strict) ≤ n * (n - 1) / 2 + (n - 1) := by
    cases strict
    · rw [dim_false]
    · simp [dim]
  by_cases hc : (c : ℕ) < n * (n - 1) / 2 <;> by_cases ha : (a : ℕ) < n * (n - 1) / 2
  · have hpc := getD_lt (n := n) hc
    rw [coord_of_lt _ hc, basisMat_of_lt ha, entry_unitMat]
    by_cases hca : c = a
    · subst hca
      rw [ite_eq_left ⟨rfl, rfl, hpc.1.trans hpc.2, hpc.2⟩, ite_eq_left rfl]
    · rw [ite_eq_right hca, ite_eq_right]
      rintro ⟨h1, h2, -, -⟩
      exact hca (Fin.ext (getD_injective hc ha (Prod.ext h1 h2)))
  · have hpc := getD_lt (n := n) hc
    rw [coord_of_lt _ hc, basisMat_of_ge (not_lt.mp ha), entry_sub, entry_unitMat, entry_unitMat,
      ite_eq_right fun (hca : c = a) => ha (hca ▸ hc)]
    rw [ite_eq_right, ite_eq_right, sub_zero] <;> rintro ⟨h1, h2, -, -⟩ <;> omega
  · have hpa := getD_lt (n := n) ha
    rw [coord_of_ge _ (not_lt.mp hc), basisMat_of_lt ha,
      ite_eq_right fun (hca : c = a) => hc (hca ▸ ha)]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [entry_unitMat, ite_eq_right]
    rintro ⟨h1, h2, -, -⟩
    omega
  · rw [coord_of_ge _ (not_lt.mp hc), basisMat_of_ge (not_lt.mp ha)]
    set t := (a : ℕ) - n * (n - 1) / 2
    set t' := (c : ℕ) - n * (n - 1) / 2
    have ht : t + 1 < n := by have := a.2; omega
    have ht' : t' + 1 < n := by have := c.2; omega
    have hterm : ∀ l ∈ Finset.range (t' + 1), entry (unitMat n R t t - unitMat n R (t + 1) (t + 1))
        l l = (if l = t then 1 else 0) - (if l = t + 1 then 1 else 0) := by
      intro l hl
      rw [Finset.mem_range] at hl
      rw [entry_sub, entry_unitMat, entry_unitMat]
      simp only [show l < n by omega, and_true]
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_range]
    by_cases hca : c = a
    · subst hca
      have htt : t = t' := rfl
      rw [ite_eq_left (by omega), ite_eq_right (by omega), sub_zero, ite_eq_left rfl]
    · have htt : t ≠ t' := fun h => hca (Fin.ext (by omega))
      rw [ite_eq_right hca]
      split_ifs <;> first | omega | simp

/-- The structure constants express the commutators of the basis matrices. -/
theorem tensor_commutator (strict : Bool) (a b : Fin (dim n strict)) :
    ∑ c, tensor n strict R a b c • basisMat n R c =
      basisMat n R a * basisMat n R b - basisMat n R b * basisMat n R a :=
  sum_coord_smul_basisMat strict _
    (comm_strictUpper _ _ (basisMat_upper (R := R) a) (basisMat_upper (R := R) b))

/-- The basis matrices are linearly independent over every commutative ring. -/
theorem basisMat_linearIndependent (strict : Bool) :
    LinearIndependent R (fun a : Fin (dim n strict) => basisMat n R a) := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  intro g h hgh
  funext k
  have key : ∀ g : Fin (dim n strict) → R,
      coord (k : ℕ) (Fintype.linearCombination R (fun a : Fin (dim n strict) => basisMat n R a) g)
        = g k := by
    intro g
    rw [Fintype.linearCombination_apply, coord_sum]
    simp only [coord_basisMat, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  rw [← key g, ← key h, hgh]

variable {F : Type*} [Field F]

/-- The bracket of `𝔱_n(F)` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie (n : ℕ) (strict : Bool) (F : Type*) [Field F] :
    IsLie (TriangularLieAlgebras n strict F) :=
  isLie_of_commutator (StructAlg.combination fun a : Fin (dim n strict) =>
    basisMat n F a).toAddMonoidHom
    (StructAlg.combination_injective (basisMat_linearIndependent strict))
    (StructAlg.combination_mul _ (tensor_commutator strict))

/-- `𝔱_n(F)` is a Lie ring whose bracket is its product. -/
instance instLieRing (n : ℕ) (strict : Bool) (F : Type*) [Field F] :
    LieRing (TriangularLieAlgebras n strict F) :=
  StructAlg.lieRing (isLie n strict F).1 (isLie n strict F).leibniz

/-- `𝔱_n(F)` is a Lie algebra over `F`. -/
instance instLieAlgebra (n : ℕ) (strict : Bool) (F : Type*) [Field F] :
    LieAlgebra F (TriangularLieAlgebras n strict F) :=
  StructAlg.lieAlgebra (isLie n strict F).1 (isLie n strict F).leibniz

/-- The Lie algebra `𝔫_n(F)` of strictly upper triangular matrices is nilpotent. -/
theorem isNilpotentLie (n : ℕ) (F : Type*) [Field F] :
    IsNilpotentLie (TriangularLieAlgebras n true F) := by
  refine (isNilpotentAlgebra_of_strictUpper (StructAlg.combination fun a : Fin (dim n true) =>
    basisMat n F a).toAddMonoidHom
    (StructAlg.combination_injective (basisMat_linearIndependent true))
    (StructAlg.combination_mul _ (tensor_commutator true)) fun x r s hrs => ?_).isNilpotentLie
    fun _ _ => rfl
  simp only [LinearMap.toAddMonoidHom_coe, StructAlg.combination_apply, Matrix.sum_apply,
    Matrix.smul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  have ha : (a : ℕ) < n * (n - 1) / 2 := by have := a.2; simpa [dim] using this
  rw [basisMat_strictUpper ha r s hrs, smul_zero]

end TriangularLieAlgebras

end Catalogue
