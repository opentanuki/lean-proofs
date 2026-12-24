import Catalogue.TruncatedFreeMagmaAlgebras
import Catalogue.Properties.Support.MagmasSemigroupsQuandles
import Mathlib.Data.List.GetD

/-! The properties of the truncated free magma algebras `R{X_k}_{≤ d}` that the record O000632
asserts, for `k ≥ 1`, `d ≥ 3`, and a nonzero ring `R`, and the absence of an identity.

* The basis words are distinct (`words_nodup`): each level of the record's listing has distinct
  words of one degree (`levels_spec`), since a product `(uv)` determines `u` and `v`, and words in
  different levels have different degrees.
* The words `x_1`, `(x_1x_1)`, `((x_1x_1)x_1)`, and `(x_1(x_1x_1))` are basis words for `d ≥ 3`
  (`mem_words_of_three`, `x_mem`, `xx_mem`, `xx_x_mem`, `x_xx_mem`), so each of them is the word
  of exactly one basis index (`word_injective`, `exists_word`).
* Hence `R{X_k}_{≤ d}` is neither associative nor commutative (`not_isAssociative`,
  `not_isCommutative`): `([x_1][x_1])[x_1] = [(x_1x_1)x_1]` and `[x_1]([x_1][x_1]) =
  [x_1(x_1x_1)]` are different basis elements, and so are `[x_1][x_1x_1]` and
  `[x_1x_1][x_1]`.
* For `d ≥ 1` the algebra is not unital (`not_isUnital`): no product of two words is the letter
  `x_1`, so the coordinate of `u[x_1]` at `[x_1]` vanishes for every `u`. -/

namespace Catalogue.TruncatedFreeMagmaAlgebras

open OpenTanuki Properties FreeMagma

variable {k : ℕ}

/-- The letters are distinct words. -/
theorem of_injective' : Function.Injective (FreeMagma.of : Fin k → FreeMagma (Fin k)) :=
  fun _ _ h => by injection h

/-- A product `(uv)` of words determines `u` and `v`. -/
theorem mul_inj' {u v u' v' : FreeMagma (Fin k)} (h : u * v = u' * v') : u = u' ∧ v = v' := by
  simp only [← FreeMagma.mul_eq] at h
  injection h with h1 h2
  exact ⟨h1, h2⟩

/-- The listing of the words of degrees `1, …, n + 1` has `n + 1` levels, and the level `m` has
distinct words, all of degree `m + 1`. -/
theorem levels_spec (k n : ℕ) : (levels k n).length = n + 1 ∧
    ∀ m (hm : m < (levels k n).length), ((levels k n)[m]).Nodup ∧
      ∀ w ∈ (levels k n)[m], w.length = m + 1 := by
  induction n with
  | zero =>
    refine ⟨rfl, fun m hm => ?_⟩
    obtain rfl : m = 0 := by simpa [levels] using hm
    refine ⟨(List.nodup_finRange k).map of_injective', fun w hw => ?_⟩
    simp only [levels, List.getElem_cons_zero, List.mem_map] at hw
    obtain ⟨a, _, rfl⟩ := hw
    rfl
  | succ n ih =>
    obtain ⟨hlen, hspec⟩ := ih
    set L := levels k n with hL
    have hget : ∀ j (hj : j < n + 1), L.getD j [] = L[j]'(by rw [hlen]; exact hj) :=
      fun j hj => List.getD_eq_getElem _ _ _
    -- the members of the new level
    have hmem : ∀ w ∈ (List.range (n + 1)).flatMap (fun j => (L.getD j []).flatMap fun u =>
        (L.getD (n - j) []).map fun v => u * v), ∃ j, ∃ hj : j < n + 1, ∃ u ∈ L[j]'(by omega),
          ∃ v ∈ L[n - j]'(by omega), w = u * v := by
      intro w hw
      simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hw
      obtain ⟨j, hj, u, hu, v, hv, rfl⟩ := hw
      rw [hget j hj] at hu
      rw [hget (n - j) (by omega)] at hv
      exact ⟨j, hj, u, hu, v, hv, rfl⟩
    have hlevels : levels k (n + 1) = L ++ [(List.range (n + 1)).flatMap (fun j =>
        (L.getD j []).flatMap fun u => (L.getD (n - j) []).map fun v => u * v)] := rfl
    refine ⟨by rw [hlevels, List.length_append, hlen]; rfl, fun m hm => ?_⟩
    have hm' : m < n + 2 := by
      rw [hlevels, List.length_append, hlen] at hm
      simp at hm
      omega
    by_cases hmn : m < n + 1
    · simp only [hlevels, List.getElem_append_left (show m < L.length by omega)]
      exact hspec m (by omega)
    · obtain rfl : m = n + 1 := by omega
      simp only [hlevels, List.getElem_append_right (show L.length ≤ n + 1 by omega), hlen,
        Nat.sub_self, List.getElem_cons_zero]
      refine ⟨?_, fun w hw => ?_⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun j hj => ?_, ?_⟩
        · have hj : j < n + 1 := List.mem_range.1 hj
          rw [hget j hj, hget (n - j) (by omega), List.nodup_flatMap]
          refine ⟨fun u _ => (hspec (n - j) (by omega)).1.map fun v v' h =>
              (mul_inj' h).2, ?_⟩
          refine (hspec j (by omega)).1.pairwise_of_forall_ne fun u _ u' _ hne => ?_
          intro w hw hw'
          simp only [List.mem_map] at hw hw'
          obtain ⟨v, _, rfl⟩ := hw
          obtain ⟨v', _, h⟩ := hw'
          exact hne (mul_inj' h).1.symm
        · refine (List.nodup_range).pairwise_of_forall_ne fun j hj j' hj' hne => ?_
          intro w hw hw'
          have hj : j < n + 1 := List.mem_range.1 hj
          have hj' : j' < n + 1 := List.mem_range.1 hj'
          dsimp only at hw hw'
          rw [hget j hj] at hw
          rw [hget j' hj'] at hw'
          simp only [List.mem_flatMap, List.mem_map] at hw hw'
          obtain ⟨u, hu, v, _, rfl⟩ := hw
          obtain ⟨u', hu', v', _, h⟩ := hw'
          have := (mul_inj' h).1
          have h1 := (hspec j (by omega)).2 u hu
          have h2 := (hspec j' (by omega)).2 u' hu'
          rw [this] at h2
          exact hne (by omega)
      · obtain ⟨j, hj, u, hu, v, hv, rfl⟩ := hmem w hw
        have h1 := (hspec j (by omega)).2 u hu
        have h2 := (hspec (n - j) (by omega)).2 v hv
        rw [← FreeMagma.mul_eq, FreeMagma.length, h1, h2]
        omega

/-- The listing of degrees `1, …, n + 1` is a prefix of the listing of degrees
`1, …, n + j + 1`. -/
theorem levels_prefix (k n j : ℕ) : levels k n <+: levels k (n + j) := by
  induction j with
  | zero => exact List.prefix_refl _
  | succ j ih => exact ih.trans (List.prefix_append _ _)

/-- For `d ≥ 1` the basis words are the words of all `d` levels. -/
theorem words_eq {d : ℕ} (hd : 1 ≤ d) : words k d = (levels k (d - 1)).flatten := by
  rw [words, List.take_of_length_le]
  rw [(levels_spec k (d - 1)).1]
  omega

/-- The basis words of `R{X_k}_{≤ d}` are distinct. -/
theorem words_nodup {d : ℕ} (hd : 1 ≤ d) : (words k d).Nodup := by
  obtain ⟨hlen, hspec⟩ := levels_spec k (d - 1)
  rw [words_eq hd, List.nodup_flatten]
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hl
    exact (hspec m hm).1
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij w hw hw'
    have h1 := (hspec i hi).2 w hw
    have h2 := (hspec j hj).2 w hw'
    omega

/-- The basis words of `R{X_k}_{≤ 3}`, the levels of degrees `1`, `2`, and `3`, are basis words
of `R{X_k}_{≤ d}` for every `d ≥ 3`. -/
theorem mem_words_of_three {d : ℕ} (hd : 3 ≤ d) {w : FreeMagma (Fin k)}
    (hw : w ∈ (levels k 2).flatten) : w ∈ words k d := by
  rw [words_eq (by omega)]
  have h := levels_prefix k 2 (d - 3)
  rw [show 2 + (d - 3) = d - 1 by omega] at h
  obtain ⟨t, ht⟩ := h
  rw [← ht, List.flatten_append]
  exact List.mem_append_left _ hw

/-- Each basis word of `R{X_k}_{≤ d}` with `d ≥ 1` is the word of exactly one basis index. -/
theorem word_injective {d : ℕ} (hd : 1 ≤ d) : Function.Injective (word k d) :=
  (List.nodup_iff_injective_get.1 (words_nodup hd))

/-- A basis word of `R{X_k}_{≤ d}` is the word of some basis index. -/
theorem exists_word {d : ℕ} {w : FreeMagma (Fin k)} (hw : w ∈ words k d) :
    ∃ i, word k d i = w := by
  obtain ⟨i, hi⟩ := List.get_of_mem hw
  exact ⟨i, hi⟩

/-- The letter `x_1` is a word of degree `1`. -/
theorem x_mem (hk : 0 < k) : (of ⟨0, hk⟩ : FreeMagma (Fin k)) ∈ (levels k 2).flatten := by
  simp [levels]

/-- The word `(x_1x_1)` is a word of degree `2`. -/
theorem xx_mem (hk : 0 < k) :
    (of ⟨0, hk⟩ * of ⟨0, hk⟩ : FreeMagma (Fin k)) ∈ (levels k 2).flatten := by
  simp [levels]

/-- The word `((x_1x_1)x_1)` is a word of degree `3`. -/
theorem xx_x_mem (hk : 0 < k) :
    (of ⟨0, hk⟩ * of ⟨0, hk⟩ * of ⟨0, hk⟩ : FreeMagma (Fin k)) ∈ (levels k 2).flatten := by
  simp only [levels]
  simp
  exact Or.inr ⟨1, le_rfl, of ⟨0, hk⟩ * of ⟨0, hk⟩, by simp, of ⟨0, hk⟩, by simp, rfl⟩

/-- The word `(x_1(x_1x_1))` is a word of degree `3`. -/
theorem x_xx_mem (hk : 0 < k) :
    (of ⟨0, hk⟩ * (of ⟨0, hk⟩ * of ⟨0, hk⟩) : FreeMagma (Fin k)) ∈ (levels k 2).flatten := by
  simp only [levels]
  simp
  exact Or.inr ⟨0, zero_le_one, of ⟨0, hk⟩, by simp, of ⟨0, hk⟩ * of ⟨0, hk⟩, by simp, rfl⟩

/-- The words `(x_1x_1)x_1` and `x_1(x_1x_1)` are different. -/
theorem xx_x_ne (hk : 0 < k) :
    (of ⟨0, hk⟩ * of ⟨0, hk⟩ * of ⟨0, hk⟩ : FreeMagma (Fin k)) ≠
      of ⟨0, hk⟩ * (of ⟨0, hk⟩ * of ⟨0, hk⟩) := fun h => by
  have := (mul_inj' h).1
  simp only [← FreeMagma.mul_eq] at this
  cases this

/-- The structure constant at `(i, j, l)` is `1` when the words `i` and `j` have total degree at
most `d` and the word `l` is their product, and `0` otherwise. -/
theorem tensor_apply {d : ℕ} (R : Type*) [CommRing R] (i j l : Fin (dim k d)) :
    tensor k d R i j l = if (word k d i).length + (word k d j).length ≤ d ∧
      word k d l = word k d i * word k d j then 1 else 0 := rfl

/-- For `k ≥ 1`, `d ≥ 3`, and a nonzero ring `R`, the truncated free magma algebra
`R{X_k}_{≤ d}` is not associative: `([x_1][x_1])[x_1]` has the coefficient `1` at the basis word
`(x_1x_1)x_1`, while `[x_1]([x_1][x_1]) = [x_1(x_1x_1)]` has the coefficient `0` there. -/
theorem not_isAssociative (hk : 0 < k) {d : ℕ} (hd : 3 ≤ d) (R : Type*) [CommRing R]
    [Nontrivial R] : ¬ IsAssociative (TruncatedFreeMagmaAlgebras k d R) := by
  obtain ⟨i, hi⟩ := exists_word (mem_words_of_three hd (x_mem hk))
  obtain ⟨j, hj⟩ := exists_word (mem_words_of_three hd (xx_mem hk))
  obtain ⟨l, hl⟩ := exists_word (mem_words_of_three hd (xx_x_mem hk))
  have hinj := word_injective (k := k) (d := d) (by omega)
  intro h
  have h1 := congrFun (isAssociative_iff.1 h (StructAlg.basis i) (StructAlg.basis i)
    (StructAlg.basis i)) l
  rw [StructAlg.basis_mul_basis_mul_basis_apply, StructAlg.basis_mul_basis_mul_basis_apply',
    Finset.sum_eq_single j, Finset.sum_eq_single j] at h1
  · simp only [tensor_apply, hi, hj, hl] at h1
    simp [FreeMagma.length, ← FreeMagma.mul_eq, show 2 ≤ d by omega, show 3 ≤ d from hd] at h1
    exact xx_x_ne hk h1
  all_goals first
    | (intro m _ hm
       have : word k d m ≠ of ⟨0, hk⟩ * of ⟨0, hk⟩ := fun h' => hm (hinj (h'.trans hj.symm))
       simp [tensor_apply, hi, this])
    | simp

/-- For `k ≥ 1`, `d ≥ 3`, and a nonzero ring `R`, the truncated free magma algebra
`R{X_k}_{≤ d}` is not commutative: `[x_1][x_1x_1] = [x_1(x_1x_1)]` and
`[x_1x_1][x_1] = [(x_1x_1)x_1]` are different basis elements. -/
theorem not_isCommutative (hk : 0 < k) {d : ℕ} (hd : 3 ≤ d) (R : Type*) [CommRing R]
    [Nontrivial R] : ¬ IsCommutative (TruncatedFreeMagmaAlgebras k d R) := by
  obtain ⟨i, hi⟩ := exists_word (mem_words_of_three hd (x_mem hk))
  obtain ⟨j, hj⟩ := exists_word (mem_words_of_three hd (xx_mem hk))
  obtain ⟨l, hl⟩ := exists_word (mem_words_of_three hd (x_xx_mem hk))
  intro h
  have h1 := congrFun (isCommutative_iff.1 h (StructAlg.basis i) (StructAlg.basis j)) l
  rw [StructAlg.basis_mul_basis_apply, StructAlg.basis_mul_basis_apply] at h1
  simp only [tensor_apply, hi, hj, hl] at h1
  simp [FreeMagma.length, ← FreeMagma.mul_eq, show 3 ≤ d from hd] at h1
  exact xx_x_ne hk h1.symm

/-- For `d ≥ 1` the letter `x_1` is a basis word of `R{X_k}_{≤ d}`. -/
theorem x_mem_words (hk : 0 < k) {d : ℕ} (hd : 1 ≤ d) :
    (of ⟨0, hk⟩ : FreeMagma (Fin k)) ∈ words k d := by
  rw [words_eq hd]
  have h := levels_prefix k 0 (d - 1)
  rw [Nat.zero_add] at h
  obtain ⟨t, ht⟩ := h
  rw [← ht, List.flatten_append]
  exact List.mem_append_left _ (by simp [levels])

/-- For `k ≥ 1`, `d ≥ 1`, and a nonzero ring `R`, the truncated free magma algebra
`R{X_k}_{≤ d}` is not unital: for every `u`, the coordinate of `u[x_1]` at `[x_1]` is `0`, since
no product of two words is the letter `x_1`. -/
theorem not_isUnital (hk : 0 < k) {d : ℕ} (hd : 1 ≤ d) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Properties.IsUnital (TruncatedFreeMagmaAlgebras k d R) := by
  obtain ⟨i, hi⟩ := exists_word (x_mem_words hk hd)
  have hne : ∀ a b : FreeMagma (Fin k), (of ⟨0, hk⟩ : FreeMagma (Fin k)) ≠ a * b := fun a b h => by
    simp only [← FreeMagma.mul_eq] at h
    cases h
  have hT : ∀ a b, tensor k d R a b i = 0 := fun a b => by simp [tensor_apply, hi, hne]
  rintro ⟨u, hu⟩
  have h := congrFun (hu (StructAlg.basis i)).1 i
  rw [StructAlg.mul_apply] at h
  simp [hT, StructAlg.basis_apply] at h

end Catalogue.TruncatedFreeMagmaAlgebras
