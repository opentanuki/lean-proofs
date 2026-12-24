import Catalogue.KiselmanMonoidAlgebras
import Catalogue.Properties.Support.MatricesSemigroups

/-! The properties of the Kiselman monoid algebras `F[K_n]` that the record O000297 asserts, and
their commutativity, which the record does not state. The algebra is given by the structure
constants `e_w e_v := e_{wv}` on the list `elems n` of canonical words, where the product `wv` is
the canonical form of the concatenation computed by `normalize`.

* The list of canonical words has no repetitions, since `canonicalAux` lists the extensions of a
  word along a tree of prefixes (`nodup_elems`), and every listed word is canonical
  (`isCanonical_of_mem_elems`). A canonical word admits no deletion (`reduceStep_eq_none`), so the
  normal form of a canonical word is itself, and the empty word is a two-sided identity: `F[K_n]`
  is unital for every `n` (`isUnital`).
* `F[K_n]` is associative for `n ≤ 2` (`isAssociative_of_le_two`), by a check of all products.
  The record states associativity for every `n`, which rests on the theorem of Kudryavtseva and
  Mazorchuk that canonical words are normal forms of `K_n`; that is not proved here.
* `F[K_n]` is commutative for `n ≤ 1` (`isCommutative`), and not commutative for `n ≥ 2`, since
  `a_1 a_2` and `a_2 a_1` are distinct canonical words (`not_isCommutative`). -/

namespace Catalogue

open OpenTanuki Properties

namespace KiselmanMonoidAlgebras

/-- `canonicalAux n f w` contains `w`. -/
theorem self_mem_canonicalAux (n f : ℕ) (w : List ℕ) : w ∈ canonicalAux n f w := by
  cases f <;> simp [canonicalAux]

/-- An extension `w ++ [i]` by a letter `i ∈ {1, …, n}` that is canonical contributes its own
extensions to `canonicalAux n (f + 1) w`. -/
theorem mem_canonicalAux_succ {n f i : ℕ} {w x : List ℕ} (hi : i ∈ pid n)
    (hc : IsCanonical (w ++ [i]) = true) (hx : x ∈ canonicalAux n f (w ++ [i])) :
    x ∈ canonicalAux n (f + 1) w := by
  simp only [canonicalAux, List.mem_cons, List.mem_flatMap]
  exact Or.inr ⟨i, hi, by rw [ite_eq_left hc]; exact hx⟩

/-- Every word listed by `canonicalAux n f w` has `w` as a prefix. -/
theorem prefix_of_mem_canonicalAux {n f : ℕ} {w x : List ℕ} (hx : x ∈ canonicalAux n f w) :
    w <+: x := by
  induction f generalizing w with
  | zero =>
    simp only [canonicalAux, List.mem_singleton] at hx
    rw [hx]
  | succ f ih =>
    simp only [canonicalAux, List.mem_cons, List.mem_flatMap] at hx
    rcases hx with rfl | ⟨i, -, hx⟩
    · exact List.prefix_refl _
    · split at hx
      · exact (List.prefix_append w [i]).trans (ih hx)
      · simp at hx

/-- The words listed by `canonicalAux n f w` are distinct. -/
theorem nodup_canonicalAux (n f : ℕ) (w : List ℕ) : (canonicalAux n f w).Nodup := by
  induction f generalizing w with
  | zero => simp [canonicalAux]
  | succ f ih =>
    rw [canonicalAux, List.nodup_cons, List.nodup_flatMap]
    refine ⟨fun hw => ?_, fun i _ => ?_, ?_⟩
    · obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hw
      split at hx
      · have := (prefix_of_mem_canonicalAux hx).length_le
        simp at this
      · simp at hx
    · split
      · exact ih _
      · exact List.nodup_nil
    · refine (pid_pairwise_lt n).imp fun {i j} hij => ?_
      simp only [Function.onFun, List.disjoint_iff_ne]
      intro x hx y hy hxy
      subst hxy
      split at hx
      · split at hy
        · have h1 := prefix_of_mem_canonicalAux hx
          have h2 := prefix_of_mem_canonicalAux hy
          have h3 := (List.prefix_of_prefix_length_le h1 h2 (by simp)).eq_of_length (by simp)
          simp at h3
          omega
        · simp at hy
      · simp at hx

/-- The canonical words in the letters `1, …, n` are listed without repetitions. -/
theorem nodup_elems (n : ℕ) : (elems n).Nodup :=
  nodup_canonicalAux n _ _

/-- Every word listed by `canonicalAux n f w` with `w` canonical is canonical. -/
theorem isCanonical_of_mem_canonicalAux {n f : ℕ} {w x : List ℕ} (hw : IsCanonical w = true)
    (hx : x ∈ canonicalAux n f w) : IsCanonical x = true := by
  induction f generalizing w with
  | zero =>
    simp only [canonicalAux, List.mem_singleton] at hx
    rwa [hx]
  | succ f ih =>
    simp only [canonicalAux, List.mem_cons, List.mem_flatMap] at hx
    rcases hx with rfl | ⟨i, -, hx⟩
    · exact hw
    · split at hx
      · exact ih (by assumption) hx
      · simp at hx

/-- Every listed word of `elems n` is canonical. -/
theorem isCanonical_of_mem_elems {n : ℕ} {x : List ℕ} (hx : x ∈ elems n) : IsCanonical x = true :=
  isCanonical_of_mem_canonicalAux (by decide) hx

/-- A canonical word admits no deletion: for the next repetition `q` of the letter at `p`, the
letters between them include one above and one below it. -/
theorem reduceStep_eq_none {w : List ℕ} (h : IsCanonical w = true) : reduceStep w = none := by
  rw [reduceStep, List.findSome?_eq_none_iff]
  intro p hp
  split
  · rfl
  · rename_i q hq
    obtain ⟨hqr, hpq⟩ := List.mem_filter.1 (List.mem_of_head? hq)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpq
    simp only [IsCanonical, List.all_eq_true, List.mem_range] at h
    have hc := h p (List.mem_range.1 hp) q (List.mem_range.1 hqr)
    simp only [hpq.1, hpq.2, beq_self_eq_true, decide_true, Bool.and_self, Bool.not_true,
      Bool.false_or, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨a, ha, hagt⟩, ⟨b, hb, hblt⟩⟩ := hc
    split_ifs with h1 h2
    · have := List.all_eq_true.1 h1 a ha
      simp only [decide_eq_true_eq] at this
      omega
    · have := List.all_eq_true.1 h2 b hb
      simp only [decide_eq_true_eq] at this
      omega
    · rfl

/-- A word that admits no deletion is its own normal form. -/
theorem normalize_eq_self {w : List ℕ} (h : reduceStep w = none) (f : ℕ) : normalize f w = w := by
  cases f <;> simp [normalize, h]

/-- The empty word lies in `elems n`. -/
theorem nil_mem_elems (n : ℕ) : [] ∈ elems n :=
  self_mem_canonicalAux n _ []

/-- `F[K_n]` is unital, with the empty word as the index of its identity: the product of the empty
word and a canonical word, in either order, is the normal form of the canonical word, which is
itself. -/
theorem isUnital (n : ℕ) (F : Type*) [Field F] :
    Properties.IsUnital (KiselmanMonoidAlgebras n F) :=
  listMonoidTensor_isUnital (nodup_elems n) (nil_mem_elems n)
    (fun v hv => by
      rw [mul, List.nil_append]
      exact normalize_eq_self (reduceStep_eq_none (isCanonical_of_mem_elems hv)) _)
    (fun v hv => by
      rw [mul, List.append_nil]
      exact normalize_eq_self (reduceStep_eq_none (isCanonical_of_mem_elems hv)) _)

/-- `F[K_n]` is associative for `n ≤ 2`, by a check that the product keeps the canonical words and
is associative on them. -/
theorem isAssociative_of_le_two {n : ℕ} (hn : n ≤ 2) (F : Type*) [Field F] :
    IsAssociative (KiselmanMonoidAlgebras n F) := by
  refine listMonoidTensor_isAssociative (nodup_elems n) ?_ ?_ <;>
    interval_cases n <;> decide +kernel

/-- `F[K_n]` is commutative for `n ≤ 1`, since the elements of `K_n` then commute. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 1) (F : Type*) [Field F] :
    IsCommutative (KiselmanMonoidAlgebras n F) := by
  refine listMonoidTensor_isCommutative ?_
  interval_cases n <;> decide

/-- `F[K_n]` is not commutative for `n ≥ 2`: the products `a_1 a_2` and `a_2 a_1` are distinct
canonical words. -/
theorem not_isCommutative {n : ℕ} (hn : 2 ≤ n) (F : Type*) [Field F] :
    ¬IsCommutative (KiselmanMonoidAlgebras n F) := by
  have hl : ∀ v, 1 ≤ v → v ≤ n → v ∈ pid n := fun v h1 h2 =>
    List.mem_map.2 ⟨v - 1, List.mem_range.2 (by omega), by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ n = k + 2 :=
    ⟨2 ^ n - 2, by have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hn; omega⟩
  have hmem1 : ∀ i, 1 ≤ i → i ≤ n → [i] ∈ elems n := fun i h1 h2 => by
    rw [elems, hk]
    exact mem_canonicalAux_succ (hl i h1 h2) (by simp [IsCanonical])
      (self_mem_canonicalAux n (k + 1) _)
  have hmem2 : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → i ≠ j → [i, j] ∈ elems n :=
    fun i j h1 h2 h3 h4 hij => by
      rw [elems, hk]
      refine mem_canonicalAux_succ (hl i h1 h2) (by simp [IsCanonical])
        (mem_canonicalAux_succ (hl j h3 h4) ?_ (self_mem_canonicalAux n k _))
      simp [IsCanonical, List.range_succ, hij]
  refine listMonoidTensor_not_isCommutative (nodup_elems n) (hmem1 1 le_rfl (by omega))
    (hmem1 2 (by omega) hn) ?_ ?_ (by decide)
  · rw [show mul [1] [2] = [1, 2] by decide]
    exact hmem2 1 2 le_rfl (by omega) (by omega) hn (by omega)
  · rw [show mul [2] [1] = [2, 1] by decide]
    exact hmem2 2 1 (by omega) hn le_rfl (by omega) (by omega)

end KiselmanMonoidAlgebras

end Catalogue
