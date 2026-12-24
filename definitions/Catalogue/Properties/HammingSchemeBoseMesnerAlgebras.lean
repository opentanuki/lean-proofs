import Catalogue.HammingSchemeBoseMesnerAlgebras
import Catalogue.Properties.Support.GroupsDiagrams

/-! The properties of the Bose-Mesner algebras `𝒜(H(n, q))` of the Hamming schemes that the record
O000283 asserts: for every `n` and every `q ≥ 2`, over every field, `𝒜(H(n, q))` is associative
(`isAssociative`), commutative (`isCommutative`), and unital (`isUnital`), and over every field of
characteristic `0` it is semisimple (`isSemisimple`), for the ring structure `instCommRing`.

The definition gives the structure constants as the intersection numbers `p^k_{ij}` counted at the
pair `(0 ⋯ 0, 1 ⋯ 1 0 ⋯ 0)`. For words `x` and `y` of length `n`, the generating polynomial
`G_{x,y} := ∑_z X^{d(x,z)} Y^{d(z,y)}` factors over the coordinates (`gf_succ`), and the factor
`∑_c X^{[x_t ≠ c]} Y^{[c ≠ y_t]}` of a coordinate depends only on whether `x_t = y_t`, so
`G_{x,y} = P_{0,0}^{n-k} P_{0,1}^k` for `k := d(x, y)` (`gf_eq`). Hence the number of words `z` with
`d(x, z) = i` and `d(z, y) = j` is `p^k_{ij}` for every pair at distance `k` (`count_eq`), so that
`A_i A_j = ∑_k p^k_{ij} A_k` for the distance matrices `A_k` (`distMatrix_mul`) and
`x ↦ ∑_k x_k A_k` is an injective multiplicative map into the matrices indexed by the words
(`toMatrix_mul`, `toMatrix_injective`). Associativity follows from that of matrix multiplication,
commutativity from the symmetry of the distance, and `A_0` is the identity. In characteristic `0`
the trace form shows that a nilpotent element vanishes (`isSemisimple`). -/

namespace Catalogue.HammingSchemeBoseMesnerAlgebras

open OpenTanuki Polynomial

/-- The distance of two words with first letters `a` and `b` is the distance of the rests plus `1`
when `a ≠ b`. -/
theorem dist_cons (a b : ℕ) (u v : List ℕ) :
    dist (a :: u) (b :: v) = dist u v + if a = b then 0 else 1 := by
  by_cases h : a = b
  · simp [dist, h]
  · simp [dist, h]

/-- The Hamming distance is symmetric. -/
theorem dist_comm : ∀ u v : List ℕ, dist u v = dist v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: u, b :: v => by
    rw [dist_cons, dist_cons, dist_comm u v]
    by_cases h : a = b
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- Every word is at distance `0` from itself. -/
theorem dist_self : ∀ u : List ℕ, dist u u = 0
  | [] => rfl
  | a :: u => by rw [dist_cons, dist_self u, ite_eq_left rfl]

/-- The distance of two words is at most the length of the first. -/
theorem dist_le_length : ∀ u v : List ℕ, dist u v ≤ u.length
  | [], _ => le_rfl
  | _ :: _, [] => Nat.zero_le _
  | a :: u, b :: v => by
    rw [dist_cons, List.length_cons]
    have := dist_le_length u v
    split_ifs <;> omega

/-- The words of length `n + 1` are the words `c :: z` for the letters `c` and the words `z` of
length `n`. -/
theorem words_succ (q n : ℕ) :
    words (List.range q) (n + 1) = (List.range q).flatMap fun c => (words (List.range q) n).map (c :: ·) := rfl

/-- For words `x` and `y`, the generating polynomial `G_{x,y} := ∑_z X^{d(x,z)} Y^{d(z,y)}` over the
words `z` of length `n` over `{0, …, q - 1}`, in `ℕ[X][Y]` with `X` the inner variable. -/
noncomputable def gf (q n : ℕ) (x y : List ℕ) : ℕ[X][X] :=
  ((words (List.range q) n).map fun z => C (X ^ dist x z) * X ^ dist z y).sum

/-- The factor of one coordinate, `P_{a,b} := ∑_{c < q} X^{[a ≠ c]} Y^{[c ≠ b]}`. -/
noncomputable def factor (q a b : ℕ) : ℕ[X][X] :=
  ((List.range q).map fun c => C (X ^ (if a = c then 0 else 1)) * X ^ (if c = b then 0 else 1)).sum

/-- Peeling off the first letters: `G_{a :: x, b :: y} = P_{a,b} G_{x,y}`, where
`P_{a,b} := ∑_c X^{[a ≠ c]} Y^{[c ≠ b]}` is the factor of one coordinate. -/
theorem gf_succ (q n a b : ℕ) (x y : List ℕ) :
    gf q (n + 1) (a :: x) (b :: y) = factor q a b * gf q n x y := by
  rw [gf, words_succ, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, factor,
    gf, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  rw [Function.comp_apply, List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun z _ => ?_
  simp only [Function.comp, dist_cons, pow_add, C_mul]
  ring


/-- The factor of one coordinate as a sum over the letters `c < q`. -/
theorem factor_eq_sum (q a b : ℕ) :
    factor q a b = ∑ c ∈ Finset.range q, C (X ^ (if a = c then 0 else 1)) * X ^ (if c = b then 0 else 1) := by
  rw [factor, ← Properties.GroupsDiagrams.sum_fin_eq_list_sum, Fin.sum_univ_eq_sum_range
    (fun c => C (X ^ (if a = c then 0 else 1)) * X ^ (if c = b then 0 else 1) : ℕ → ℕ[X][X])]

/-- For a letter `a < q`, the factor `P_{a,a}` is `1 + (q - 1) XY`. -/
theorem factor_eq_same {q a : ℕ} (ha : a < q) :
    factor q a a = 1 + (q - 1) • (C X * X) := by
  rw [factor_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 ha)]
  rw [Finset.sum_congr rfl (g := fun _ => C X * X) (fun c hc => by
    have hca : c ≠ a := Finset.ne_of_mem_erase hc
    rw [ite_eq_right (Ne.symm hca), ite_eq_right hca, pow_one, pow_one]), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_range.2 ha), Finset.card_range]
  simp

/-- For distinct letters `a, b < q`, the factor `P_{a,b}` is `Y + X + (q - 2) XY`. -/
theorem factor_eq_ne {q a b : ℕ} (ha : a < q) (hb : b < q) (hab : a ≠ b) :
    factor q a b = X + C X + (q - 2) • (C X * X) := by
  rw [factor_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 ha)]
  have hb' : b ∈ (Finset.range q).erase a := Finset.mem_erase.2 ⟨Ne.symm hab, Finset.mem_range.2 hb⟩
  rw [← Finset.add_sum_erase _ _ hb']
  rw [Finset.sum_congr rfl (g := fun _ => C X * X) (fun c hc => by
    have hcb : c ≠ b := Finset.ne_of_mem_erase hc
    have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
    rw [ite_eq_right (Ne.symm hca), ite_eq_right hcb, pow_one, pow_one]), Finset.sum_const,
    Finset.card_erase_of_mem hb', Finset.card_erase_of_mem (Finset.mem_range.2 ha), Finset.card_range]
  simp only [hab, ite_true, ite_false, pow_zero, pow_one, map_one, one_mul, mul_one, add_assoc,
    Nat.sub_sub, nsmul_eq_mul]


/-- For `q ≥ 2` and a letter `a < q`, `P_{a,a} = P_{0,0}`. -/
theorem factor_eq_of_eq {q a b : ℕ} (hq : 2 ≤ q) (ha : a < q) (hab : a = b) :
    factor q a b = factor q 0 0 := by
  subst hab
  rw [factor_eq_same ha, factor_eq_same (by omega)]

/-- For `q ≥ 2` and distinct letters `a, b < q`, `P_{a,b} = P_{0,1}`. -/
theorem factor_eq_of_ne {q a b : ℕ} (hq : 2 ≤ q) (ha : a < q) (hb : b < q) (hab : a ≠ b) :
    factor q a b = factor q 0 1 := by
  rw [factor_eq_ne ha hb hab, factor_eq_ne (by omega) (by omega) zero_ne_one]

/-- The words of length `n + 1` are the lists `c :: z` with `c < q` and `z` a word of length `n`. -/
theorem mem_words_succ {q n : ℕ} {z : List ℕ} :
    z ∈ words (List.range q) (n + 1) ↔ ∃ c z', c < q ∧ z' ∈ words (List.range q) n ∧ z = c :: z' := by
  rw [words_succ, List.mem_flatMap]
  constructor
  · rintro ⟨c, hc, hz⟩
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
    exact ⟨c, z', List.mem_range.1 hc, hz', rfl⟩
  · rintro ⟨c, z', hc, hz', rfl⟩
    exact ⟨c, List.mem_range.2 hc, List.mem_map.2 ⟨z', hz', rfl⟩⟩

/-- Every word of length `n` has length `n`. -/
theorem length_of_mem_words {q n : ℕ} {z : List ℕ} (hz : z ∈ words (List.range q) n) :
    z.length = n :=
  (mem_words.1 hz).1

/-- For `q ≥ 2` and words `x` and `y` of length `n`, the generating polynomial is
`G_{x,y} = P_{0,0}^{n-k} P_{0,1}^k` for `k := d(x, y)`, so that it depends only on `n` and `k`. -/
theorem gf_eq {q : ℕ} (hq : 2 ≤ q) : ∀ (n : ℕ) (x y : List ℕ), x ∈ words (List.range q) n →
    y ∈ words (List.range q) n →
      gf q n x y = factor q 0 0 ^ (n - dist x y) * factor q 0 1 ^ dist x y
  | 0, x, y, hx, hy => by
    have hx' : x = [] := List.eq_nil_of_length_eq_zero (length_of_mem_words hx)
    have hy' : y = [] := List.eq_nil_of_length_eq_zero (length_of_mem_words hy)
    subst hx' hy'
    simp [gf, words, dist]
  | n + 1, x, y, hx, hy => by
    obtain ⟨a, x', ha, hx', rfl⟩ := mem_words_succ.1 hx
    obtain ⟨b, y', hb, hy', rfl⟩ := mem_words_succ.1 hy
    have hd := dist_le_length x' y'
    rw [length_of_mem_words hx'] at hd
    rw [gf_succ, gf_eq hq n x' y' hx' hy', dist_cons]
    by_cases hab : a = b
    · rw [factor_eq_of_eq hq ha hab, ite_eq_left hab, add_zero, ← mul_assoc, ← pow_succ',
        show n + 1 - dist x' y' = n - dist x' y' + 1 by omega]
    · rw [factor_eq_of_ne hq ha hb hab, ite_eq_right hab, show n + 1 - (dist x' y' + 1) = n - dist x' y' by omega,
        pow_succ' (factor q 0 1)]
      ring

/-- The coefficient of `X^i Y^j` in `∑_z X^{f z} Y^{g z}` counts the `z` with `f z = i` and
`g z = j`. -/
theorem coeff_sum_monomials (L : List (List ℕ)) (f g : List ℕ → ℕ) (i j : ℕ) :
    (((L.map fun z => (C (X ^ f z) * X ^ g z : ℕ[X][X])).sum).coeff j).coeff i =
      (L.filter fun z => f z == i && g z == j).length := by
  induction L with
  | nil => simp
  | cons z L ih =>
    rw [List.map_cons, List.sum_cons, coeff_add, coeff_add, ih, coeff_C_mul_X_pow, List.filter_cons]
    by_cases hg : j = g z
    · rw [ite_eq_left hg, coeff_X_pow]
      by_cases hf : i = f z
      · simp [hf, hg]
        omega
      · simp [hf, hg, Ne.symm hf]
    · simp [hg, Ne.symm hg]


/-- The number of words `z` with `d(x, z) = i` and `d(z, y) = j`. -/
def count (q n : ℕ) (x y : List ℕ) (i j : ℕ) : ℕ :=
  ((words (List.range q) n).filter fun z => dist x z == i && dist z y == j).length

/-- The number of words `z` with `d(x, z) = i` and `d(z, y) = j` is the coefficient of `X^i Y^j` in
`G_{x,y}`. -/
theorem count_eq_coeff (q n : ℕ) (x y : List ℕ) (i j : ℕ) :
    count q n x y i j = ((gf q n x y).coeff j).coeff i :=
  (coeff_sum_monomials _ (dist x) (fun z => dist z y) i j).symm

/-- For `q ≥ 2`, the word `0 ⋯ 0` is a word of length `n` over `{0, …, q - 1}`. -/
theorem replicate_mem_words {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    List.replicate n 0 ∈ words (List.range q) n :=
  mem_words.2 ⟨List.length_replicate, fun a ha => by
    rw [List.eq_of_mem_replicate ha]; exact List.mem_range.2 (by omega)⟩

/-- For `q ≥ 2` and `k ≤ n`, the word `1 ⋯ 1 0 ⋯ 0` with `k` letters `1` is a word of length `n`
over `{0, …, q - 1}`. -/
theorem wordAt_mem_words {q : ℕ} (hq : 2 ≤ q) {n k : ℕ} (hk : k ≤ n) :
    wordAt n k ∈ words (List.range q) n :=
  mem_words.2 ⟨by simp [wordAt]; omega, fun a ha => by
    rcases List.mem_append.1 ha with h | h
    · rw [List.eq_of_mem_replicate h]; exact List.mem_range.2 (by omega)
    · rw [List.eq_of_mem_replicate h]; exact List.mem_range.2 (by omega)⟩

/-- For `k ≤ n`, the word `1 ⋯ 1 0 ⋯ 0` with `k` letters `1` is at distance `k` from `0 ⋯ 0`. -/
theorem dist_replicate_wordAt : ∀ {n k : ℕ}, k ≤ n → dist (List.replicate n 0) (wordAt n k) = k
  | n, 0, _ => by simp [wordAt, dist_self]
  | 0, k + 1, h => absurd h (by omega)
  | n + 1, k + 1, h => by
    have e : wordAt (n + 1) (k + 1) = 1 :: wordAt n k := by simp [wordAt, List.replicate_succ]
    rw [e, List.replicate_succ, dist_cons, dist_replicate_wordAt (by omega), ite_eq_right (by omega)]

/-- The intersection number `p^k_{ij}` counts the words at distance `i` from `0 ⋯ 0` and at distance
`j` from `1 ⋯ 1 0 ⋯ 0` with `k` letters `1`. -/
theorem intersectionNumber_eq_count (n q i j k : ℕ) :
    intersectionNumber n q i j k = count q n (List.replicate n 0) (wordAt n k) i j := rfl

/-- For words `x` and `y` of length `n` over `{0, …, q - 1}`, the number of words `z` with
`d(x, z) = i` and `d(z, y) = j` is the intersection number `p^k_{ij}` for `k = d(x, y)`. -/
theorem count_eq {q n : ℕ} (hq : 2 ≤ q) {x y : List ℕ} (hx : x ∈ words (List.range q) n)
    (hy : y ∈ words (List.range q) n) (i j : ℕ) :
    count q n x y i j = intersectionNumber n q i j (dist x y) := by
  have hd : dist x y ≤ n := length_of_mem_words hx ▸ dist_le_length x y
  rw [intersectionNumber_eq_count, count_eq_coeff, count_eq_coeff, gf_eq hq n x y hx hy,
    gf_eq hq n _ _ (replicate_mem_words hq n) (wordAt_mem_words hq hd), dist_replicate_wordAt hd]


/-- Exchanging `x` with `y` and `i` with `j` does not change the count, since the distance is
symmetric. -/
theorem count_comm (q n : ℕ) (x y : List ℕ) (i j : ℕ) : count q n x y i j = count q n y x j i := by
  unfold count
  congr 1
  refine List.filter_congr fun z _ => ?_
  rw [dist_comm x z, dist_comm z y, Bool.and_comm]

/-- The words of length `n` over `{0, …, q - 1}` are listed without repetition. -/
theorem words_nodup (q : ℕ) : ∀ n, (words (List.range q) n).Nodup
  | 0 => List.nodup_singleton _
  | n + 1 => by
    rw [words_succ, List.nodup_flatMap]
    refine ⟨fun c _ => (words_nodup q n).map fun _ _ h => List.cons_injective h, ?_⟩
    refine (List.nodup_range).pairwise_of_forall_ne fun a _ b _ hab => ?_
    show List.Disjoint _ _
    rw [List.disjoint_left]
    intro z hza hzb
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 hza
    obtain ⟨v, _, hv⟩ := List.mem_map.1 hzb
    exact hab (List.cons_eq_cons.1 hv).1.symm

/-- Two words of equal length are at distance `0` exactly when they are equal. -/
theorem dist_eq_zero_iff : ∀ {u v : List ℕ}, u.length = v.length → (dist u v = 0 ↔ u = v)
  | [], [], _ => by simp [dist]
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | a :: u, b :: v, h => by
    rw [dist_cons, List.cons_eq_cons]
    have ih := dist_eq_zero_iff (u := u) (v := v) (by simpa using h)
    by_cases hab : a = b
    · rw [ite_eq_left hab, add_zero, ih]
      exact ⟨fun h => ⟨hab, h⟩, fun h => h.2⟩
    · rw [ite_eq_right hab]
      exact ⟨fun h => absurd h (by omega), fun h => absurd h.1 hab⟩

/-- For words `x` and `y` of length `n`, exactly `x` is at distance `0` from `x`, so the number of
words `z` with `d(x, z) = 0` and `d(z, y) = j` is `1` when `d(x, y) = j` and `0` otherwise. -/
theorem count_zero_left {q n : ℕ} {x : List ℕ} (y : List ℕ) (hx : x ∈ words (List.range q) n)
    (j : ℕ) :
    count q n x y 0 j = if dist x y = j then 1 else 0 := by
  unfold count
  rw [List.filter_congr (q := fun z => z == x && dist x y == j) fun z hz => by
    have hxz := dist_eq_zero_iff (u := x) (v := z)
      ((length_of_mem_words hx).trans (length_of_mem_words hz).symm)
    show (dist x z == 0 && dist z y == j) = (z == x && dist x y == j)
    by_cases h : z = x
    · subst h
      simp [dist_self]
    · have : dist x z ≠ 0 := fun h' => h (hxz.1 h').symm
      rw [beq_eq_false_iff_ne.2 this, beq_eq_false_iff_ne.2 h, Bool.false_and, Bool.false_and]]
  by_cases h : dist x y = j
  · simp only [h, beq_self_eq_true, Bool.and_true, ite_true]
    rw [← List.countP_eq_length_filter]
    exact List.count_eq_one_of_mem (words_nodup q n) hx
  · simp [h]

/-- For a word `y` of length `n`, the number of words `z` with `d(x, z) = i` and `d(z, y) = 0` is
`1` when `d(x, y) = i` and `0` otherwise. -/
theorem count_zero_right {q n : ℕ} (x : List ℕ) {y : List ℕ} (hy : y ∈ words (List.range q) n)
    (i : ℕ) : count q n x y i 0 = if dist x y = i then 1 else 0 := by
  rw [count_comm, count_zero_left x hy, dist_comm]

section Model

variable {n q : ℕ} (F : Type*) [Field F]

/-- The distance matrix `A_k` of the words of length `n` over `{0, …, q - 1}`, indexed by the
positions of the words in their list. -/
def distMatrix (q n k : ℕ) :
    Matrix (Fin (words (List.range q) n).length) (Fin (words (List.range q) n).length) F :=
  fun s t => if dist (words (List.range q) n)[s.1] (words (List.range q) n)[t.1] = k then 1 else 0

/-- Summing `1` over the elements of a list that pass a test counts them. -/
theorem sum_map_ite_eq_length {α : Type*} (L : List α) (p : α → Bool) :
    (L.map fun z => if p z then (1 : F) else 0).sum = ((L.filter p).length : F) := by
  induction L with
  | nil => simp
  | cons z L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    by_cases h : p z
    · simp [h, add_comm]
    · simp [h]

/-- For `q ≥ 2`, the entry of `A_i A_j` at a pair of words `(x, y)` is the intersection number
`p^k_{ij}` for `k := d(x, y)`, which is the matrix form of `A_i A_j = ∑_k p^k_{ij} A_k`. -/
theorem distMatrix_mul (hq : 2 ≤ q) (i j : ℕ) (s t : Fin (words (List.range q) n).length) :
    (distMatrix F q n i * distMatrix F q n j) s t =
      (intersectionNumber n q i j
        (dist (words (List.range q) n)[s.1] (words (List.range q) n)[t.1]) : F) := by
  rw [← count_eq hq (List.getElem_mem _) (List.getElem_mem _), Matrix.mul_apply, count,
    ← sum_map_ite_eq_length]
  refine Eq.trans ?_ (Fin.sum_univ_fun_getElem _ (fun z =>
    if (dist (words (List.range q) n)[s.1] z == i &&
      dist z (words (List.range q) n)[t.1] == j) then (1 : F) else 0))
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [distMatrix, Bool.and_eq_true, beq_iff_eq, ite_mul, one_mul, zero_mul]
  split_ifs <;> simp_all

/-- The words, as a list. -/
abbrev wordList (q n : ℕ) : List (List ℕ) := words (List.range q) n

/-- The distance of two words of length `n` is at most `n`. -/
theorem dist_getElem_le (s t : Fin (wordList q n).length) :
    dist (wordList q n)[s.1] (wordList q n)[t.1] < n + 1 := by
  have := dist_le_length (wordList q n)[s.1] (wordList q n)[t.1]
  rw [length_of_mem_words (List.getElem_mem _)] at this
  omega

/-- The map `x ↦ ∑_k x_k A_k` from `𝒜(H(n, q))` to the matrices indexed by the words. -/
noncomputable def toMatrix (hq : 2 ≤ q) (x : HammingSchemeBoseMesnerAlgebras n q hq F) :
    Matrix (Fin (wordList q n).length) (Fin (wordList q n).length) F :=
  ∑ k : Fin (n + 1), x k • distMatrix F q n k

/-- The entry of `∑_k x_k A_k` at a pair of words `(x, y)` is the coefficient `x_k` for
`k := d(x, y)`. -/
theorem toMatrix_apply (hq : 2 ≤ q) (x : HammingSchemeBoseMesnerAlgebras n q hq F)
    (s t : Fin (wordList q n).length) :
    toMatrix F hq x s t = x ⟨dist (wordList q n)[s.1] (wordList q n)[t.1], dist_getElem_le s t⟩ := by
  rw [toMatrix, Matrix.sum_apply, Finset.sum_eq_single ⟨_, dist_getElem_le s t⟩]
  · simp [distMatrix]
  · intro k _ hk
    simp only [Matrix.smul_apply, distMatrix, smul_eq_mul]
    rw [ite_eq_right (fun h => hk (Fin.ext h.symm)), mul_zero]
  · simp

/-- The map `x ↦ ∑_k x_k A_k` preserves products. -/
theorem toMatrix_mul (hq : 2 ≤ q) (x y : HammingSchemeBoseMesnerAlgebras n q hq F) :
    toMatrix F hq (x * y) = toMatrix F hq x * toMatrix F hq y := by
  ext s t
  rw [toMatrix_apply, toMatrix, toMatrix, Finset.sum_mul, Matrix.sum_apply, StructAlg.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm, Matrix.smul_apply, distMatrix_mul F hq, smul_eq_mul]
  simp only [tensor]
  ring

/-- The map `x ↦ ∑_k x_k A_k` is injective, since its entry at `(0 ⋯ 0, 1 ⋯ 1 0 ⋯ 0)` with `k`
letters `1` is `x_k`. -/
theorem toMatrix_injective (hq : 2 ≤ q) : Function.Injective (toMatrix F hq (n := n)) := by
  intro x y hxy
  refine StructAlg.ext fun k => ?_
  obtain ⟨a, ha, hza⟩ := List.mem_iff_getElem.1 (replicate_mem_words hq n)
  obtain ⟨b, hb, hzb⟩ := List.mem_iff_getElem.1 (wordAt_mem_words hq (n := n) (k := k) (by omega))
  have := congrFun (congrFun hxy ⟨a, ha⟩) ⟨b, hb⟩
  rw [toMatrix_apply, toMatrix_apply] at this
  simp only [hza, hzb, dist_replicate_wordAt (Nat.lt_succ_iff.1 k.2)] at this
  exact this

end Model


open Properties

/-- The basis element `A_0` is a left identity: `p^k_{0j} = δ_{jk}`. -/
theorem tensor_zero_left (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] (j k : Fin (n + 1)) :
    tensor n q F 0 j k = if j = k then 1 else 0 := by
  rw [tensor, Fin.val_zero, intersectionNumber_eq_count,
    count_zero_left _ (replicate_mem_words hq n), dist_replicate_wordAt (Nat.lt_succ_iff.1 k.2)]
  by_cases h : j = k
  · rw [ite_eq_left (congrArg Fin.val h).symm, ite_eq_left h, Nat.cast_one]
  · rw [ite_eq_right (fun h' => h (Fin.ext h'.symm)), ite_eq_right h, Nat.cast_zero]

/-- The basis element `A_0` is a right identity: `p^k_{i0} = δ_{ik}`. -/
theorem tensor_zero_right (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] (i k : Fin (n + 1)) :
    tensor n q F i 0 k = if i = k then 1 else 0 := by
  rw [tensor, Fin.val_zero, intersectionNumber_eq_count,
    count_zero_right _ (wordAt_mem_words hq (Nat.lt_succ_iff.1 k.2)),
    dist_replicate_wordAt (Nat.lt_succ_iff.1 k.2)]
  by_cases h : i = k
  · rw [ite_eq_left (congrArg Fin.val h).symm, ite_eq_left h, Nat.cast_one]
  · rw [ite_eq_right (fun h' => h (Fin.ext h'.symm)), ite_eq_right h, Nat.cast_zero]

/-- For every `n`, every `q ≥ 2`, and every field `F`, the Bose-Mesner algebra `𝒜(H(n, q))` is
associative, since `x ↦ ∑_k x_k A_k` embeds it into the matrices indexed by the words. -/
theorem isAssociative (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] :
    IsAssociative (HammingSchemeBoseMesnerAlgebras n q hq F) :=
  IsAssociative.of_injective (toMatrix_injective F hq) (toMatrix_mul F hq)
    (isAssociative_iff.2 fun a b c => Matrix.mul_assoc a b c)

/-- For every `n`, every `q ≥ 2`, and every field `F`, the Bose-Mesner algebra `𝒜(H(n, q))` is
unital, with identity `A_0`. -/
theorem isUnital (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] :
    Properties.IsUnital (HammingSchemeBoseMesnerAlgebras n q hq F) :=
  StructAlg.isUnital_of_tensor 0 (tensor_zero_left n q hq F) (tensor_zero_right n q hq F)

/-- For every `n`, every `q ≥ 2`, and every field `F`, the Bose-Mesner algebra `𝒜(H(n, q))` is
commutative: `p^k_{ij} = p^k_{ji}`, since the distance is symmetric. -/
theorem isCommutative (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] :
    IsCommutative (HammingSchemeBoseMesnerAlgebras n q hq F) :=
  StructAlg.isCommutative_iff_tensor.2 fun i j k => by
    have hk := Nat.lt_succ_iff.1 k.2
    rw [tensor, tensor, intersectionNumber_eq_count, count_comm,
      count_eq hq (wordAt_mem_words hq hk) (replicate_mem_words hq n), dist_comm,
      dist_replicate_wordAt hk]


/-- The commutative ring structure of `𝒜(H(n, q))`, with identity `A_0`. -/
noncomputable instance instCommRing (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] :
    CommRing (HammingSchemeBoseMesnerAlgebras n q hq F) :=
  { StructAlg.ring (StructAlg.basis 0) (StructAlg.basis_mul_of_tensor (tensor_zero_left n q hq F))
      (StructAlg.mul_basis_of_tensor (tensor_zero_right n q hq F))
      (isAssociative_iff.1 (isAssociative n q hq F)) with
    mul_comm := isCommutative_iff.1 (isCommutative n q hq F) }

/-- The algebra structure of `𝒜(H(n, q))` over `F`. -/
noncomputable instance instAlgebra (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] :
    Algebra F (HammingSchemeBoseMesnerAlgebras n q hq F) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- For `i ≠ j`, no word `z` has `d(x, z) = i` and `d(z, x) = j`. -/
theorem count_self_of_ne {q n : ℕ} (x : List ℕ) {i j : ℕ} (hij : i ≠ j) : count q n x x i j = 0 := by
  unfold count
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro z _ h
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, dist_comm z x] at h
  exact hij (h.1.symm.trans h.2)

/-- For `q ≥ 2` and `k ≤ n`, some word is at distance `k` from `0 ⋯ 0`. -/
theorem count_self_pos {q n : ℕ} (hq : 2 ≤ q) {k : ℕ} (hk : k ≤ n) :
    0 < count q n (List.replicate n 0) (List.replicate n 0) k k := by
  unfold count
  refine List.length_pos_of_mem (a := wordAt n k) (List.mem_filter.2 ⟨wordAt_mem_words hq hk, ?_⟩)
  rw [dist_comm (wordAt n k), dist_replicate_wordAt hk]
  simp

section Semisimple

variable {n q : ℕ} {hq : 2 ≤ q} {F : Type*} [Field F]

/-- The map `x ↦ ∑_k x_k A_k` sends `0` to `0`. -/
theorem toMatrix_zero : toMatrix F hq (0 : HammingSchemeBoseMesnerAlgebras n q hq F) = 0 := by
  simp [toMatrix]

/-- The map `x ↦ ∑_k x_k A_k` preserves positive powers. -/
theorem toMatrix_pow (x : HammingSchemeBoseMesnerAlgebras n q hq F) :
    ∀ m : ℕ, toMatrix F hq (x ^ (m + 1)) = toMatrix F hq x ^ (m + 1)
  | 0 => by rw [zero_add, pow_one, pow_one]
  | m + 1 => by rw [pow_succ x (m + 1), toMatrix_mul, toMatrix_pow x m, ← pow_succ]

/-- The trace of `∑_k x_k A_k` is `N x_0`, for the number `N` of words, since the diagonal entries
are those of `A_0`. -/
theorem trace_toMatrix (x : HammingSchemeBoseMesnerAlgebras n q hq F) :
    (toMatrix F hq x).trace = ((wordList q n).length : F) * x 0 := by
  have h : ∀ s : Fin (wordList q n).length, toMatrix F hq x s s = x 0 := fun s => by
    rw [toMatrix_apply]
    exact congrArg x (Fin.ext (dist_self _))
  simp only [Matrix.trace, Matrix.diag_apply, h, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- The coefficient of `A_0` in `x A_k` is `c_k x_k`, where `c_k := p^0_{kk}` is the number of words
at distance `k` from `0 ⋯ 0`. -/
theorem mul_basis_apply_zero (x : HammingSchemeBoseMesnerAlgebras n q hq F) (k : Fin (n + 1)) :
    (x * StructAlg.basis k : HammingSchemeBoseMesnerAlgebras n q hq F) 0 = (count q n (List.replicate n 0) (List.replicate n 0) k k : F) * x k := by
  rw [StructAlg.mul_apply, Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · rw [StructAlg.basis_apply, ite_eq_left rfl, mul_one, tensor, Fin.val_zero, intersectionNumber_eq_count]
      simp [wordAt]
    · intro j _ hj
      rw [StructAlg.basis_apply, ite_eq_right (Ne.symm hj), mul_zero]
    · simp
  · intro i _ hik
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = k
    · subst hj
      rw [tensor, Fin.val_zero, intersectionNumber_eq_count,
        show wordAt n 0 = List.replicate n 0 by simp [wordAt],
        count_self_of_ne _ (fun h => hik (Fin.ext h)), Nat.cast_zero, zero_mul, zero_mul]
    · rw [StructAlg.basis_apply, ite_eq_right (Ne.symm hj), mul_zero]
  · simp

end Semisimple

/-- For every `n`, every `q ≥ 2`, and every field `F` of characteristic `0`, the Bose-Mesner algebra
`𝒜(H(n, q))` is semisimple: if `x` is nilpotent, then so is `x A_k` for every `k`, so the trace
`N c_k x_k` of the nilpotent matrix `∑_m (x A_k)_m A_m` vanishes, and `N c_k ≠ 0` forces `x_k = 0`;
a reduced commutative algebra of finite dimension is semisimple. -/
theorem isSemisimple (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] [CharZero F] :
    IsSemisimple (HammingSchemeBoseMesnerAlgebras n q hq F) := by
  have : IsArtinianRing (HammingSchemeBoseMesnerAlgebras n q hq F) := .of_finite F _
  have : IsReduced (HammingSchemeBoseMesnerAlgebras n q hq F) := ⟨fun x hx => by
    refine StructAlg.ext fun k => ?_
    have hy : IsNilpotent (x * StructAlg.basis k) := (Commute.all _ _).isNilpotent_mul_right hx
    obtain ⟨m, hm⟩ := hy
    have hM : IsNilpotent (toMatrix F hq (x * StructAlg.basis k)) :=
      ⟨m + 1, by rw [← toMatrix_pow, pow_succ, hm, zero_mul, toMatrix_zero]⟩
    have ht := (Matrix.isNilpotent_trace_of_isNilpotent hM).eq_zero
    rw [trace_toMatrix, mul_basis_apply_zero] at ht
    have hL : ((wordList q n).length : F) ≠ 0 :=
      Nat.cast_ne_zero.2 (List.length_pos_of_mem (replicate_mem_words hq n)).ne'
    have hc : (count q n (List.replicate n 0) (List.replicate n 0) k k : F) ≠ 0 :=
      Nat.cast_ne_zero.2 (count_self_pos hq (Nat.lt_succ_iff.1 k.2)).ne'
    rw [StructAlg.zero_apply]
    exact (mul_eq_zero.1 ((mul_eq_zero.1 ht).resolve_left hL)).resolve_left hc⟩
  exact IsArtinianRing.isSemisimpleRing_of_isReduced _

end Catalogue.HammingSchemeBoseMesnerAlgebras
