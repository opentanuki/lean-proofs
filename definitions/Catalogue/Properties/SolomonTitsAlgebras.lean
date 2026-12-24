import Catalogue.SolomonTitsAlgebras
import Catalogue.Properties.Support.MatricesSemigroups

/-! The properties of the Solomon-Tits algebras `Σ_n` that the record O000298 asserts, and their
commutativity, which the record does not state. An ordered set partition `(A_1, …, A_k)` of
`{1, …, n}` is the word `w` with `w_x := i` for `x ∈ A_i`, and the product of words `a, b` gives
`x` the value `1 + r`, where `r` is the number of distinct keys `(n + 1) a_y + b_y` below the key of
`x`. Write `rank K k` for the number of distinct values below `k` in a list `K` of keys
(`length_eraseDups_filter`).

* The dense rank depends only on the order of the keys: for `φ` strictly increasing on the keys,
  `rank (φ K) (φ k) = rank K k` (`rank_map`). Since `(n + 1) x + y` orders the pairs with `y ≤ n`
  lexicographically (`lex_lt`), both bracketings of a product of three words are the dense ranks
  of the keys `(n + 1)^2 a_x + (n + 1) b_x + c_x`, so the product is associative on the words of
  length `n` with values at most `n` (`mul_assoc`).
* The product of two ordered set partitions is one (`mul_mem_elems`), since the dense ranks of `m`
  distinct keys are `0, …, m - 1`. So `Σ_n` is associative (`isAssociative`).
* An ordered set partition is its own dense rank (`rank_add_one_of_isPacked`), so the partition
  `(1, …, 1)` with one block is a two-sided identity and `Σ_n` is unital (`isUnital`).
* `Σ_n` is commutative for `n ≤ 1` (`isCommutative`), and not commutative for `n ≥ 2`, since
  `A := ({1}, {2, …, n})` and `B := ({2, …, n}, {1})` satisfy `AB = A` and `BA = B`
  (`not_isCommutative`). -/

namespace Catalogue

open OpenTanuki Properties

namespace SolomonTitsAlgebras

/-! ### Dense ranks -/

/-- The number of distinct values below `k` in the list of keys `K`. -/
def rank (K : List ℕ) (k : ℕ) : ℕ :=
  (K.toFinset.filter (· < k)).card

/-- Removing duplicates leaves a list without repetitions. -/
theorem nodup_eraseDups (l : List ℕ) : l.eraseDups.Nodup := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨fun ha => ?_, ih _ (by
        have := List.length_filter_le (fun b => !b == a) as
        simp at h
        omega) _ rfl⟩
      rw [List.mem_eraseDups, List.mem_filter] at ha
      simp at ha

/-- The number of distinct keys below `k`, as the product computes it, is `rank K k`. -/
theorem length_eraseDups_filter (K : List ℕ) (k : ℕ) :
    ((K.filter (· < k)).eraseDups).length = rank K k := by
  rw [← List.toFinset_card_of_nodup (nodup_eraseDups _), rank]
  congr 1
  ext v
  simp [List.mem_eraseDups]

/-- The product of words is the dense rank of the keys `(|a| + 1) a_x + b_x`, plus one. -/
theorem mul_eq (a b : List ℕ) :
    mul a b = (List.zipWith (fun x y => (a.length + 1) * x + y) a b).map
      fun k => rank (List.zipWith (fun x y => (a.length + 1) * x + y) a b) k + 1 := by
  simp only [mul, length_eraseDups_filter]

/-- Dense ranks depend only on the order of the keys: for `φ` strictly increasing on the keys,
`rank (φ K) (φ k) = rank K k`. -/
theorem rank_map {K : List ℕ} {φ : ℕ → ℕ} (hφ : StrictMonoOn φ {k | k ∈ K}) {k : ℕ}
    (hk : k ∈ K) : rank (K.map φ) (φ k) = rank K k := by
  rw [rank, rank, show (K.map φ).toFinset = K.toFinset.image φ by ext; simp, Finset.filter_image,
    Finset.card_image_of_injOn]
  · congr 1
    ext v
    simp only [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => ⟨h.1, (hφ.lt_iff_lt h.1 hk).1 h.2⟩, fun h => ⟨h.1, (hφ.lt_iff_lt h.1 hk).2 h.2⟩⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, List.mem_toFinset, Set.mem_ofPred_eq] at hx hy
    exact hφ.injOn hx.1 hy.1 hxy

/-- Mapping the keys by a strictly increasing `φ` does not change their dense ranks. -/
theorem map_rank_map {K : List ℕ} {φ : ℕ → ℕ} (hφ : StrictMonoOn φ {k | k ∈ K}) :
    (K.map φ).map (fun k => rank (K.map φ) k + 1) = K.map fun k => rank K k + 1 := by
  rw [List.map_map]
  exact List.map_congr_left fun k hk => by simp [rank_map hφ hk]

/-- Dense ranks are weakly increasing. -/
theorem rank_le_rank (K : List ℕ) {k k' : ℕ} (h : k ≤ k') : rank K k ≤ rank K k' :=
  Finset.card_le_card fun v hv => by
    simp only [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, lt_of_lt_of_le hv.2 h⟩

/-- Dense ranks are strictly increasing on the keys. -/
theorem rank_lt_rank {K : List ℕ} {k k' : ℕ} (hk : k ∈ K) (h : k < k') : rank K k < rank K k' :=
  Finset.card_lt_card ⟨fun v hv => by
    simp only [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, lt_trans hv.2 h⟩, fun hs => by
      have := hs (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hk, h⟩)
      simp at this⟩

/-- The dense rank of a key is below the number of distinct keys. -/
theorem rank_lt_card {K : List ℕ} {k : ℕ} (hk : k ∈ K) : rank K k < K.toFinset.card :=
  Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hs => by
    have := hs (List.mem_toFinset.2 hk)
    simp at this⟩

/-- The dense rank of a key is below the number of keys. -/
theorem rank_lt_length {K : List ℕ} {k : ℕ} (hk : k ∈ K) : rank K k < K.length :=
  lt_of_lt_of_le (rank_lt_card hk) (List.toFinset_card_le K)

/-- The dense ranks of the keys are all of `0, …, m - 1`, for `m` the number of distinct keys. -/
theorem exists_rank_eq {K : List ℕ} {r : ℕ} (hr : r < K.toFinset.card) :
    ∃ k ∈ K, rank K r = rank K r ∧ rank K k = r := by
  have himage : K.toFinset.image (rank K) = Finset.range K.toFinset.card := by
    refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hv
      exact Finset.mem_range.2 (rank_lt_card (List.mem_toFinset.1 hk))
    · rw [Finset.card_range, Finset.card_image_of_injOn]
      intro x hx y hy hxy
      simp only [Finset.mem_coe, List.mem_toFinset] at hx hy
      rcases lt_trichotomy x y with h | h | h
      · exact absurd hxy (rank_lt_rank hx h).ne
      · exact h
      · exact absurd hxy (rank_lt_rank hy h).ne'
  obtain ⟨k, hk, hkr⟩ := Finset.mem_image.1 (himage ▸ Finset.mem_range.2 hr)
  exact ⟨k, List.mem_toFinset.1 hk, rfl, hkr⟩

/-! ### Keys -/

/-- The key `m x + y` with `y < m` orders the pairs `(x, y)` lexicographically. -/
theorem lex_lt {m x y x' y' : ℕ} (hy : y < m) (hy' : y' < m) :
    m * x + y < m * x' + y' ↔ x < x' ∨ x = x' ∧ y < y' := by
  constructor
  · intro h
    rcases lt_trichotomy x x' with h1 | rfl | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, by omega⟩
    · have := Nat.mul_le_mul_left m (show x' + 1 ≤ x from h1)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
  · rintro (h1 | ⟨rfl, h2⟩)
    · have := Nat.mul_le_mul_left m (show x + 1 ≤ x' from h1)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    · omega

/-- The key `m x + y` with `y < m` determines `x = (m x + y) / m`. -/
theorem key_div {m x y : ℕ} (hy : y < m) : (m * x + y) / m = x := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy, Nat.add_zero]

/-- The key `m x + y` with `y < m` determines `y = (m x + y) % m`. -/
theorem key_mod {m x y : ℕ} (hy : y < m) : (m * x + y) % m = y := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hy]

/-- Two functions that agree on all pairs from two lists give the same `zipWith`. -/
theorem zipWith_congr_mem {α β γ : Type*} {f g : α → β → γ} :
    ∀ {l₁ : List α} {l₂ : List β}, (∀ x ∈ l₁, ∀ y ∈ l₂, f x y = g x y) →
      List.zipWith f l₁ l₂ = List.zipWith g l₁ l₂
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: l₁, y :: l₂, h => by
    rw [List.zipWith_cons_cons, List.zipWith_cons_cons, h x (by simp) y (by simp),
      zipWith_congr_mem fun x hx y hy => h x (by simp [hx]) y (by simp [hy])]

/-- Reassociating two `zipWith`s whose functions reassociate. -/
theorem zipWith_zipWith_eq {α β γ δ ε ζ : Type*} {f : δ → γ → ζ} {g : α → β → δ}
    {f' : α → ε → ζ} {g' : β → γ → ε} (h : ∀ x y z, f (g x y) z = f' x (g' y z)) :
    ∀ (a : List α) (b : List β) (c : List γ),
      List.zipWith f (List.zipWith g a b) c = List.zipWith f' a (List.zipWith g' b c)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | x :: a, y :: b, z :: c => by
    simp only [List.zipWith_cons_cons, h, zipWith_zipWith_eq h a b c]

/-- An element of a `zipWith` is the function applied to elements of the two lists. -/
theorem exists_of_mem_zipWith {α β γ : Type*} {f : α → β → γ} {l₁ : List α} {l₂ : List β}
    {z : γ} (hz : z ∈ List.zipWith f l₁ l₂) : ∃ x ∈ l₁, ∃ y ∈ l₂, z = f x y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  rw [List.getElem_zipWith]
  exact ⟨_, List.getElem_mem _, _, List.getElem_mem _, rfl⟩

/-! ### Associativity -/

/-- The product is associative on the words of length `n` whose second and third factors have
values at most `n`: both bracketings of `abc` are the dense ranks, plus one, of the keys
`(n + 1)^2 a_x + (n + 1) b_x + c_x`. -/
theorem mul_assoc {n : ℕ} {a b c : List ℕ} (ha : a.length = n) (hb : b.length = n)
    (hc : c.length = n) (hbn : ∀ v ∈ b, v ≤ n) (hcn : ∀ v ∈ c, v ≤ n) :
    mul (mul a b) c = mul a (mul b c) := by
  set KAB := List.zipWith (fun x y => (n + 1) * x + y) a b with hKAB
  set KBC := List.zipWith (fun y z => (n + 1) * y + z) b c with hKBC
  set T := List.zipWith (fun k z => (n + 1) * k + z) KAB c with hT
  have hmulab : mul a b = KAB.map fun k => rank KAB k + 1 := by rw [mul_eq, ha]
  have hmulbc : mul b c = KBC.map fun k => rank KBC k + 1 := by rw [mul_eq, hb]
  have hlab : (mul a b).length = n := by simp [hmulab, KAB, ha, hb]
  have hT' : T = List.zipWith (fun x s => (n + 1) ^ 2 * x + s) a KBC :=
    zipWith_zipWith_eq (fun x y z => by ring) a b c
  -- the left bracketing
  let φ : ℕ → ℕ := fun t => (n + 1) * (rank KAB (t / (n + 1)) + 1) + t % (n + 1)
  have hleft : List.zipWith (fun x y => (n + 1) * x + y) (mul a b) c = T.map φ := by
    rw [hmulab, List.zipWith_map_left, hT, List.map_zipWith]
    refine zipWith_congr_mem fun k _ z hz => ?_
    simp only [φ, key_div (Nat.lt_succ_of_le (hcn z hz)), key_mod (Nat.lt_succ_of_le (hcn z hz))]
  have hφ : StrictMonoOn φ {t | t ∈ T} := by
    intro t ht t' ht' htt'
    obtain ⟨k, hk, z, hz, rfl⟩ := exists_of_mem_zipWith (show t ∈ T from ht)
    obtain ⟨k', hk', z', hz', rfl⟩ := exists_of_mem_zipWith (show t' ∈ T from ht')
    have hz1 := Nat.lt_succ_of_le (hcn z hz)
    have hz1' := Nat.lt_succ_of_le (hcn z' hz')
    simp only [φ, key_div hz1, key_mod hz1, key_div hz1', key_mod hz1']
    rw [lex_lt hz1 hz1'] at htt'
    rw [lex_lt hz1 hz1']
    rcases htt' with h | ⟨rfl, h⟩
    · exact Or.inl (Nat.succ_lt_succ (rank_lt_rank hk h))
    · exact Or.inr ⟨rfl, h⟩
  -- the right bracketing
  let ψ : ℕ → ℕ := fun t => (n + 1) * (t / (n + 1) ^ 2) + (rank KBC (t % (n + 1) ^ 2) + 1)
  have hKBC_lt : ∀ s ∈ KBC, s < (n + 1) ^ 2 := fun s hs => by
    obtain ⟨y, hy, z, hz, rfl⟩ := exists_of_mem_zipWith hs
    have h1 := Nat.mul_le_mul_left (n + 1) (hbn y hy)
    have h2 := hcn z hz
    nlinarith
  have hKBClen : KBC.length = n := by simp [KBC, hb, hc]
  have hKBC_rank : ∀ s ∈ KBC, rank KBC s + 1 < n + 1 := fun s hs => by
    have := rank_lt_length hs
    omega
  have hright : List.zipWith (fun x y => (n + 1) * x + y) a (mul b c) = T.map ψ := by
    rw [hmulbc, List.zipWith_map_right, hT', List.map_zipWith]
    refine zipWith_congr_mem fun x _ s hs => ?_
    simp only [ψ, key_div (hKBC_lt s hs), key_mod (hKBC_lt s hs)]
  have hψ : StrictMonoOn ψ {t | t ∈ T} := by
    intro t ht t' ht' htt'
    obtain ⟨x, -, s, hs, rfl⟩ := exists_of_mem_zipWith (show t ∈ _ from hT' ▸ ht)
    obtain ⟨x', -, s', hs', rfl⟩ := exists_of_mem_zipWith (show t' ∈ _ from hT' ▸ ht')
    simp only [ψ, key_div (hKBC_lt s hs), key_mod (hKBC_lt s hs), key_div (hKBC_lt s' hs'),
      key_mod (hKBC_lt s' hs')]
    rw [lex_lt (hKBC_lt s hs) (hKBC_lt s' hs')] at htt'
    rw [lex_lt (hKBC_rank s hs) (hKBC_rank s' hs')]
    rcases htt' with h | ⟨rfl, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, Nat.succ_lt_succ (rank_lt_rank hs h)⟩
  rw [mul_eq (mul a b) c, hlab, hleft, map_rank_map hφ, mul_eq a (mul b c), ha, hright,
    map_rank_map hψ]

/-! ### Ordered set partitions -/

/-- A word whose values are at most `M` and include each of `1, …, M` is packed. -/
theorem isPacked_of {w : List ℕ} {M : ℕ} (hle : ∀ v ∈ w, v ≤ M)
    (hall : ∀ v, 1 ≤ v → v ≤ M → v ∈ w) : IsPacked w = true := by
  have hmax : w.foldr max 0 ≤ M := by
    clear hall
    induction w with
    | nil => simp
    | cons a w ih =>
      simp only [List.foldr_cons]
      exact max_le (hle a (by simp)) (ih fun v hv => hle v (by simp [hv]))
  simp only [IsPacked, List.all_eq_true, List.mem_range'_1, List.contains_iff_mem]
  exact fun v hv => hall v hv.1 (by omega)

/-- Every value of a word is at most the largest one. -/
theorem le_foldr_max {w : List ℕ} {v : ℕ} (hv : v ∈ w) : v ≤ w.foldr max 0 := by
  induction w with
  | nil => simp at hv
  | cons a w ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hv with rfl | hv
    · exact le_max_left _ _
    · exact le_trans (ih hv) (le_max_right _ _)

/-- In a packed word with positive values, the dense rank of a value `v`, plus one, is `v`: the
values below `v` are exactly `1, …, v - 1`. -/
theorem rank_add_one_of_isPacked {w : List ℕ} (hpos : ∀ v ∈ w, 1 ≤ v) (hp : IsPacked w = true)
    {v : ℕ} (hv : v ∈ w) : rank w v + 1 = v := by
  have hset : w.toFinset.filter (· < v) = Finset.Ico 1 v := by
    ext x
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_Ico]
    refine ⟨fun h => ⟨hpos x h.1, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    simp only [IsPacked, List.all_eq_true, List.mem_range'_1, List.contains_iff_mem] at hp
    exact hp x ⟨h.1, by have := le_foldr_max hv; omega⟩
  rw [rank, hset, Nat.card_Ico]
  have := hpos v hv
  omega

/-- The ordered set partitions of `{1, …, n}` are listed without repetitions. -/
theorem nodup_elems (n : ℕ) : (elems n).Nodup :=
  (nodup_words ((List.nodup_range).map fun _ _ h => by omega) n).filter _

/-- The values of `pid n` are `1, …, n`. -/
theorem mem_pid {n v : ℕ} : v ∈ pid n ↔ 1 ≤ v ∧ v ≤ n := by
  simp only [pid, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨v - 1, by omega, by omega⟩

/-- The ordered set partitions of `{1, …, n}` are the packed words of length `n` with values in
`1, …, n`. -/
theorem mem_elems {n : ℕ} {w : List ℕ} :
    w ∈ elems n ↔ w.length = n ∧ (∀ v ∈ w, 1 ≤ v ∧ v ≤ n) ∧ IsPacked w = true := by
  simp only [elems, List.mem_filter, mem_words, mem_pid, and_assoc]

/-- The product of two ordered set partitions of `{1, …, n}` is one. -/
theorem mul_mem_elems {n : ℕ} {a b : List ℕ} (ha : a ∈ elems n) (hb : b ∈ elems n) :
    mul a b ∈ elems n := by
  rw [mem_elems] at ha hb ⊢
  set K := List.zipWith (fun x y => (n + 1) * x + y) a b with hK
  have hmul : mul a b = K.map fun k => rank K k + 1 := by rw [mul_eq, ha.1]
  have hKlen : K.length = n := by simp [K, ha.1, hb.1]
  refine ⟨by rw [hmul, List.length_map, hKlen], fun v hv => ?_, ?_⟩
  · rw [hmul] at hv
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv
    have := rank_lt_length hk
    omega
  · refine isPacked_of (M := K.toFinset.card) (fun v hv => ?_) fun v hv1 hv2 => ?_
    · rw [hmul] at hv
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv
      exact rank_lt_card hk
    · obtain ⟨k, hk, -, hkr⟩ := exists_rank_eq (K := K) (r := v - 1) (by omega)
      rw [hmul]
      exact List.mem_map.2 ⟨k, hk, by omega⟩

/-- `Σ_n` is associative: the product of ordered set partitions is associative and keeps the
ordered set partitions. -/
theorem isAssociative (n : ℕ) (F : Type*) [Field F] : IsAssociative (SolomonTitsAlgebras n F) :=
  listMonoidTensor_isAssociative (nodup_elems n) (fun _ ha _ hb => mul_mem_elems ha hb)
    fun a ha b hb c hc => by
      rw [mem_elems] at ha hb hc
      exact mul_assoc ha.1 hb.1 hc.1 (fun v hv => (hb.2.1 v hv).2) fun v hv => (hc.2.1 v hv).2

/-- The partition `(1, …, 1)` with a single block is an ordered set partition. -/
theorem replicate_one_mem_elems (n : ℕ) : List.replicate n 1 ∈ elems n := by
  refine mem_elems.2 ⟨by simp, fun v hv => ?_, ?_⟩
  · obtain ⟨hn, rfl⟩ := List.mem_replicate.1 hv
    omega
  · cases n with
    | zero => rfl
    | succ n =>
      exact isPacked_of (M := 1) (fun v hv => (List.eq_of_mem_replicate hv).le) fun v hv1 hv2 =>
        List.mem_replicate.2 ⟨by omega, by omega⟩

/-- A `zipWith` with a constant first list is a `map`. -/
theorem zipWith_replicate_left {α β γ : Type*} (f : α → β → γ) (x : α) :
    ∀ l : List β, List.zipWith f (List.replicate l.length x) l = l.map (f x)
  | [] => rfl
  | y :: l => by simp [List.replicate_succ, zipWith_replicate_left f x l]

/-- A `zipWith` with a constant second list is a `map`. -/
theorem zipWith_replicate_right {α β γ : Type*} (f : α → β → γ) (y : β) :
    ∀ l : List α, List.zipWith f l (List.replicate l.length y) = l.map fun x => f x y
  | [] => rfl
  | x :: l => by simp [List.replicate_succ, zipWith_replicate_right f y l]

/-- `Σ_n` is unital, with the partition `(1, …, 1)` with a single block as the index of its
identity: the product with it, in either order, is the dense rank of the other factor, which is
that factor. -/
theorem isUnital (n : ℕ) (F : Type*) [Field F] : Properties.IsUnital (SolomonTitsAlgebras n F) := by
  refine listMonoidTensor_isUnital (nodup_elems n) (replicate_one_mem_elems n) (fun b hb => ?_)
    fun a ha => ?_
  · obtain ⟨hbl, hbv, hbp⟩ := mem_elems.1 hb
    rw [mul_eq, List.length_replicate, ← hbl, zipWith_replicate_left,
      map_rank_map (fun x _ y _ h => by omega)]
    conv_rhs => rw [← List.map_id b]
    exact List.map_congr_left fun v hv => rank_add_one_of_isPacked (fun v hv => (hbv v hv).1) hbp hv
  · obtain ⟨hal, hav, hap⟩ := mem_elems.1 ha
    rw [mul_eq, ← hal, zipWith_replicate_right,
      map_rank_map (fun x _ y _ h => Nat.add_lt_add_right
        (Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos _)) 1)]
    conv_rhs => rw [← List.map_id a]
    exact List.map_congr_left fun v hv => rank_add_one_of_isPacked (fun v hv => (hav v hv).1) hap hv

/-- `Σ_n` is commutative for `n ≤ 1`, since it then has at most one basis element. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 1) (F : Type*) [Field F] :
    IsCommutative (SolomonTitsAlgebras n F) := by
  refine listMonoidTensor_isCommutative ?_
  interval_cases n <;> decide

/-- For `n = m + 1`, the words `u v ⋯ v` and `v u ⋯ u` of length `n` with `{u, v} = {1, 2}` are
ordered set partitions, the partitions `({1}, {2, …, n})` and `({2, …, n}, {1})` when `u = 1`
and `m ≥ 1`. -/
theorem two_blocks_mem_elems {m u v : ℕ} (hm : 1 ≤ m) (huv : u = 1 ∧ v = 2 ∨ u = 2 ∧ v = 1) :
    u :: List.replicate m v ∈ elems (m + 1) := by
  refine mem_elems.2 ⟨by simp, fun w hw => ?_, isPacked_of (M := 2) (fun w hw => ?_)
    fun w hw1 hw2 => ?_⟩
  · simp only [List.mem_cons, List.mem_replicate] at hw
    omega
  · simp only [List.mem_cons, List.mem_replicate] at hw
    omega
  · simp only [List.mem_cons, List.mem_replicate]
    omega

/-- The product of the two-block partitions `u v ⋯ v` and `v u ⋯ u` is the first one, since the
keys `(n + 1) u + v` and `(n + 1) v + u` are ordered as `u` and `v`. -/
theorem mul_two_blocks {m u v : ℕ} (hm : 1 ≤ m) (huv : u = 1 ∧ v = 2 ∨ u = 2 ∧ v = 1) :
    mul (u :: List.replicate m v) (v :: List.replicate m u) = u :: List.replicate m v := by
  have hK : List.zipWith (fun x y => ((u :: List.replicate m v).length + 1) * x + y)
      (u :: List.replicate m v) (v :: List.replicate m u) =
      (u :: List.replicate m v).map fun x => (m + 1) * x + 3 := by
    simp only [List.length_cons, List.length_replicate, List.zipWith_cons_cons,
      List.zipWith_replicate, min_self, List.map_cons, List.map_replicate, List.cons.injEq]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by ring, congrArg (List.replicate m) (by ring)⟩
  have hmem := mem_elems.1 (two_blocks_mem_elems hm huv)
  rw [mul_eq, hK, map_rank_map (fun x _ y _ h => Nat.add_lt_add_right
    (Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos _)) 3)]
  conv_rhs => rw [← List.map_id (u :: List.replicate m v)]
  exact List.map_congr_left fun w hw =>
    rank_add_one_of_isPacked (fun w hw => (hmem.2.1 w hw).1) hmem.2.2 hw

/-- `Σ_n` is not commutative for `n ≥ 2`: the partitions `A := ({1}, {2, …, n})` and
`B := ({2, …, n}, {1})` satisfy `AB = A` and `BA = B`. -/
theorem not_isCommutative {n : ℕ} (hn : 2 ≤ n) (F : Type*) [Field F] :
    ¬IsCommutative (SolomonTitsAlgebras n F) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  refine listMonoidTensor_not_isCommutative (nodup_elems _)
    (two_blocks_mem_elems hm (Or.inl ⟨rfl, rfl⟩)) (two_blocks_mem_elems hm (Or.inr ⟨rfl, rfl⟩))
    ?_ ?_ ?_
  · rw [mul_two_blocks hm (Or.inl ⟨rfl, rfl⟩)]
    exact two_blocks_mem_elems hm (Or.inl ⟨rfl, rfl⟩)
  · rw [mul_two_blocks hm (Or.inr ⟨rfl, rfl⟩)]
    exact two_blocks_mem_elems hm (Or.inr ⟨rfl, rfl⟩)
  · rw [mul_two_blocks hm (Or.inl ⟨rfl, rfl⟩), mul_two_blocks hm (Or.inr ⟨rfl, rfl⟩)]
    simp

end SolomonTitsAlgebras

end Catalogue
