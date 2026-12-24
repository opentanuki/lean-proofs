import Catalogue.TruncatedFreePreLieAlgebras
import Catalogue.Properties.Support.Nonassociative

/-! The property of the truncated free pre-Lie algebras `𝒯_{≤N}` on one generator that the record
O000242 asserts: `𝒯_{≤N}` is nilpotent over every field (`isNilpotentAlgebra`), because grafting
adds numbers of vertices, so that every product of more than `N` basis trees vanishes.

The basis trees are level sequences: lists of depths starting with the root depth `0`, with every
other depth at least `1` and steps of at most one between consecutive depths (`Valid`). Grafting a
valid tree onto a valid tree gives a valid tree with the sum of the numbers of vertices
(`graft_valid`), and the normalization of a valid tree keeps it valid and keeps its number of
vertices (`normalize_valid`), since its subtrees cover all vertices but the root
(`splitAux_spec`). So every basis tree is valid with between `1` and `N` vertices
(`basisTrees_valid`), and the coefficient of `U` in `S ↷ T` is nonzero only when `U` has
`|S| + |T|` vertices (`mem_graftAll`). The number of vertices is then a weight that the product
does not lower. -/

namespace Catalogue.TruncatedFreePreLieAlgebras

open Properties

/-- The relation of consecutive depths in a level sequence: the next depth is at most one more. -/
def Step (a b : ℕ) : Prop := b ≤ a + 1

/-- A level sequence of a rooted tree: the root depth `0`, then depths at least `1`, with steps of
at most one between consecutive depths. -/
def Valid (l : List ℕ) : Prop :=
  ∃ rest, l = 0 :: rest ∧ (∀ x ∈ rest, 1 ≤ x) ∧ List.IsChain Step l

/-- For depths at least `1`, `splitAux` cuts a list into an open part without the depth `1` and
blocks `1 :: B'` with depths at least `2` in `B'`, which together give back the list. -/
theorem splitAux_spec : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) →
    (splitAux l).1 ++ (splitAux l).2.flatten = l ∧
    (∀ x ∈ (splitAux l).1, 2 ≤ x) ∧
    (∀ B ∈ (splitAux l).2, ∃ B', B = 1 :: B' ∧ ∀ x ∈ B', 2 ≤ x)
  | [], _ => by simp [splitAux]
  | d :: rest, h => by
    have ih := splitAux_spec rest fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hd := h d List.mem_cons_self
    by_cases hd1 : d = 1
    · subst hd1
      simp only [splitAux, ↓reduceIte, List.flatten_cons, List.nil_append, List.cons_append,
        List.not_mem_nil, false_imp_iff, implies_true, List.mem_cons, forall_eq_or_imp, true_and]
      exact ⟨congrArg _ ih.1, ⟨_, rfl, ih.2.1⟩, ih.2.2⟩
    · simp only [splitAux, hd1, ↓reduceIte, List.cons_append, List.mem_cons, forall_eq_or_imp]
      exact ⟨congrArg _ ih.1, ⟨by omega, ih.2.1⟩, ih.2.2⟩

/-- A concatenation of blocks `1 :: B'` with depths at least `1` and steps of at most one, after a
root, has steps of at most one. -/
theorem chain_flatten : ∀ (Bs : List (List ℕ)) (d : ℕ),
    (∀ B ∈ Bs, (∃ B', B = 1 :: B') ∧ (∀ x ∈ B, 1 ≤ x) ∧ List.IsChain Step B) →
    List.IsChain Step (d :: Bs.flatten) ∧ ∀ x ∈ Bs.flatten, 1 ≤ x
  | [], d, _ => by simp
  | B :: Bs, d, h => by
    obtain ⟨⟨B', rfl⟩, hB1, hBc⟩ := h _ List.mem_cons_self
    have ih := chain_flatten Bs 1 fun C hC => h C (List.mem_cons_of_mem _ hC)
    refine ⟨?_, ?_⟩
    · rw [List.flatten_cons, List.cons_append]
      refine List.isChain_cons.2 ⟨fun y hy => by simp at hy; simp [Step, hy], ?_⟩
      refine List.isChain_append.2 ⟨hBc, ih.1.tail, fun x hx y hy => ?_⟩
      have hx1 : 1 ≤ x := hB1 x (List.mem_of_getLast? hx)
      have : y = 1 := by
        rcases Bs with _ | ⟨C, Cs⟩
        · simp at hy
        · obtain ⟨⟨C', rfl⟩, -, -⟩ := h C (by simp)
          simp at hy; exact hy.symm
      simp only [Step]; omega
    · intro x hx
      rw [List.flatten_cons, List.mem_append] at hx
      exact hx.elim (hB1 x) (ih.2 x)


/-- Normalizing a level sequence with root `0` and enough fuel keeps its length and its validity. -/
theorem normalize_valid : ∀ (f : ℕ) (l : List ℕ), Valid l → l.length ≤ f →
    Valid (normalize f l) ∧ (normalize f l).length = l.length
  | 0, l, ⟨rest, hl, _, _⟩, hf => by subst hl; simp at hf
  | f + 1, l, ⟨rest, hl, hrest, hchain⟩, hf => by
    subst hl
    have hsp := splitAux_spec rest hrest
    -- the subtrees of the root, which cover `rest`
    have hopen : (splitAux rest).1 = [] := by
      rcases rest with _ | ⟨d, r⟩
      · rfl
      · have h1 : d ≤ 1 := by
          have := List.isChain_cons_cons.1 hchain
          exact this.1
        have h2 : 1 ≤ d := hrest d List.mem_cons_self
        have : d = 1 := by omega
        subst this
        simp [splitAux]
    have hcover : (subtrees rest).flatten = rest := by
      have := hsp.1
      rw [hopen, List.nil_append] at this
      exact this
    -- each subtree, shifted to depth `0`, is valid and shorter than the fuel
    have hsub : ∀ b ∈ subtrees rest, Valid (b.map (· - 1)) ∧ b.length ≤ f ∧
        ∃ b', b = 1 :: b' ∧ ∀ x ∈ b', 2 ≤ x := by
      intro b hb
      obtain ⟨b', rfl, hb'⟩ := hsp.2.2 b hb
      have hinf : (1 :: b') <:+: rest := by
        rw [← hcover]; exact List.infix_of_mem_flatten hb
      have hbc : List.IsChain Step (1 :: b') := hchain.tail.infix hinf
      refine ⟨⟨b'.map (· - 1), by simp, fun x hx => ?_, ?_⟩, ?_, b', rfl, hb'⟩
      · simp only [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have := hb' y hy; omega
      · exact List.isChain_map_of_isChain _ (fun a c h => by simp only [Step] at h ⊢; omega) hbc
      · have := hinf.length_le
        simp only [List.length_cons] at hf this ⊢
        omega
    set g : List ℕ → List ℕ := fun b => (normalize f (b.map (· - 1))).map (· + 1)
    have hg : ∀ b ∈ subtrees rest, (∃ B', g b = 1 :: B') ∧ (∀ x ∈ g b, 1 ≤ x) ∧
        List.IsChain Step (g b) ∧ (g b).length = b.length := by
      intro b hb
      obtain ⟨hv, hlen, -⟩ := hsub b hb
      obtain ⟨⟨r, hr, hr1, hrc⟩, hlen'⟩ :=
        normalize_valid f (b.map (· - 1)) hv (by simp only [List.length_map]; exact hlen)
      refine ⟨⟨r.map (· + 1), by simp only [g, hr, List.map_cons, zero_add]⟩, fun x hx => ?_,
        ?_, ?_⟩
      · simp only [g, List.mem_map] at hx
        obtain ⟨y, -, rfl⟩ := hx; omega
      · exact List.isChain_map_of_isChain _ (fun a c h => by simp only [Step] at h ⊢; omega) hrc
      · simp only [g, List.length_map, hlen']
    have hperm := List.perm_insertionSort (fun u v => lexGE u v = true) ((subtrees rest).map g)
    have hblocks : ∀ B ∈ ((subtrees rest).map g).insertionSort (fun u v => lexGE u v = true),
        (∃ B', B = 1 :: B') ∧ (∀ x ∈ B, 1 ≤ x) ∧ List.IsChain Step B := by
      intro B hB
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (hperm.subset hB)
      exact ⟨(hg b hb).1, (hg b hb).2.1, (hg b hb).2.2.1⟩
    have hnorm : normalize (f + 1) (0 :: rest) = 0 ::
        (((subtrees rest).map g).insertionSort (fun u v => lexGE u v = true)).flatten := rfl
    obtain ⟨hc, h1⟩ := chain_flatten _ 0 hblocks
    refine ⟨⟨_, hnorm, h1, hnorm ▸ hc⟩, ?_⟩
    rw [hnorm, List.length_cons, List.length_cons, hperm.flatten.length_eq, List.length_flatten,
      List.map_map]
    conv_rhs => rw [← hcover, List.length_flatten]
    congr 2
    exact List.map_congr_left fun b hb => (hg b hb).2.2.2

/-- Grafting a valid tree `S` at a vertex `v` of a valid tree `T` gives a valid tree with
`|S| + |T|` vertices. -/
theorem graft_valid {S T : List ℕ} (hS : Valid S) (hT : Valid T) {v : ℕ} (hv : v < T.length) :
    Valid (graft S T v) ∧ (graft S T v).length = S.length + T.length := by
  obtain ⟨Sr, rfl, hSr, hSc⟩ := hS
  obtain ⟨Tr, hTeq, hTr, hTc⟩ := hT
  have ht : T.getD v 0 = T[v] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]; rfl
  have hstep : ∀ (i : ℕ) (h : i + 1 < T.length), T[i + 1] ≤ T[i] + 1 :=
    fun i h => List.isChain_iff_getElem.1 hTc i h
  refine ⟨⟨Tr.take v ++ ((0 :: Sr).map (· + T.getD v 0 + 1) ++ Tr.drop v), ?_, ?_, ?_⟩, ?_⟩
  · simp only [graft, hTeq, List.take_succ_cons, List.drop_succ_cons, List.cons_append,
      List.append_assoc]
  · intro x hx
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with hx | ⟨y, -, rfl⟩ | hx
    · exact hTr x (List.mem_of_mem_take hx)
    · omega
    · exact hTr x (List.mem_of_mem_drop hx)
  · simp only [graft]
    refine List.isChain_append.2 ⟨List.isChain_append.2 ⟨hTc.take _, ?_, ?_⟩, hTc.drop _, ?_⟩
    · exact List.isChain_map_of_isChain _ (fun a c h => by simp only [Step] at h ⊢; omega) hSc
    · intro x hx y hy
      rw [List.take_add_one, List.getElem?_eq_getElem hv] at hx
      simp only [Option.toList_some, List.getLast?_append, List.getLast?_singleton,
        Option.some_or] at hx
      simp only [List.head?_map, List.head?_cons, Option.map_some, Option.mem_def,
        Option.some.injEq] at hy
      simp only [Option.mem_def, Option.some.injEq] at hx
      simp only [Step, ← hx, ← hy, ht]
      omega
    · intro x hx y hy
      rw [List.head?_drop] at hy
      have hy' : ∃ h : v + 1 < T.length, y = T[v + 1] := by
        by_cases h : v + 1 < T.length
        · rw [List.getElem?_eq_getElem h] at hy
          exact ⟨h, (Option.some.inj hy).symm⟩
        · rw [List.getElem?_eq_none (by omega)] at hy; exact absurd hy (by simp)
      obtain ⟨h, rfl⟩ := hy'
      rw [List.getLast?_append] at hx
      simp only [List.getLast?_map, List.getLast?_cons] at hx
      have := hstep v h
      simp only [Option.map_some, Option.some_or, Option.mem_def, Option.some.injEq] at hx
      simp only [Step, ← hx, ht]
      omega
  · simp only [graft, List.length_append, List.length_take, List.length_map, List.length_drop]
    omega

/-- Every element of `dedupAdj l` is an element of `l`. -/
theorem mem_dedupAdj : ∀ {l : List (List ℕ)} {x : List ℕ}, x ∈ dedupAdj l → x ∈ l
  | [], _, h => by simp [dedupAdj] at h
  | [a], _, h => by simpa [dedupAdj] using h
  | a :: b :: l, x, h => by
    simp only [dedupAdj] at h
    split_ifs at h with hab
    · exact List.mem_cons_of_mem _ (mem_dedupAdj h)
    · rcases List.mem_cons.1 h with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_dedupAdj h)

/-- Every tree that grafting produces from valid trees has `|S| + |T|` vertices and is valid. -/
theorem mem_graftAll {S T U : List ℕ} (hS : Valid S) (hT : Valid T) (hU : U ∈ graftAll S T) :
    Valid U ∧ U.length = S.length + T.length := by
  simp only [graftAll, List.mem_map, List.mem_range] at hU
  obtain ⟨v, hv, rfl⟩ := hU
  obtain ⟨hg, hlen⟩ := graft_valid hS hT hv
  obtain ⟨h1, h2⟩ := normalize_valid _ _ hg hlen.le
  exact ⟨h1, h2.trans hlen⟩

/-- The trees with `k + 1` vertices are valid level sequences of length `k + 1`. -/
theorem treesOfSize_valid : ∀ k : ℕ, ∀ U ∈ treesOfSize (k + 1), Valid U ∧ U.length = k + 1
  | 0, U, hU => by
    simp only [treesOfSize, List.mem_singleton] at hU
    subst hU
    exact ⟨⟨[], rfl, by simp, List.isChain_singleton _⟩, rfl⟩
  | k + 1, U, hU => by
    simp only [treesOfSize] at hU
    have h1 := (List.perm_insertionSort _ _).subset (mem_dedupAdj hU)
    obtain ⟨T, hT, hUT⟩ := List.mem_flatMap.1 h1
    obtain ⟨hTv, hTl⟩ := treesOfSize_valid k T hT
    obtain ⟨hv, hl⟩ := mem_graftAll ⟨[], rfl, by simp, List.isChain_singleton _⟩ hTv hUT
    exact ⟨hv, by rw [hl, hTl]; simp; omega⟩

/-- The basis trees are valid and have between `1` and `N` vertices. -/
theorem basisTrees_valid (N : ℕ) :
    ∀ U ∈ basisTrees N, Valid U ∧ 1 ≤ U.length ∧ U.length ≤ N := by
  intro U hU
  simp only [basisTrees, List.mem_flatMap, List.mem_range] at hU
  obtain ⟨k, hk, hU⟩ := hU
  obtain ⟨hv, hl⟩ := treesOfSize_valid k U hU
  exact ⟨hv, by omega, by omega⟩

/-- For every `N` and every field `F`, the truncated free pre-Lie algebra `𝒯_{≤N}` is nilpotent:
every product of `N + 1` elements vanishes. -/
theorem isNilpotentAlgebra (N : ℕ) (F : Type*) [Field F] :
    IsNilpotentAlgebra (TruncatedFreePreLieAlgebras N F) := by
  have hmem : ∀ a : Fin (basisTrees N).length, (basisTrees N).getD a [] ∈ basisTrees N := by
    intro a
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a.2]
    exact List.getElem_mem a.2
  refine StructAlg.isNilpotentAlgebra_of_weight (fun a => ((basisTrees N).getD a []).length)
    (fun a => (basisTrees_valid N _ (hmem a)).2.1) (fun a b c h => ?_) N
    (fun c => (basisTrees_valid N _ (hmem c)).2.2)
  have hc : (basisTrees N).getD c [] ∈ graftAll ((basisTrees N).getD a [])
      ((basisTrees N).getD b []) := by
    by_contra hn
    exact h (by simp only [tensor, List.count_eq_zero_of_not_mem hn, Nat.cast_zero])
  exact (mem_graftAll (basisTrees_valid N _ (hmem a)).1 (basisTrees_valid N _ (hmem b)).1 hc).2.ge

end Catalogue.TruncatedFreePreLieAlgebras
