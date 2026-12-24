import Catalogue.Properties.PartialCyclicShiftMonoidAlgebras
import Catalogue.Properties.Support.StructAlgRings
import Catalogue.Properties.Support.GroupsDiagrams
import Catalogue.Properties.Support.UnprovedAlgebrasRook

/-! The semisimplicity of the complex partial cyclic shift monoid algebras `ℂ[PCS_n]` that the
record O000291 asserts (`isSemisimple`), for the ring structure of
`Catalogue.Properties.Support.StructAlgRings`. It is in a module of its own because that ring
structure is declared in a module that imports `Catalogue.Properties.PartialCyclicShiftMonoidAlgebras`.

* The graph of a word, the pairs `(x + 1, f(x))` over its domain in increasing order (`graph`),
  has the defined values as second components (`map_snd_graph`), and the graph of the inverse word
  consists of the exchanged pairs (`mem_graph_invWord`). Exchanging the components of a list of pairs
  increasing in the first components whose second components are a rotation of an increasing list,
  and sorting again, gives second components that are again such a rotation (`cycSorted_swap`): if
  the values are `B ++ A` for an increasing `A ++ B`, the sorted exchanged list lists the positions
  of `A` and then those of `B`, a rotation of the increasing positions. So the inverse of a partial
  cyclic shift is one (`isCyclicShift_invWord`).
* `ℂ[PCS_n]` is isomorphic as a ring to the monoid algebra of the partial cyclic shifts
  (`ringEquivMonoidAlgebra`), and `Catalogue.Properties.UnprovedAlgebras.isSemisimple_partialMaps`
  applies to it. -/

namespace Catalogue.PartialCyclicShiftMonoidAlgebras

open Properties Properties.UnprovedAlgebras

/-- The order of pairs by their first components. -/
def FstLt (p q : ℕ × ℕ) : Prop := p.1 < q.1

instance : Std.Irrefl FstLt := ⟨fun p => lt_irrefl p.1⟩

instance : Std.Antisymm FstLt := ⟨fun _ _ h h' => absurd (h.trans h') (lt_irrefl _)⟩

/-- A list of pairs increasing in the first components whose second components are a rotation of
an increasing list: exchanging the components of every pair and sorting by the new first
components gives a list whose second components are again a rotation of an increasing list. -/
theorem cycSorted_swap {L L' : List (ℕ × ℕ)} (hL : L.Pairwise FstLt) (hL' : L'.Pairwise FstLt)
    (hc : CycSorted (L.map Prod.snd)) (hmem : ∀ a b, (a, b) ∈ L' ↔ (b, a) ∈ L) :
    CycSorted (L'.map Prod.snd) := by
  obtain ⟨S, hS, j, hj⟩ := hc
  rcases eq_or_ne S [] with rfl | hne
  · rw [List.rotate_nil, List.map_eq_nil_iff] at hj
    subst hj
    have : L' = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
      have := (hmem p.1 p.2).mp hp
      simp at this
    rw [this]
    exact ⟨[], List.Pairwise.nil, 0, rfl⟩
  have hlen : j % S.length ≤ S.length := (Nat.mod_lt _ (List.length_pos_of_ne_nil hne)).le
  rw [← List.rotate_mod, List.rotate_eq_drop_append_take hlen] at hj
  set A := S.take (j % S.length)
  set B := S.drop (j % S.length)
  set LB := L.take B.length
  set LA := L.drop B.length
  have hLB : LB.map Prod.snd = B := by
    rw [List.map_take, hj, List.take_left' rfl]
  have hLA : LA.map Prod.snd = A := by
    rw [List.map_drop, hj, List.drop_left' rfl]
  have hsplit : L = LB ++ LA := (List.take_append_drop _ L).symm
  set M := LA.map Prod.swap ++ LB.map Prod.swap
  have hSAB : S = A ++ B := (List.take_append_drop _ S).symm
  have hMfst : M.map Prod.fst = S := by
    simp only [M, List.map_append, List.map_map]
    rw [hSAB, ← hLA, ← hLB]
    rfl
  have hM : M.Pairwise FstLt := by
    have : (M.map Prod.fst).Pairwise (· < ·) := hMfst ▸ hS
    rwa [List.pairwise_map] at this
  have hML : L' = M := by
    refine List.Pairwise.eq_of_mem_iff hL' hM fun p => ?_
    rw [show p = (p.1, p.2) from rfl, hmem]
    simp only [M, List.mem_append, List.mem_map, Prod.exists]
    conv_lhs => rw [hsplit, List.mem_append]
    constructor
    · rintro (h | h)
      · exact Or.inr ⟨p.2, p.1, h, rfl⟩
      · exact Or.inl ⟨p.2, p.1, h, rfl⟩
    · rintro (⟨a, b, h, he⟩ | ⟨a, b, h, he⟩)
      · simp only [Prod.swap, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact Or.inr h
      · simp only [Prod.swap, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact Or.inl h
  rw [hML]
  refine ⟨L.map Prod.fst, ?_, LB.length, ?_⟩
  · rwa [List.pairwise_map]
  · simp only [M, List.map_append, List.map_map]
    conv_rhs => rw [hsplit, List.map_append]
    rw [show LB.length = (LB.map Prod.fst).length by simp, List.rotate_append_length_eq]
    rfl

/-- The pairs `(x + 1, f(x))` for the positions `x < n` of the domain of a word, in increasing
order of `x`. -/
def graph (n : ℕ) (f : List ℕ) : List (ℕ × ℕ) :=
  ((List.range n).filter fun x => f.getD x 0 != 0).map fun x => (x + 1, f.getD x 0)

theorem graph_pairwise (n : ℕ) (f : List ℕ) : (graph n f).Pairwise FstLt := by
  unfold graph
  rw [List.pairwise_map]
  exact (List.pairwise_lt_range.filter _).imp fun h => by simp only [FstLt]; omega

/-- The second components of the graph are the defined values in the order of the domain. -/
theorem map_snd_graph {n : ℕ} {f : List ℕ} (hf : f.length = n) :
    (graph n f).map Prod.snd = f.filter (· != 0) := by
  have hf' : f = (List.range n).map fun x => f.getD x 0 := by
    apply List.ext_getElem (by simp [hf])
    intro i h₁ h₂
    simp [List.getD_eq_getElem?_getD, h₁]
  conv_rhs => rw [hf', List.filter_map]
  simp only [graph, List.map_map]
  rfl

theorem mem_graph {n a b : ℕ} {f : List ℕ} :
    (a, b) ∈ graph n f ↔ 1 ≤ a ∧ a - 1 < n ∧ f.getD (a - 1) 0 = b ∧ b ≠ 0 := by
  simp only [graph, List.mem_map, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨x, ⟨hx, h0⟩, rfl, rfl⟩
    exact ⟨by omega, by simpa using hx, by simp, h0⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨a - 1, ⟨h2, by rw [h3]; exact h4⟩, by omega, h3⟩

/-- The graph of the inverse word consists of the exchanged pairs of the graph. -/
theorem mem_graph_invWord {n : ℕ} {f : List ℕ} (hf : IsInjWord f) (hv : ∀ v ∈ f, v ≤ n)
    (a b : ℕ) :
    (a, b) ∈ graph n (invWord n f) ↔ (b, a) ∈ graph n f := by
  rw [mem_graph, mem_graph]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rw [getD_invWord f ⟨a - 1, h2⟩] at h3
    obtain ⟨x, hx, hfx⟩ := exists_of_invVal_ne_zero hf ⟨a - 1, h2⟩ (h3 ▸ h4)
    simp only at hfx
    refine ⟨by omega, by omega, ?_, by omega⟩
    rw [show b - 1 = x by omega, hfx]
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    have ha : a ≤ n := h3 ▸ getD_le hv (b - 1)
    refine ⟨by omega, by omega, ?_, by omega⟩
    rw [getD_invWord f ⟨a - 1, by omega⟩]
    have := (invVal_eq_succ_iff hf ⟨b - 1, h2⟩ ⟨a - 1, by omega⟩).mpr (by
      rw [wordFun, valFin_eq_some_iff]
      simp only
      omega)
    simp only at this
    omega

/-- The inverse word of a partial cyclic shift is a partial cyclic shift. -/
theorem isCyclicShift_invWord {n : ℕ} {f : List ℕ} (hl : f.length = n) (hv : ∀ v ∈ f, v ≤ n)
    (hc : IsCyclicShift f = true) : IsCyclicShift (invWord n f) = true := by
  have hinj : IsInjWord f := by
    simp only [IsCyclicShift, Bool.and_eq_true, decide_eq_true_eq] at hc
    unfold IsInjWord
    convert hc.1 using 2
    funext x
    by_cases hx : x = 0 <;> simp [hx]
  rw [isCyclicShift_iff] at hc ⊢
  rw [← map_snd_graph (length_invWord f)]
  rw [← map_snd_graph hl] at hc
  exact cycSorted_swap (graph_pairwise n f) (graph_pairwise n _) hc
    (mem_graph_invWord hinj hv)

/-- The partial cyclic shifts of `{1, …, n}` as a monoid of partial maps, whose elements are those
of `elems n`. -/
def pcsMonoid (n : ℕ) : ListMonoid (List ℕ) :=
  ListMonoid.partialMaps n IsCyclicShift (List.mem_filter.mp (pid_mem_elems n)).2
    (fun _ _ hfl hfv hgl hgv hf hg => (List.mem_filter.mp
      (pmul_mem_elems (mem_elems hfl hfv hf) (mem_elems hgl hgv hg))).2)

/-- `F[PCS_n]`, given by structure constants, is isomorphic as a ring to the monoid algebra of the
partial cyclic shifts. -/
noncomputable def ringEquivMonoidAlgebra (n : ℕ) (F : Type*) [Field F] :
    PartialCyclicShiftMonoidAlgebras n F ≃+* MonoidAlgebra F (pcsMonoid n).Carrier :=
  { GroupsDiagrams.coordEquiv (T := tensor n F) ((pcsMonoid n).basis F) with
    map_mul' := GroupsDiagrams.coordEquiv_mul ((pcsMonoid n).basis F) fun i j k =>
      ((pcsMonoid n).basis_repr_mul F i j k).symm }

/-- The complex partial cyclic shift monoid algebra `ℂ[PCS_n]` is semisimple. -/
theorem isSemisimple (n : ℕ) : IsSemisimple (PartialCyclicShiftMonoidAlgebras n ℂ) := by
  rw [isSemisimple_congr (ringEquivMonoidAlgebra n ℂ)]
  refine isSemisimple_partialMaps (fun f _ _ hc => ?_) (fun f hl hv hc =>
    isCyclicShift_invWord hl hv hc)
  simp only [IsCyclicShift, Bool.and_eq_true, decide_eq_true_eq] at hc
  unfold IsInjWord
  convert hc.1 using 2
  funext x
  by_cases hx : x = 0 <;> simp [hx]

end Catalogue.PartialCyclicShiftMonoidAlgebras
