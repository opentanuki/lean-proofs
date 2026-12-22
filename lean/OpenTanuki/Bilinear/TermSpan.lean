import OpenTanuki.Bilinear.Substitution

/-! Selecting terms of a finite family whose images form a basis of a subspace. -/

namespace OpenTanuki

open Finset Module

variable {F : Type*} [Field F] {M N : Type*} [AddCommGroup M] [Module F M]
  [AddCommGroup N] [Module F N] {ι : Type*}

/-- The span of the terms at a finite set of indices. -/
def termSpan (c : ι → M) (s : Finset ι) : Submodule F M :=
  Submodule.span F (c '' (s : Set ι))

namespace termSpan

theorem mem {c : ι → M} {s : Finset ι} {i : ι} (hi : i ∈ s) : c i ∈ termSpan (F := F) c s :=
  Submodule.subset_span ⟨i, hi, rfl⟩

theorem le {c : ι → M} {s : Finset ι} {P : Submodule F M}
    (h : ∀ i ∈ s, c i ∈ P) : termSpan c s ≤ P :=
  Submodule.span_le.mpr (by rintro _ ⟨i, hi, rfl⟩; exact h i hi)

theorem mono (c : ι → M) {s t : Finset ι} (h : s ⊆ t) : termSpan (F := F) c s ≤ termSpan c t :=
  le fun _ hi => mem (h hi)

theorem union [DecidableEq ι] (c : ι → M) (s t : Finset ι) :
    termSpan (F := F) c (s ∪ t) = termSpan c s ⊔ termSpan c t := by
  rw [termSpan, coe_union, Set.image_union, Submodule.span_union]
  rfl

theorem map (c : ι → M) (s : Finset ι) (l : M →ₗ[F] N) :
    (termSpan c s).map l = termSpan (l ∘ c) s := by
  rw [termSpan, ← Submodule.span_image, Set.image_image]
  rfl

theorem finrank_le_card (c : ι → M) (s : Finset ι) : finrank F (termSpan (F := F) c s) ≤ s.card := by
  classical
  have h : (↑(s.image c) : Set M) = c '' (s : Set ι) := coe_image
  exact (h ▸ finrank_span_finset_le_card (R := F) (s.image c)).trans card_image_le

theorem finrank_eq_card {c : ι → M} {s : Finset ι} (h : LinearIndepOn F c (s : Set ι)) :
    finrank F (termSpan (F := F) c s) = s.card := by
  have hr : Set.range (fun i : ↥s => c i) = c '' (s : Set ι) := by
    ext
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩, fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩⟩
  rw [termSpan, ← hr]
  simpa only [Fintype.card_coe] using finrank_span_eq_card (by exact h : LinearIndependent F (fun i : ↥s => c i))

theorem exists_extension {c : ι → M} {s t : Finset ι} (hst : s ⊆ t)
    (hs : LinearIndepOn F c (s : Set ι)) :
    ∃ u : Finset ι, s ⊆ u ∧ u ⊆ t ∧ LinearIndepOn F c (u : Set ι) ∧
      termSpan (F := F) c u = termSpan c t := by
  classical
  obtain ⟨u, hut, hsu, hsp, hli⟩ := exists_linearIndepOn_extension hs (coe_subset.mpr hst)
  have hfin : u.Finite := t.finite_toSet.subset hut
  refine ⟨hfin.toFinset, fun i hi => hfin.mem_toFinset.mpr (hsu hi),
    fun i hi => hut (hfin.mem_toFinset.mp hi), ?_, ?_⟩
  · rwa [hfin.coe_toFinset]
  · exact le_antisymm (mono c (fun i hi => hut (hfin.mem_toFinset.mp hi)))
      (Submodule.span_le.mpr (by rwa [termSpan, hfin.coe_toFinset]))

theorem exists_basis_subset (c : ι → M) (t : Finset ι) :
    ∃ u : Finset ι, u ⊆ t ∧ LinearIndepOn F c (u : Set ι) ∧
      termSpan (F := F) c u = termSpan c t := by
  obtain ⟨u, -, hut, hli, hsp⟩ := exists_extension (F := F) (c := c) (empty_subset t)
    (by simp)
  exact ⟨u, hut, hli, hsp⟩

theorem disjoint_ker {c : ι → M} {s : Finset ι} {l : M →ₗ[F] N}
    (hl : LinearIndepOn F (l ∘ c) (s : Set ι)) :
    Disjoint (termSpan c s) (LinearMap.ker l) := by
  rw [Submodule.disjoint_def]
  intro x hx hxl
  have hr : Set.range (fun i : ↥s => c i) = c '' (s : Set ι) := by
    ext
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩, fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩⟩
  rw [termSpan, ← hr, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨a, rfl⟩ := hx
  have ha := Fintype.linearIndependent_iff.mp hl a (by simpa [map_sum] using LinearMap.mem_ker.mp hxl)
  simp [ha]

/-- A finite family whose first group maps to zero has a basis of images among its
remaining terms. -/
theorem exists_complement_independent [Fintype ι] [DecidableEq ι] [Module.Finite F N]
    (c : ι → M) (I : Finset ι) (l : M →ₗ[F] N) (hI : termSpan c I ≤ LinearMap.ker l)
    (htop : termSpan (F := F) c univ = ⊤) (hl : Function.Surjective l) {k : ℕ}
    (hk : k ≤ finrank F N) :
    ∃ O : Finset ι, O ⊆ univ \ I ∧ O.card = k ∧
      LinearIndepOn F (l ∘ c) (O : Set ι) := by
  have hmap : termSpan (F := F) (l ∘ c) (univ \ I) = ⊤ := by
    have ht : I ∪ (univ \ I) = univ := union_sdiff_of_subset (subset_univ I)
    have hz : (termSpan c I).map l = ⊥ := by
      rw [eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot]
      exact hI
    have hr : (termSpan c univ).map l = ⊤ := by
      rw [htop, Submodule.map_top, LinearMap.range_eq_top.mpr hl]
    rwa [← ht, union, Submodule.map_sup, hz, bot_sup_eq, map] at hr
  obtain ⟨u, hu, hui, hus⟩ := exists_basis_subset (F := F) (l ∘ c) (univ \ I)
  have hc := finrank_eq_card hui
  rw [hus, hmap, finrank_top] at hc
  obtain ⟨O, hOu, hOc⟩ := exists_subset_card_eq (by rwa [← hc] : k ≤ u.card)
  exact ⟨O, hOu.trans hu, hOc, hui.mono (coe_subset.mpr hOu)⟩

end termSpan

end OpenTanuki
