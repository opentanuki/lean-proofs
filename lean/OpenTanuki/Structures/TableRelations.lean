import OpenTanuki.Structures.TableChecks
import OpenTanuki.Structures.MagmaAlgebra
import OpenTanuki.Border.Transform
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Lex

/-! Isomorphism, isotopy and parastrophy certificates for operation tables. Isotopies are
reindexings of the multiplication tensor. The canonical table is the lexicographic minimum
over all relabelings. -/

namespace OpenTanuki

variable {R : Type*} [CommRing R] {m n k m' n' k' : ℕ}

private theorem reindex_restriction (T : Tensor m n k R) (f : Fin m' → Fin m)
    (g : Fin n' → Fin n) (h : Fin k' → Fin k) : IsRestriction (T.reindex f g h) T := by
  refine ⟨fun i j => if j = f i then 1 else 0, fun i j => if j = g i then 1 else 0,
    fun i j => if j = h i then 1 else 0, ?_⟩
  funext i j o
  change T (f i) (g j) (h o) = ∑ x : Fin m, (if x = f i then 1 else 0) *
    ∑ y : Fin n, (if y = g j then 1 else 0) * ∑ z : Fin k, (if z = h o then 1 else 0) * T x y z
  simp [ite_mul]

/-- Independent bijective renumberings of the indices give equivalent tensors. -/
theorem Tensor.reindex_equivalent (T : Tensor m n k R) (f : Fin m' ≃ Fin m)
    (g : Fin n' ≃ Fin n) (h : Fin k' ≃ Fin k) : Equivalent (T.reindex f g h) T := by
  refine ⟨reindex_restriction T f g h, ?_⟩
  have he : (T.reindex f g h).reindex f.symm g.symm h.symm = T := by
    funext i j o
    simp only [reindex, Equiv.apply_symm_apply]
  simpa only [he] using reindex_restriction (T.reindex f g h) f.symm g.symm h.symm

namespace Structures

/-- Enumerating either side of a magma isomorphism gives equivalent multiplication tensors. -/
theorem MagmaAlgebra.tensor_equivalent {M P : Type*} [Mul M] [Mul P] (e : M ≃* P)
    (f : M ≃ Fin n) (g : P ≃ Fin n') : Equivalent (tableTensor R f) (tableTensor R g) := by
  let p := (f.symm.trans e.toEquiv).trans g
  have hp (a : M) : p (f a) = g (e a) := by simp [p]
  have hs (i : Fin n) : g.symm (p i) = e (f.symm i) := by simp [p]
  have he : tableTensor R f = (tableTensor R g).reindex p p p := by
    funext i j k
    simp only [tableTensor, Tensor.reindex, hs, ← e.map_mul, ← hp, p.apply_eq_iff_eq]
  rw [he]
  exact Tensor.reindex_equivalent _ p p p

end Structures

namespace Structures.OpTable

variable {n : ℕ}

/-- The three permutations take the operation of one table to that of the other. -/
def IsIsotopy (t u : OpTable n) (a b c : Equiv.Perm (Fin n)) : Prop :=
  Quasigroup.IsIsotopy (Q := t.Carrier) (P := u.Carrier) a b c

/-- Check the isotopy condition at every pair of labels. -/
def checkIsotopy (t u : OpTable n) (a b c : Equiv.Perm (Fin n)) : Bool :=
  all fun x => all fun y => decide (c (t.get x y) = u.get (a x) (b y))

/-- The isotopy checker is sound and complete. -/
theorem checkIsotopy_iff (t u : OpTable n) (a b c : Equiv.Perm (Fin n)) :
    t.checkIsotopy u a b c = true ↔ t.IsIsotopy u a b c := by
  change t.checkIsotopy u a b c = true ↔ ∀ x y : Fin n, c (t.get x y) = u.get (a x) (b y)
  simp only [checkIsotopy, all_eq_true, decide_eq_true_eq]

/-- Check a relabeling by applying the same permutation in all three roles. -/
def checkIsomorphism (t u : OpTable n) (p : Equiv.Perm (Fin n)) : Bool :=
  t.checkIsotopy u p p p

/-- A relabeling that passes the checker gives a multiplicative equivalence of carriers. -/
def mulEquivOfIsomorphism {t u : OpTable n} (p : Equiv.Perm (Fin n))
    (h : t.checkIsomorphism u p = true) : t.Carrier ≃* u.Carrier where
  toEquiv := p
  map_mul' := (t.checkIsotopy_iff u p p p).mp h

/-- A multiplicative equivalence gives an accepted relabeling certificate. -/
theorem checkIsomorphism_of_mulEquiv {t u : OpTable n} (e : t.Carrier ≃* u.Carrier) :
    t.checkIsomorphism u e.toEquiv = true :=
  (t.checkIsotopy_iff u e.toEquiv e.toEquiv e.toEquiv).mpr e.map_mul

/-- Isotopic tables have equivalent tensors over every commutative ring. -/
theorem IsIsotopy.tensor_equivalent {t u : OpTable n} (a b c : Equiv.Perm (Fin n))
    (h : t.IsIsotopy u a b c) (R : Type*) [CommRing R] :
    Equivalent (tableTensor R t.carrierEquiv) (tableTensor R u.carrierEquiv) := by
  have he : tableTensor R t.carrierEquiv = (tableTensor R u.carrierEquiv).reindex a b c := by
    funext i j o
    change (if t.get i j = o then 1 else 0 : R) =
      (if u.get (a i) (b j) = c o then 1 else 0 : R)
    have hij : c (t.get i j) = u.get (a i) (b j) := h i j
    rw [← hij]
    simp only [c.apply_eq_iff_eq]
  rw [he]
  exact Tensor.reindex_equivalent _ a b c

/-- Label a table by moving each element through a permutation. -/
def relabel (t : OpTable n) (p : Equiv.Perm (Fin n)) : OpTable n :=
  ofFn fun i j => p (t.get (p.symm i) (p.symm j))

/-- The relabeling permutation is an isomorphism of the corresponding carriers. -/
def relabelEquiv (t : OpTable n) (p : Equiv.Perm (Fin n)) : t.Carrier ≃* (t.relabel p).Carrier where
  toEquiv := p
  map_mul' i j := by
    change p (t.get i j) = (t.relabel p).get (p i) (p j)
    rw [relabel, get_ofFn, p.symm_apply_apply (i : Fin n), p.symm_apply_apply (j : Fin n)]

/-- A table is determined by all of its products. -/
theorem ext_get {t u : OpTable n} (h : ∀ i j, t.get i j = u.get i j) : t = u := by
  apply ext_entries
  refine Array.ext (t.size_eq.trans u.size_eq.symm) fun i ht _ => ?_
  let k : Fin (n * n) := ⟨i, t.size_eq ▸ ht⟩
  let p := finProdFinEquiv.symm k
  have h' : t.entryAt k = u.entryAt k := by
    have he := h p.1 p.2
    change t.entryAt (finProdFinEquiv (p.1, p.2)) = _ at he
    simpa only [get, Prod.eta, p, Equiv.apply_symm_apply] using he
  rw [← t.entryAt_eq k, ← u.entryAt_eq k, h']

/-- A relabeling after a relabeling composes the two permutations. -/
theorem relabel_relabel (t : OpTable n) (p q : Equiv.Perm (Fin n)) :
    (t.relabel p).relabel q = t.relabel (p.trans q) := by
  apply ext_get
  intro i j
  simp only [relabel, get_ofFn, Equiv.trans_apply, Equiv.symm_trans_apply]

private theorem mem_labelPermutations (p : Equiv.Perm (Fin n)) :
    p ∈ permsOfList (List.finRange n) :=
  mem_permsOfList_of_mem fun x _ => List.mem_finRange x

private def canonicalRelabeling (t : OpTable n) : Equiv.Perm (Fin n) :=
  (permsOfList (List.finRange n)).minOn (fun p => (t.relabel p).entries.toList)
    (List.ne_nil_of_mem (mem_labelPermutations (Equiv.refl _)))

/-- The lexicographically least row-major table among all relabelings. -/
def canonical (t : OpTable n) : OpTable n := t.relabel t.canonicalRelabeling

/-- Canonicalization carries the table's carrier to an isomorphic carrier. -/
def canonicalEquiv (t : OpTable n) : t.Carrier ≃* t.canonical.Carrier :=
  t.relabelEquiv t.canonicalRelabeling

/-- The row-major entries of the canonical table are no greater than any relabeling. -/
theorem canonical_min (t : OpTable n) (p : Equiv.Perm (Fin n)) :
    t.canonical.entries.toList ≤ (t.relabel p).entries.toList :=
  List.apply_minOn_le_of_mem (f := fun q => (t.relabel q).entries.toList) (mem_labelPermutations p)

private theorem eq_relabel_of_equiv {t u : OpTable n} (e : t.Carrier ≃* u.Carrier) :
    t.relabel e.toEquiv = u := by
  apply ext_get
  intro i j
  let p : Equiv.Perm (Fin n) := e.toEquiv
  calc
    (t.relabel e.toEquiv).get i j = p (t.get (p.symm i) (p.symm j)) := get_ofFn _ _ _
    _ = u.get (p (p.symm i)) (p (p.symm j)) := e.map_mul (e.symm i) (e.symm j)
    _ = u.get i j := congrArg₂ u.get (p.apply_symm_apply i) (p.apply_symm_apply j)

/-- Two tables have identical canonical forms exactly when their carriers are isomorphic. -/
theorem canonical_eq_iff (t u : OpTable n) :
    t.canonical = u.canonical ↔ Nonempty (t.Carrier ≃* u.Carrier) := by
  constructor
  · intro h
    exact ⟨t.canonicalEquiv.trans (h ▸ u.canonicalEquiv.symm)⟩
  · rintro ⟨e⟩
    apply ext_entries
    apply Array.ext'
    apply le_antisymm
    · let p : Equiv.Perm (Fin n) := e.toEquiv
      let q := u.canonicalRelabeling
      have h : t.relabel (p.trans q) = u.canonical := by
        rw [← relabel_relabel, show t.relabel p = u from eq_relabel_of_equiv e]
        rfl
      simpa only [h] using t.canonical_min (p.trans q)
    · let p : Equiv.Perm (Fin n) := e.symm.toEquiv
      let q := t.canonicalRelabeling
      have h : u.relabel (p.trans q) = t.canonical := by
        rw [← relabel_relabel, show u.relabel p = t from eq_relabel_of_equiv e.symm]
        rfl
      simpa only [h] using u.canonical_min (p.trans q)

end Structures.OpTable

end OpenTanuki
