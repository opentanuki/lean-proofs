import Catalogue.Basic
import Mathlib.Data.List.NodupEquivFin

/-! Shared definitions for the combinatorial algebras of the catalogue: semigroup and monoid
algebras, diagram algebras, and their maps.

* `words A k` lists the words of length `k` over the letters `A` in lexicographic order.
* `ListMonoid α` is a finite monoid given by the list of its elements, written in some type `α`,
  with its multiplication and identity and the proofs that they form a monoid. Its monoid algebra
  `MonoidAlgebra F L.Carrier` has the basis `ListMonoid.basis`, the elements in the order of the
  list.
* `pmul f g` composes partial maps of `{1, …, n}` written as words: the entry at position `x`
  (from `0`) of a word `f` is `f(x + 1)`, or `0` when `x + 1` is not in the domain of `f`.
  `ListMonoid.partialMaps n P` is the monoid of the partial maps that satisfy a condition `P`
  preserved by composition.
* `listMonoidTensor l mul` gives the structure constants `e_x e_y := e_{mul x y}` of the algebra
  with basis the elements of a list `l`, for monoids whose monoid laws are not proved.
* `basisRelabel b r` is the linear map that sends the basis element `b a` to the sum of the basis
  elements `b c` with `r a c`, for example `e_σ ↦ e_{σ⁻¹}`.
* `sum_fin_of_eq` rewrites a sum over `Fin n` for a computed `n` as one over a numeral, for tests. -/

namespace Catalogue

open OpenTanuki Module

/-- A sum over `Fin n` written as a sum over `Fin m` for `n = m`, which turns a sum over a
computed number of indices into one over a numeral. -/
theorem sum_fin_of_eq {M : Type*} [AddCommMonoid M] {n m : ℕ} (h : n = m) (f : Fin n → M) :
    ∑ i, f i = ∑ i : Fin m, f ⟨i, h ▸ i.2⟩ := by
  subst h
  rfl

/-! ### Words -/

/-- The words of length `k` over the letters `A`, in the lexicographic order that the order of
`A` induces. -/
def words {α : Type*} (A : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k + 1 => A.flatMap fun a => (words A k).map (a :: ·)

/-- The words of length `k` over `A` are the lists of length `k` with all letters in `A`. -/
theorem mem_words {α : Type*} {A : List α} {k : ℕ} {w : List α} :
    w ∈ words A k ↔ w.length = k ∧ ∀ a ∈ w, a ∈ A := by
  induction k generalizing w with
  | zero => cases w <;> simp [words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      simp only [words, List.mem_flatMap, List.mem_map, List.cons.injEq, List.length_cons,
        Nat.add_right_cancel_iff, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨b, hb, v, hv, rfl, rfl⟩
        exact ⟨(ih.mp hv).1, hb, (ih.mp hv).2⟩
      · rintro ⟨hl, ha, hw⟩
        exact ⟨a, ha, w, ih.mpr ⟨hl, hw⟩, rfl, rfl⟩

/-- Over letters without repetition, the words of a given length are listed once each. -/
theorem nodup_words {α : Type*} {A : List α} (hA : A.Nodup) (k : ℕ) : (words A k).Nodup := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words, List.nodup_flatMap]
    refine ⟨fun a _ => ih.map fun _ _ h => List.cons_injective h, ?_⟩
    refine hA.imp fun {a b} hab => ?_
    simp only [Function.onFun]
    rw [List.disjoint_iff_ne]
    intro u hu v hv huv
    obtain ⟨u', -, rfl⟩ := List.mem_map.mp hu
    obtain ⟨v', -, rfl⟩ := List.mem_map.mp hv
    exact hab (List.cons.inj huv).1

/-- There are `|A|^k` words of length `k` over `A`. -/
theorem length_words {α : Type*} (A : List α) (k : ℕ) : (words A k).length = A.length ^ k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    simp only [words, List.length_flatMap, List.length_map, ih, List.map_const',
      List.sum_replicate, smul_eq_mul, pow_succ, mul_comm]

/-- Removing the words that contain the letter `0` from the words over `0 :: A`, for letters `A`
other than `0`, leaves the words over `A`. -/
theorem filter_words_ne_zero {A : List ℕ} (hA : 0 ∉ A) (k : ℕ) :
    (words (0 :: A) k).filter (fun w => w.all fun v => v ≠ 0) = words A k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words, List.flatMap_cons, List.filter_append, words, List.filter_flatMap]
    have h0 : ((words (0 :: A) k).map (0 :: ·)).filter (fun w => w.all fun v => v ≠ 0) = [] := by
      rw [List.filter_eq_nil_iff]
      intro w hw
      obtain ⟨w', -, rfl⟩ := List.mem_map.mp hw
      simp
    rw [h0, List.nil_append]
    refine List.flatMap_congr fun a ha => ?_
    have ha0 : a ≠ 0 := fun h => hA (h ▸ ha)
    rw [List.filter_map, ← ih]
    congr 1
    refine List.filter_congr fun w _ => ?_
    simp [ha0]

/-! ### Finite monoids given by lists of their elements -/

/-- A finite monoid given by the list `elems` of its elements, written in a type `α`, with its
multiplication `mul` and identity `one`: the list has no repetitions, contains `one`, and is
closed under `mul`, and `mul` is associative with identity `one` on the elements of the list. -/
structure ListMonoid (α : Type*) where
  /-- The elements of the monoid, in the order of the basis of its monoid algebra. -/
  elems : List α
  /-- The multiplication. -/
  mul : α → α → α
  /-- The identity. -/
  one : α
  nodup : elems.Nodup
  one_mem : one ∈ elems
  mul_mem : ∀ x ∈ elems, ∀ y ∈ elems, mul x y ∈ elems
  one_mul : ∀ x ∈ elems, mul one x = x
  mul_one : ∀ x ∈ elems, mul x one = x
  mul_assoc : ∀ x ∈ elems, ∀ y ∈ elems, ∀ z ∈ elems, mul (mul x y) z = mul x (mul y z)

namespace ListMonoid

variable {α : Type*} (L : ListMonoid α)

/-- The elements of the monoid `L`, as a type. -/
def Carrier : Type _ := {x // x ∈ L.elems}

/-- The monoid structure of `L` on its elements. -/
instance : Monoid L.Carrier where
  mul x y := ⟨L.mul x.1 y.1, L.mul_mem _ x.2 _ y.2⟩
  one := ⟨L.one, L.one_mem⟩
  mul_assoc x y z := Subtype.ext (L.mul_assoc _ x.2 _ y.2 _ z.2)
  one_mul x := Subtype.ext (L.one_mul _ x.2)
  mul_one x := Subtype.ext (L.mul_one _ x.2)

/-- The product of two elements of `L` is given by `L.mul`. -/
theorem mul_val (x y : L.Carrier) : (x * y).1 = L.mul x.1 y.1 := rfl

/-- Equality of elements of `L` is decidable when it is in `α`. -/
instance [DecidableEq α] : DecidableEq L.Carrier :=
  inferInstanceAs (DecidableEq {x // x ∈ L.elems})

/-- The position of each element of `L` in the list of its elements. -/
def equivFin [DecidableEq α] : L.Carrier ≃ Fin L.elems.length :=
  (List.Nodup.getEquiv L.elems L.nodup).symm

/-- The element at position `i` of the list of elements of `L`. -/
theorem equivFin_symm_apply [DecidableEq α] (i : Fin L.elems.length) :
    (L.equivFin.symm i).1 = L.elems.get i := rfl

/-- The basis of the monoid algebra `F[L]` whose element with index `i` is the monoid element at
position `i` of the list of elements of `L`. -/
noncomputable def basis [DecidableEq α] (F : Type*) [Field F] :
    Basis (Fin L.elems.length) F (MonoidAlgebra F L.Carrier) :=
  (MonoidAlgebra.basis L.Carrier F).reindex L.equivFin

/-- The basis element with index `i` is the monoid element at position `i`. -/
theorem basis_apply [DecidableEq α] (F : Type*) [Field F] (i : Fin L.elems.length) :
    L.basis F i = MonoidAlgebra.single (L.equivFin.symm i) 1 := by
  simp [basis]

/-- The product of the basis elements with indices `a` and `b` is the basis element with index `c`
when the monoid elements at positions `a` and `b` multiply to the one at position `c`. For small
monoids the hypothesis is checked by `decide`. -/
theorem basis_mul_basis [DecidableEq α] (F : Type*) [Field F] {a b c : Fin L.elems.length}
    (h : L.mul (L.elems.get a) (L.elems.get b) = L.elems.get c) :
    L.basis F a * L.basis F b = L.basis F c := by
  rw [basis_apply, basis_apply, basis_apply, MonoidAlgebra.single_mul_single, _root_.one_mul]
  congr 1
  exact Subtype.ext h

/-- The structure constants of `F[L]` in the basis `L.basis F`: the coordinate at `k` of the
product of the basis elements `i` and `j` is `1` when the monoid elements at positions `i` and `j`
multiply to the one at position `k`, and `0` otherwise. -/
theorem basis_repr_mul [DecidableEq α] (F : Type*) [Field F] (i j k : Fin L.elems.length) :
    (L.basis F).repr (L.basis F i * L.basis F j) k =
      if L.mul (L.elems.get i) (L.elems.get j) = L.elems.get k then 1 else 0 := by
  have hc : L.mul (L.elems.get i) (L.elems.get j) ∈ L.elems :=
    L.mul_mem _ (List.get_mem _ _) _ (List.get_mem _ _)
  obtain ⟨c, hc⟩ := List.get_of_mem hc
  rw [L.basis_mul_basis F hc.symm, Basis.repr_self, Finsupp.single_apply, ← hc]
  by_cases h : c = k
  · simp [h]
  · have : L.elems.get c ≠ L.elems.get k := fun h' => h (L.nodup.get_inj_iff.mp h')
    simp only [h, this, ↓reduceIte]

/-- The identity of `F[L]` is the basis element of the identity of `L`. -/
theorem one_eq_basis [DecidableEq α] (F : Type*) [Field F] {a : Fin L.elems.length}
    (h : L.one = L.elems.get a) : (1 : MonoidAlgebra F L.Carrier) = L.basis F a := by
  rw [basis_apply, MonoidAlgebra.one_def]
  congr 1
  exact Subtype.ext h

/-- The index `a` of a basis element, given as a natural number below the number of elements,
which for small monoids is checked by `decide`. -/
def index (a : ℕ) (h : a < L.elems.length := by decide) : Fin L.elems.length := ⟨a, h⟩

/-- The basis `L.basis F` indexed by `Fin d` for a proved number `d` of elements. -/
noncomputable def basisOfLength [DecidableEq α] (F : Type*) [Field F] {d : ℕ}
    (h : L.elems.length = d) : Basis (Fin d) F (MonoidAlgebra F L.Carrier) :=
  (L.basis F).reindex (finCongr h)

/-- The element with index `i` of `L.basisOfLength F h` is the monoid element at position `i`. -/
theorem basisOfLength_apply [DecidableEq α] (F : Type*) [Field F] {d : ℕ}
    (h : L.elems.length = d) (i : Fin d) :
    L.basisOfLength F h i = L.basis F (finCongr h.symm i) := by
  simp [basisOfLength]

/-- The structure constants of `F[L]` in the basis `L.basisOfLength F h`. -/
theorem basisOfLength_repr_mul [DecidableEq α] (F : Type*) [Field F] {d : ℕ}
    (h : L.elems.length = d) (i j k : Fin d) :
    (L.basisOfLength F h).repr (L.basisOfLength F h i * L.basisOfLength F h j) k =
      if L.mul (L.elems.get (finCongr h.symm i)) (L.elems.get (finCongr h.symm j)) =
        L.elems.get (finCongr h.symm k) then 1 else 0 := by
  rw [basisOfLength_apply, basisOfLength_apply, ← L.basis_repr_mul F]
  simp [basisOfLength]

/-- The product of the basis elements with indices `a` and `b` of `L.basisOfLength F h` is the one
with index `c` when the monoid elements at positions `a` and `b` multiply to the one at
position `c`. -/
theorem basisOfLength_mul [DecidableEq α] (F : Type*) [Field F] {d : ℕ}
    (h : L.elems.length = d) {a b c : Fin d}
    (hm : L.mul (L.elems.get (finCongr h.symm a)) (L.elems.get (finCongr h.symm b)) =
      L.elems.get (finCongr h.symm c)) :
    L.basisOfLength F h a * L.basisOfLength F h b = L.basisOfLength F h c := by
  simp only [basisOfLength_apply]
  exact L.basis_mul_basis F hm

end ListMonoid

/-! ### Algebras of finite monoids given by a list and a multiplication -/

/-- The structure constants of the algebra with basis `e_x` for the elements `x` of a list `l` and
product `e_x e_y := e_{mul x y}`: the coefficient of the basis element `c` in the product of the
basis elements `a` and `b` is `1` when `mul (l a) (l b) = l c` and `0` otherwise. This describes
the monoid algebra when `l` lists the elements of a monoid once each. -/
def listMonoidTensor {α : Type*} [DecidableEq α] (l : List α) (mul : α → α → α) (F : Type*)
    [Field F] : Tensor l.length l.length l.length F :=
  fun a b c => if mul (l.get a) (l.get b) = l.get c then 1 else 0

/-- In the algebra of `listMonoidTensor l mul`, the product of the basis elements `a` and `b` is
the basis element `c` when `mul (l a) (l b) = l c` and `l` has no repetitions. For small lists
both hypotheses are checked by `decide`. -/
theorem listMonoidTensor_basis_mul {α : Type*} [DecidableEq α] {l : List α} {mul : α → α → α}
    {F : Type*} [Field F] (hl : l.Nodup) {a b c : Fin l.length}
    (h : mul (l.get a) (l.get b) = l.get c) :
    (StructAlg.basis a * StructAlg.basis b : StructAlg F (listMonoidTensor l mul F)) =
      StructAlg.basis c := by
  refine StructAlg.ext fun k => ?_
  rw [StructAlg.basis_mul_basis_apply, StructAlg.basis_apply, listMonoidTensor, h]
  by_cases hk : c = k
  · simp [hk]
  · have : l.get c ≠ l.get k := fun h' => hk (hl.get_inj_iff.mp h')
    simp only [this, hk, ↓reduceIte]

/-! ### Partial maps written as words -/

/-- The composite `f ∘ g` of partial maps of `{1, …, n}` written as words, where the entry at
position `x` (from `0`) of a word is the image of `x + 1`, or `0` when `x + 1` is not in the
domain: `(f ∘ g)(x) := f(g(x))`, defined when `g(x)` is in the domain of `f`. -/
def pmul (f g : List ℕ) : List ℕ :=
  g.map fun v => if v = 0 then 0 else f.getD (v - 1) 0

/-- The identity map of `{1, …, n}` written as a word, `1 2 ⋯ n`. -/
def pid (n : ℕ) : List ℕ :=
  (List.range n).map (· + 1)

/-- The composite of partial maps is associative. -/
theorem pmul_assoc (f g h : List ℕ) : pmul (pmul f g) h = pmul f (pmul g h) := by
  simp only [pmul, List.map_map]
  refine List.map_congr_left fun v _ => ?_
  by_cases hv : v = 0
  · simp [hv]
  · simp only [hv, ↓reduceIte, Function.comp_apply]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases g[v - 1]? <;> simp

/-- A composite has the length of its right factor. -/
theorem length_pmul (f g : List ℕ) : (pmul f g).length = g.length := by
  simp [pmul]

/-- The entries of a composite are `0` or entries of the left factor. -/
theorem mem_pmul {f g : List ℕ} {v : ℕ} (h : v ∈ pmul f g) : v = 0 ∨ v ∈ f := by
  simp only [pmul, List.mem_map] at h
  obtain ⟨u, -, rfl⟩ := h
  by_cases hu : u = 0
  · simp [hu]
  · simp only [hu, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD]
    cases hx : f[u - 1]? with
    | none => simp
    | some x => exact Or.inr (List.mem_of_getElem? hx)

/-- The entry of a composite at position `x`. -/
theorem getD_pmul (f g : List ℕ) (x : ℕ) :
    (pmul f g).getD x 0 = if g.getD x 0 = 0 then 0 else f.getD (g.getD x 0 - 1) 0 := by
  rw [pmul, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases g[x]? <;> simp

/-- The identity map is a left identity for words with entries at most `n`. -/
theorem pid_pmul {n : ℕ} {f : List ℕ} (hf : ∀ v ∈ f, v ≤ n) : pmul (pid n) f = f := by
  conv_rhs => rw [← List.map_id f]
  refine List.map_congr_left fun v hv => ?_
  by_cases h0 : v = 0
  · simp [h0]
  · have hv' : v - 1 < n := by have := hf v hv; omega
    simp [h0, pid, List.getD_eq_getElem?_getD, hv']
    omega

/-- The identity map is a right identity for words of length `n`. -/
theorem pmul_pid {n : ℕ} {f : List ℕ} (hf : f.length = n) : pmul f (pid n) = f := by
  apply List.ext_getElem
  · simp [length_pmul, pid, hf]
  · intro i h₁ h₂
    simp [pmul, pid, List.getD_eq_getElem?_getD, h₂]

/-- The identity map `1 2 ⋯ n` has length `n` and entries at most `n`. -/
theorem pid_valid (n : ℕ) : (pid n).length = n ∧ ∀ v ∈ pid n, v ≤ n := by
  refine ⟨by simp [pid], fun v hv => ?_⟩
  simp only [pid, List.mem_map, List.mem_range] at hv
  omega

/-- The entries of `pid n` are `1, …, n`. -/
theorem getD_pid {n x : ℕ} (hx : x < n) : (pid n).getD x 0 = x + 1 := by
  simp [pid, List.getD_eq_getElem?_getD, hx]

/-- The inverse `σ⁻¹` of a partial injection `σ` of `{1, …, n}` written as a word: the entry at
position `y` is `x` when `σ(x) = y + 1`, and `0` when `y + 1` is not in the image of `σ`. -/
def pinv (n : ℕ) (f : List ℕ) : List ℕ :=
  (List.range n).map fun y => if y + 1 ∈ f then f.idxOf (y + 1) + 1 else 0

/-- A condition on pairs of defined values of a word, read at positions: if the nonzero entries
of `f` satisfy `R` pairwise in order, then so do the entries at positions `i < j` when both are
nonzero. -/
theorem getD_rel_of_pairwise {R : ℕ → ℕ → Prop} {f : List ℕ}
    (hf : (f.filter (· ≠ 0)).Pairwise R) {i j : ℕ} (hij : i < j) (hi : f.getD i 0 ≠ 0)
    (hj : f.getD j 0 ≠ 0) : R (f.getD i 0) (f.getD j 0) := by
  rw [List.pairwise_filter, List.pairwise_iff_getElem] at hf
  have hj' : j < f.length := by
    by_contra h
    exact hj (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
  have hi' : i < f.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] at hi ⊢
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'] at hj ⊢
  exact hf i j hi' hj' hij (by simpa using hi) (by simpa using hj)

/-- Composites inherit pairwise conditions on their defined values: if the nonzero entries of `g`
satisfy `S` pairwise in order, and `f` turns `S`-related nonzero arguments with defined images
into `R`-related values, then the nonzero entries of `f ∘ g` satisfy `R` pairwise in order. -/
theorem pairwise_pmul {R S : ℕ → ℕ → Prop} {f g : List ℕ}
    (hg : (g.filter (· ≠ 0)).Pairwise S)
    (hf : ∀ u v, u ≠ 0 → v ≠ 0 → S u v → f.getD (u - 1) 0 ≠ 0 → f.getD (v - 1) 0 ≠ 0 →
      R (f.getD (u - 1) 0) (f.getD (v - 1) 0)) :
    ((pmul f g).filter (· ≠ 0)).Pairwise R := by
  rw [List.pairwise_filter] at hg ⊢
  rw [pmul, List.pairwise_map]
  simp only [decide_eq_true_eq] at hg ⊢
  refine hg.imp fun {a b} h ha hb => ?_
  have ha0 : a ≠ 0 := fun h0 => ha (by simp [h0])
  have hb0 : b ≠ 0 := fun h0 => hb (by simp [h0])
  simp only [ha0, hb0, ↓reduceIte] at ha hb ⊢
  exact hf a b ha0 hb0 (h ha0 hb0) ha hb

/-- A composite of total maps is total: if the entries of `g` lie in `1, …, n`, `f` has length `n`,
and the entries of `f` are nonzero, then so are the entries of `f ∘ g`. -/
theorem all_ne_zero_pmul {n : ℕ} {f g : List ℕ} (hf : f.length = n) (hf0 : ∀ v ∈ f, v ≠ 0)
    (hg : ∀ v ∈ g, v ≠ 0 ∧ v ≤ n) : ∀ v ∈ pmul f g, v ≠ 0 := by
  intro v hv
  simp only [pmul, List.mem_map] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  have hu' := hg u hu
  simp only [hu'.1, ↓reduceIte]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  exact hf0 _ (List.getElem_mem _)

/-- The identity word `1 2 ⋯ n` is strictly increasing. -/
theorem pid_pairwise_lt (n : ℕ) : (pid n).Pairwise (· < ·) := by
  rw [pid, List.pairwise_map]
  exact List.pairwise_lt_range.imp fun h => by omega

/-- The entries of the identity word are nonzero. -/
theorem pid_ne_zero {n v : ℕ} (hv : v ∈ pid n) : v ≠ 0 := by
  simp only [pid, List.mem_map] at hv
  omega

/-- The identity word has no zero entries to remove. -/
theorem filter_pid (n : ℕ) : (pid n).filter (· ≠ 0) = pid n :=
  List.filter_eq_self.mpr fun v hv => by simpa using pid_ne_zero hv

namespace ListMonoid

/-- The monoid of the partial maps of `{1, …, n}` that satisfy a condition `P` preserved by
composition and satisfied by the identity, under composition. Its elements are the words of
length `n` over `0, 1, …, n` that satisfy `P`, in lexicographic order. -/
def partialMaps (n : ℕ) (P : List ℕ → Bool) (hone : P (pid n) = true)
    (hmul : ∀ f g : List ℕ, f.length = n → (∀ v ∈ f, v ≤ n) → g.length = n →
      (∀ v ∈ g, v ≤ n) → P f = true → P g = true → P (pmul f g) = true) :
    ListMonoid (List ℕ) where
  elems := (words (List.range (n + 1)) n).filter P
  mul := pmul
  one := pid n
  nodup := (nodup_words List.nodup_range n).filter _
  one_mem := by
    refine List.mem_filter.mpr ⟨mem_words.mpr ⟨(pid_valid n).1, fun v hv => ?_⟩, hone⟩
    exact List.mem_range.mpr (Nat.lt_succ_of_le ((pid_valid n).2 v hv))
  mul_mem := by
    intro f hf g hg
    simp only [List.mem_filter, mem_words, List.mem_range, Nat.lt_succ_iff] at hf hg ⊢
    refine ⟨⟨by rw [length_pmul, hg.1.1], fun v hv => ?_⟩, ?_⟩
    · rcases mem_pmul hv with h | h
      · omega
      · exact hf.1.2 v h
    · exact hmul f g hf.1.1 hf.1.2 hg.1.1 hg.1.2 hf.2 hg.2
  one_mul := by
    intro f hf
    simp only [List.mem_filter, mem_words, List.mem_range, Nat.lt_succ_iff] at hf
    exact pid_pmul hf.1.2
  mul_one := by
    intro f hf
    simp only [List.mem_filter, mem_words] at hf
    exact pmul_pid hf.1.1
  mul_assoc := fun f _ g _ h _ => pmul_assoc f g h

/-- The elements of `partialMaps n P` are the words of length `n` over `0, …, n` that satisfy
`P`. -/
theorem mem_partialMaps {n : ℕ} {P : List ℕ → Bool} {hone hmul} {f : List ℕ} :
    f ∈ (partialMaps n P hone hmul).elems ↔ f.length = n ∧ (∀ v ∈ f, v ≤ n) ∧ P f = true := by
  simp only [partialMaps, List.mem_filter, mem_words, List.mem_range, Nat.lt_succ_iff, and_assoc]

end ListMonoid

/-! ### Linear maps that permute a basis -/

/-- The linear map that sends the basis element `b a` to the sum of the basis elements `b c` with
`r a c`. When `r a` holds for exactly one `c`, it sends `b a` to `b c`. -/
noncomputable def basisRelabel {F A : Type*} [Field F] [AddCommGroup A] [Module F A] {d : ℕ}
    (b : Basis (Fin d) F A) (r : Fin d → Fin d → Bool) : A →ₗ[F] A :=
  b.constr F fun a => ∑ c, if r a c then b c else 0

/-- `basisRelabel b r` sends `b a` to `b c` when `c` is the only index with `r a c`. -/
theorem basisRelabel_basis {F A : Type*} [Field F] [AddCommGroup A] [Module F A] {d : ℕ}
    (b : Basis (Fin d) F A) (r : Fin d → Fin d → Bool) {a c : Fin d} (h : r a c = true)
    (huniq : ∀ c', r a c' = true → c' = c) : basisRelabel b r (b a) = b c := by
  rw [basisRelabel, Basis.constr_basis, Finset.sum_eq_single c]
  · simp [h]
  · intro c' _ hc'
    have : r a c' ≠ true := fun h' => hc' (huniq c' h')
    simp [this]
  · simp

end Catalogue
