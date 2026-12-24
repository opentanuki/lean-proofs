import Catalogue.Properties.Transfer
import Catalogue.Support.Combinatorial
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.List.GetD

/-! Helpers for the properties of the algebras of the partition `unproved-algebras`.

* **Orbital algebras.** Let a finite set `X` carry a labelling `lab : X → X → Fin N` of its pairs of
  points whose classes are orbits: every label occurs, and two pairs with the same label are
  related by a permutation of `X` that preserves every label (`IsOrbitalLabeling`). The number
  `pathCount lab a b x y` of points `z` with `lab x z = a` and `lab z y = b` then depends only on
  `lab x y` (`IsOrbitalLabeling.pathCount_eq`). An algebra `StructAlg R T` whose structure constants
  count these paths (`CountsPaths lab T`) maps injectively and multiplicatively to the matrices
  indexed by `X`, by `x ↦ (x_{lab u v})_{u,v}` (`toMatrix_injective`, `toMatrix_mul`). It is
  therefore associative, with identity the sum of the basis elements of the labels of the diagonal
  (`orbitalUnit`), and a ring (`orbitalRing`). Over a field in which the number of pairs of each label
  is not zero, for instance every field of characteristic `0`, the trace form of the matrices is
  nondegenerate on the algebra while it vanishes on nilpotent elements, so the Jacobson radical is
  zero and the algebra is semisimple (`isSemisimple_orbital`). The Schur algebras and the
  Terwilliger algebras of the Hamming schemes are such algebras.
* **Permutations with prescribed values.** Two maps `f g : ι → β` on a finite type whose fibers have
  the same cardinalities differ by a permutation of `ι` (`exists_perm_comp_eq`). -/

namespace Catalogue.Properties.UnprovedAlgebras

open OpenTanuki Properties Finset Matrix

/-! ### Permutations with prescribed values -/

section PermOfFibers

/-- Two maps `f g : ι → β` on a finite type whose fibers have the same numbers of elements differ by
a permutation `σ` of `ι`: `g = f ∘ σ`. -/
theorem exists_perm_comp_eq {ι β : Type*} [Fintype ι] [DecidableEq β] (f g : ι → β)
    (h : ∀ b, (univ.filter fun i => f i = b).card = (univ.filter fun i => g i = b).card) :
    ∃ σ : Equiv.Perm ι, ∀ i, f (σ i) = g i := by
  classical
  have e : ∀ b, { i // g i = b } ≃ { i // f i = b } := fun b =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype, h b])
  exact ⟨Equiv.ofFiberEquiv e, fun i => Equiv.ofFiberEquiv_map e i⟩

end PermOfFibers

/-! ### Words of maps and sums over ranges -/

section Words

/-- A sum over the list `0, …, m - 1` is a sum over `Finset.range m`. -/
theorem sum_map_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (m : ℕ) :
    ((List.range m).map g).sum = ∑ i ∈ Finset.range m, g i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The sum of the concatenation of lists `L a` for `a < m`. -/
theorem sum_flatMap_range {M : Type*} [AddCommMonoid M] (L : ℕ → List M) (m : ℕ) :
    ((List.range m).flatMap L).sum = ∑ a ∈ Finset.range m, (L a).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The number of entries of `ofFn f` with a property is the number of positions where `f` has
it. -/
theorem length_filter_ofFn {α : Type*} {m : ℕ} (f : Fin m → α) (p : α → Bool) :
    ((List.ofFn f).filter p).length = (univ.filter fun k => p (f k) = true).card := by
  rw [List.ofFn_eq_map, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
  congr 1
  ext k
  simp

variable {n r : ℕ}

/-- The word `w(0) w(1) ⋯ w(r - 1)` of a map `w : Fin r → Fin n`. -/
def toWord (w : Fin r → Fin n) : List ℕ := List.ofFn fun k => (w k : ℕ)

theorem toWord_injective : Function.Injective (toWord : (Fin r → Fin n) → List ℕ) := by
  intro w w' h
  have := List.ofFn_injective h
  funext k
  exact Fin.ext (congrFun this k)

/-- The words of length `r` over `{0, …, n - 1}` are the words of the maps `Fin r → Fin n`. -/
theorem mem_words_iff {l : List ℕ} :
    l ∈ words (List.range n) r ↔ ∃ w : Fin r → Fin n, toWord w = l := by
  rw [mem_words]
  constructor
  · rintro ⟨hl, hmem⟩
    refine ⟨fun k => ⟨l[k.1], List.mem_range.mp (hmem _ (List.getElem_mem _))⟩, ?_⟩
    apply List.ext_getElem
    · simp [toWord, hl]
    · intro i h₁ h₂
      simp [toWord]
  · rintro ⟨w, rfl⟩
    refine ⟨by simp [toWord], fun a ha => ?_⟩
    simp only [toWord, List.mem_ofFn] at ha
    obtain ⟨k, rfl⟩ := ha
    exact List.mem_range.mpr (w k).2

/-- The words of length `r` over `{0, …, n - 1}`, as a finite set, are the image of the maps. -/
theorem toFinset_words :
    (words (List.range n) r).toFinset =
      (univ : Finset (Fin r → Fin n)).map ⟨toWord, toWord_injective⟩ := by
  ext l
  simp only [List.mem_toFinset, mem_words_iff, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]

/-- Counting words with a property is counting maps whose words have it. -/
theorem length_filter_words (P : List ℕ → Bool) :
    ((words (List.range n) r).filter P).length =
      (univ.filter fun w : Fin r → Fin n => P (toWord w) = true).card := by
  rw [← List.toFinset_card_of_nodup ((nodup_words List.nodup_range r).filter _),
    List.toFinset_filter, toFinset_words, Finset.filter_map, Finset.card_map]
  rfl

end Words

/-! ### Orbital algebras -/

section Orbital

variable {X : Type*} [Fintype X] {N : ℕ}

/-- The number of points `z` with `(x, z)` labelled `a` and `(z, y)` labelled `b`. -/
def pathCount (lab : X → X → Fin N) (a b : Fin N) (x y : X) : ℕ :=
  (univ.filter fun z => lab x z = a ∧ lab z y = b).card

/-- A labelling of the pairs of points of `X` by `Fin N` whose classes are the orbits of a group of
permutations: every label occurs, and two pairs with the same label are related by a permutation
of `X` that preserves every label. -/
structure IsOrbitalLabeling (lab : X → X → Fin N) : Prop where
  exists_lab_eq : ∀ c, ∃ x y, lab x y = c
  exists_perm : ∀ x y x' y', lab x y = lab x' y' →
    ∃ g : Equiv.Perm X, g x = x' ∧ g y = y' ∧ ∀ u v, lab (g u) (g v) = lab u v

namespace IsOrbitalLabeling

variable {lab : X → X → Fin N}

/-- The number of paths `x → z → y` through two given labels depends only on the label of
`(x, y)`. -/
theorem pathCount_eq (h : IsOrbitalLabeling lab) (a b : Fin N) {x y x' y' : X}
    (hxy : lab x y = lab x' y') : pathCount lab a b x y = pathCount lab a b x' y' := by
  obtain ⟨g, hx, hy, hg⟩ := h.exists_perm x y x' y' hxy
  unfold pathCount
  refine Finset.card_nbij' (fun z => g z) (fun z => g.symm z) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hz ⊢
    rw [← hx, ← hy, hg, hg]
    exact hz
  · intro z hz
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hz ⊢
    rw [← hg x (g.symm z), ← hg (g.symm z) y, Equiv.apply_symm_apply, hx, hy]
    exact hz
  · intro z _
    simp
  · intro z _
    simp

omit [Fintype X] in
/-- A label of a pair `(z, z)` on the diagonal labels only pairs on the diagonal. -/
theorem eq_of_lab_eq_self (h : IsOrbitalLabeling lab) {x y z : X} (hxy : lab z z = lab x y) :
    x = y := by
  obtain ⟨g, hx, hy, -⟩ := h.exists_perm z z x y hxy
  rw [← hx, ← hy]

omit [Fintype X] in
/-- Exchanging the points of two pairs with the same label gives two pairs with the same
label. -/
theorem lab_swap (h : IsOrbitalLabeling lab) {x y x' y' : X} (hxy : lab x y = lab x' y') :
    lab y x = lab y' x' := by
  obtain ⟨g, hx, hy, hg⟩ := h.exists_perm x y x' y' hxy
  rw [← hx, ← hy, hg]

end IsOrbitalLabeling

variable {R : Type*} [CommRing R] {T : Tensor N N N R}

/-- The structure constants `T` count the paths of a labelling: the coefficient of the basis
element `lab x y` in the product of the basis elements `a` and `b` is `pathCount lab a b x y`. -/
def CountsPaths (lab : X → X → Fin N) (T : Tensor N N N R) : Prop :=
  ∀ a b x y, T a b (lab x y) = (pathCount lab a b x y : R)

omit [Fintype X] in
/-- The matrix `(x_{lab u v})_{u, v}` of an element `x = ∑_c x_c e_c` of the algebra of a labelling:
the sum of the matrices of the labels, each with the coefficient of its basis element. -/
def toMatrix (lab : X → X → Fin N) : StructAlg R T →ₗ[R] Matrix X X R where
  toFun x := Matrix.of fun u v => x (lab u v)
  map_add' x y := by ext; simp only [StructAlg.add_apply, Matrix.of_apply, Matrix.add_apply]
  map_smul' c x := by
    ext; simp only [StructAlg.smul_apply, Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply,
      smul_eq_mul]

omit [Fintype X] in
@[simp] theorem toMatrix_apply (lab : X → X → Fin N) (x : StructAlg R T) (u v : X) :
    toMatrix lab x u v = x (lab u v) := rfl

omit [Fintype X] in
/-- An element is determined by its matrix, since every label occurs. -/
theorem toMatrix_injective {lab : X → X → Fin N} (h : IsOrbitalLabeling lab) :
    Function.Injective (toMatrix lab : StructAlg R T →ₗ[R] Matrix X X R) := by
  intro x y hxy
  refine StructAlg.ext fun c => ?_
  obtain ⟨u, v, huv⟩ := h.exists_lab_eq c
  have := congrArg (fun M => M u v) hxy
  simpa only [toMatrix_apply, huv] using this

private theorem sum_boole_mul (p q : X → Prop) [DecidablePred p] [DecidablePred q] :
    ∑ z, (if p z then (1 : R) else 0) * (if q z then 1 else 0) =
      ((univ.filter fun z => p z ∧ q z).card : R) := by
  simp only [ite_mul, one_mul, zero_mul, ← ite_and]
  rw [Finset.sum_boole]

/-- The matrix of a product is the product of the matrices. -/
theorem toMatrix_mul {lab : X → X → Fin N} (hT : CountsPaths lab T) (x y : StructAlg R T) :
    toMatrix lab (x * y) = toMatrix lab x * toMatrix lab y := by
  ext u v
  rw [toMatrix_apply, StructAlg.mul_apply, Matrix.mul_apply]
  simp only [toMatrix_apply]
  let f : X → Fin N → Fin N → R := fun z i j =>
    ((if lab u z = i then (1 : R) else 0) * (if lab z v = j then 1 else 0)) * (x i * y j)
  have hz (z : X) : x (lab u z) * y (lab z v) = ∑ i, ∑ j, f z i j := by
    rw [Finset.sum_eq_single (lab u z) (fun b _ hb => by simp [f, Ne.symm hb]) (by simp)]
    rw [Finset.sum_eq_single (lab z v) (fun b _ hb => by simp [f, Ne.symm hb]) (by simp)]
    simp [f]
  calc ∑ i, ∑ j, T i j (lab u v) * x i * y j
      = ∑ i, ∑ j, ∑ z, f z i j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [f]
        rw [← Finset.sum_mul, sum_boole_mul, hT, pathCount, mul_assoc]
    _ = ∑ i, ∑ z, ∑ j, f z i j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ z, ∑ i, ∑ j, f z i j := Finset.sum_comm
    _ = ∑ z, x (lab u z) * y (lab z v) := Finset.sum_congr rfl fun z _ => (hz z).symm

/-- The product of an algebra of an orbital labelling is associative. -/
theorem mul_assoc_orbital {lab : X → X → Fin N} (h : IsOrbitalLabeling lab) (hT : CountsPaths lab T)
    (x y z : StructAlg R T) : x * y * z = x * (y * z) :=
  toMatrix_injective h (by simp only [toMatrix_mul hT, Matrix.mul_assoc])

/-- The algebra of an orbital labelling is associative. -/
theorem isAssociative_orbital {lab : X → X → Fin N} (h : IsOrbitalLabeling lab)
    (hT : CountsPaths lab T) : IsAssociative (StructAlg R T) :=
  isAssociative_iff.mpr (mul_assoc_orbital h hT)

/-- The identity of the algebra of a labelling: the sum of the basis elements of the labels of the
pairs `(x, x)` on the diagonal. -/
def orbitalUnit (lab : X → X → Fin N) : StructAlg R T :=
  fun c => if ∃ x, lab x x = c then 1 else 0

/-- The matrix of `orbitalUnit` is the identity matrix. -/
theorem toMatrix_orbitalUnit [DecidableEq X] {lab : X → X → Fin N} (h : IsOrbitalLabeling lab) :
    toMatrix lab (orbitalUnit lab : StructAlg R T) = 1 := by
  ext u v
  rw [toMatrix_apply, orbitalUnit, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv
    simp
  · have hz : ¬ ∃ z, lab z z = lab u v := by
      rintro ⟨z, hz⟩
      exact huv (h.eq_of_lab_eq_self hz)
    simp only [hz, huv, ↓reduceIte]

theorem orbitalUnit_mul {lab : X → X → Fin N} (h : IsOrbitalLabeling lab) (hT : CountsPaths lab T)
    (x : StructAlg R T) : orbitalUnit lab * x = x := by
  classical
  exact toMatrix_injective h (by rw [toMatrix_mul hT, toMatrix_orbitalUnit h, Matrix.one_mul])

theorem mul_orbitalUnit {lab : X → X → Fin N} (h : IsOrbitalLabeling lab) (hT : CountsPaths lab T)
    (x : StructAlg R T) : x * orbitalUnit lab = x := by
  classical
  exact toMatrix_injective h (by rw [toMatrix_mul hT, toMatrix_orbitalUnit h, Matrix.mul_one])

/-- The algebra of an orbital labelling is unital, with identity `orbitalUnit lab`. -/
theorem isUnital_orbital {lab : X → X → Fin N} (h : IsOrbitalLabeling lab)
    (hT : CountsPaths lab T) : Properties.IsUnital (StructAlg R T) :=
  ⟨⟨orbitalUnit lab, fun x => ⟨orbitalUnit_mul h hT x, mul_orbitalUnit h hT x⟩⟩⟩

/-- The ring structure of the algebra of an orbital labelling, with identity `orbitalUnit lab`. -/
abbrev orbitalRing {lab : X → X → Fin N} (h : IsOrbitalLabeling lab) (hT : CountsPaths lab T) :
    Ring (StructAlg R T) :=
  StructAlg.ring (orbitalUnit lab) (orbitalUnit_mul h hT) (mul_orbitalUnit h hT)
    (mul_assoc_orbital h hT)

/-- The algebra structure over the coefficient ring of `orbitalRing`. -/
abbrev orbitalAlgebra {lab : X → X → Fin N} (h : IsOrbitalLabeling lab) (hT : CountsPaths lab T) :
    @Algebra R (StructAlg R T) _ (orbitalRing h hT).toSemiring :=
  letI := orbitalRing h hT
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- The matrix map as a ring homomorphism from `orbitalRing`. -/
def toMatrixRingHom [DecidableEq X] {lab : X → X → Fin N} (h : IsOrbitalLabeling lab) (hT : CountsPaths lab T) :
    @RingHom (StructAlg R T) (Matrix X X R) (orbitalRing h hT).toNonAssocSemiring _ :=
  letI := orbitalRing h hT
  { toFun := toMatrix lab
    map_one' := toMatrix_orbitalUnit h
    map_mul' := toMatrix_mul hT
    map_zero' := (toMatrix lab).map_zero
    map_add' := (toMatrix lab).map_add }

/-- The trace of the product of the matrix of the basis element `c` with the matrix of `x` is the
sum of the coordinates `x_{lab v u}` over the pairs `(u, v)` labelled `c`. -/
private theorem trace_basis_mul (lab : X → X → Fin N) (c : Fin N) (x : StructAlg R T) :
    (toMatrix lab (StructAlg.basis c : StructAlg R T) * toMatrix lab x).trace =
      ∑ u, ∑ v, if lab u v = c then x (lab v u) else 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, toMatrix_apply, StructAlg.basis_apply]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : lab u v = c
  · simp [huv]
  · simp [huv, Ne.symm huv]

/-- Over a field in which the number of pairs of every label is not zero, for instance a field of
characteristic `0`, the algebra of an orbital labelling is semisimple: an element `x` of the
Jacobson radical makes every `y x` nilpotent, so the traces of the matrices of `e_c x` vanish,
and these traces are the coordinates of `x` times the numbers of pairs. -/
theorem isSemisimple_orbital {F : Type*} [Field F] {T : Tensor N N N F} {lab : X → X → Fin N}
    (h : IsOrbitalLabeling lab) (hT : CountsPaths lab T)
    (hcard : ∀ c, (((univ : Finset (X × X)).filter fun p => lab p.1 p.2 = c).card : F) ≠ 0) :
    @IsSemisimple (StructAlg F T) (orbitalRing h hT) := by
  classical
  let _ := orbitalRing h hT
  let _ := orbitalAlgebra h hT
  have : IsArtinianRing (StructAlg F T) := IsArtinianRing.of_finite F (StructAlg F T)
  show IsSemisimpleRing (StructAlg F T)
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson]
  obtain ⟨n, hn⟩ := (IsSemiprimaryRing.isNilpotent : IsNilpotent (Ring.jacobson (StructAlg F T)))
  rw [eq_bot_iff]
  intro x hx
  rw [Ideal.mem_bot]
  -- every `y * x` is nilpotent, so its matrix has trace zero
  have htr : ∀ y : StructAlg F T, (toMatrix lab y * toMatrix lab x).trace = 0 := by
    intro y
    have hyx : y * x ∈ Ring.jacobson (StructAlg F T) := (Ring.jacobson _).mul_mem_left y hx
    have hnil : IsNilpotent (y * x) := ⟨n, by
      have := Ideal.pow_mem_pow hyx n
      rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at this
      exact this⟩
    have hM : IsNilpotent (toMatrix lab (y * x) : Matrix X X F) :=
      hnil.map (toMatrixRingHom h hT)
    rw [← toMatrix_mul hT]
    exact (Matrix.isNilpotent_trace_of_isNilpotent hM).eq_zero
  refine StructAlg.ext fun c' => ?_
  obtain ⟨u₀, v₀, h₀⟩ := h.exists_lab_eq c'
  have key := htr (StructAlg.basis (lab v₀ u₀))
  rw [trace_basis_mul] at key
  have hconst : ∀ u v, (if lab u v = lab v₀ u₀ then x (lab v u) else 0) =
      if lab u v = lab v₀ u₀ then x c' else 0 := by
    intro u v
    by_cases huv : lab u v = lab v₀ u₀
    · simp only [huv, ↓reduceIte, h.lab_swap huv, h₀]
    · simp only [huv, ↓reduceIte]
  simp only [hconst] at key
  rw [← Fintype.sum_prod_type' (fun u v => if lab u v = lab v₀ u₀ then x c' else 0),
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at key
  exact (mul_eq_zero.mp key).resolve_left (hcard _)

/-- In characteristic `0` every label of an orbital labelling has a nonzero number of pairs. -/
theorem card_lab_ne_zero {F : Type*} [Field F] [CharZero F] {lab : X → X → Fin N}
    (h : IsOrbitalLabeling lab) (c : Fin N) :
    (((univ : Finset (X × X)).filter fun p => lab p.1 p.2 = c).card : F) ≠ 0 := by
  rw [Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  obtain ⟨u, v, huv⟩ := h.exists_lab_eq c
  exact ⟨(u, v), by simp [huv]⟩

end Orbital

end Catalogue.Properties.UnprovedAlgebras
