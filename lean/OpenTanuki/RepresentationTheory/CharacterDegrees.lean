import OpenTanuki.RepresentationTheory.CharacterBasis
import OpenTanuki.RepresentationTheory.Finite
import Mathlib.RingTheory.IntegralDomain

/-! The complex character data of a finite group `G`: the number `k(G)` of its conjugacy classes and
the multiset of the degrees of its irreducible complex characters. The data is stated through the
Wedderburn decomposition of the group algebra, `ℂ[G] ≃ₐ M_{d_1}(ℂ) × ⋯ × M_{d_k}(ℂ)` with blocks of
positive size, which is what the rank bounds for group algebras consume, and it is equivalent to a
complete irredundant family of irreducible matrix representations with the degrees `d_i`.

The general facts are that the number of blocks of any such decomposition is `k(G)`, that the
squared degrees add up to `|G|`, that the multiset of degrees is unique, and that pairwise
inequivalent irreducible representations whose squared degrees add up to `|G|` form a complete
family. The last fact gives the criterion for families of groups: matrix representations with
orthonormal characters and `∑ d_i² = |G|` determine the character data
(`CharacterData.of_orthonormal`, with variants for matrices indexed by arbitrary finite types and
for two families of representations). The data is invariant under isomorphisms of groups, a finite
abelian group has `|G|` classes and only linear characters, and homomorphisms `G →* ℂ` give the
linear characters with their orthogonality relations. -/

namespace OpenTanuki.RepresentationTheory

open GroupTheory Module
open scoped Matrix

section Definition

variable (G : Type*) [Group G]

/-- The complex character data of a group `G`: it has `k` conjugacy classes, and its complex group
algebra is a product `ℂ[G] ≃ₐ M_{d_1}(ℂ) × ⋯ × M_{d_k}(ℂ)` of `k` matrix algebras of positive sizes
whose multiset `{d_1, …, d_k}` is `D`. The sizes `d_i` are the degrees of the irreducible complex
characters of `G` (`characterData_iff_exists_complete`). -/
structure CharacterData (k : ℕ) (D : Multiset ℕ) : Prop where
  /-- The group has `k` conjugacy classes. -/
  card_conjClasses : Nat.card (ConjClasses G) = k
  /-- The group algebra is a product of `k` matrix algebras with the sizes `D`. -/
  wedderburn : ∃ d : Fin k → ℕ, (∀ i, 0 < d i) ∧ Multiset.map d Finset.univ.val = D ∧
    Nonempty (MonoidAlgebra ℂ G ≃ₐ[ℂ] ((i : Fin k) → Matrix (Fin (d i)) (Fin (d i)) ℂ))

end Definition

section MatrixRepresentations

variable {G : Type*} [Group G] {K : Type*} [Field K]

/-- A matrix representation has its dimension as its degree: the character at the identity. -/
theorem MatrixRep.character_one {d : ℕ} (p : MatrixRep K G d) :
    p.toRepresentation.character 1 = d := by
  rw [Representation.char_one, Module.finrank_fin_fun]

/-- An equivalence of modules over the group algebra is an equivalence of representations. -/
noncomputable def equivOfAsModule {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] {ρ : Representation K G V} {σ : Representation K G W}
    (f : ρ.asModule ≃ₗ[MonoidAlgebra K G] σ.asModule) : ρ.Equiv σ :=
  Representation.IntertwiningMap.ofBijective
    ((Representation.IntertwiningMap.equivLinearMapAsModule ρ σ).symm f.toLinearMap) f.bijective

/-- Representations whose modules over the group algebra are equivalent have the same character. -/
theorem character_eq_of_asModule {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [Module.Finite K V] [Module.Finite K W]
    {ρ : Representation K G V} {σ : Representation K G W}
    (f : ρ.asModule ≃ₗ[MonoidAlgebra K G] σ.asModule) : ρ.character = σ.character :=
  Representation.char_iso (equivOfAsModule f)

/-- Matrix representations whose modules over the group algebra are equivalent have the same
dimension. -/
theorem MatrixRep.dim_eq_of_asModule [CharZero K] {d e : ℕ} {p : MatrixRep K G d} {q : MatrixRep K G e}
    (f : p.toRepresentation.asModule ≃ₗ[MonoidAlgebra K G] q.toRepresentation.asModule) :
    d = e := by
  have h := congrFun (character_eq_of_asModule f) 1
  rw [MatrixRep.character_one, MatrixRep.character_one] at h
  exact_mod_cast h

/-- A matrix representation whose module over the group algebra is simple has positive dimension. -/
theorem MatrixRep.pos_of_isSimpleModule {d : ℕ} {p : MatrixRep K G d}
    (h : IsSimpleModule (MonoidAlgebra K G) p.toRepresentation.asModule) : 0 < d := by
  have hn := IsSimpleModule.nontrivial (MonoidAlgebra K G) p.toRepresentation.asModule
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact absurd hn (not_nontrivial_iff_subsingleton.mpr
      (inferInstanceAs (Subsingleton (Fin 0 → K))))
  · exact hd

variable {k : ℕ}

/-- An element of the group algebra acts on a member of a matrix family through its block of the
Fourier map. -/
theorem MatrixRep.asModuleEquiv_smul (d : Fin k → ℕ)
    (ρ : (i : Fin k) → MatrixRep K G (d i)) (a : MonoidAlgebra K G) (i : Fin k)
    (v : (ρ i).toRepresentation.asModule) :
    (ρ i).toRepresentation.asModuleEquiv (a • v) =
      fourierAlgHom d ρ a i *ᵥ (ρ i).toRepresentation.asModuleEquiv v := by
  have h : (ρ i).toRepresentation.asAlgebraHom =
      Matrix.toLinAlgEquiv'.toAlgHom.comp ((Pi.evalAlgHom K _ i).comp (fourierAlgHom d ρ)) := by
    apply AlgHom.toLinearMap_injective
    apply (MonoidAlgebra.basis G K).ext
    intro g
    simp [MonoidAlgebra.basis_apply, fourierAlgHom, MatrixRep.toRepresentation]
  rw [Representation.asModuleEquiv_map_smul, h]
  rfl

end MatrixRepresentations

variable {G : Type*} [Group G] [Fintype G]

section Completeness

variable {l : ℕ} {d : Fin l → ℕ} {ρ : (i : Fin l) → MatrixRep ℂ G (d i)}

/-- Let `ρ_1, …, ρ_l` be pairwise inequivalent irreducible complex matrix representations of a
finite group `G`, of degrees `d_i`, with `∑ d_i² = |G|`. Then they form a complete family: every
irreducible representation is equivalent to one of them, and `l = k(G)`. -/
theorem isCompleteMatrixFamily_of_sum_sq
    (hI : ∀ i, IsSimpleModule (MonoidAlgebra ℂ G) (ρ i).toRepresentation.asModule)
    (hE : ∀ ⦃i j : Fin l⦄, i ≠ j →
      IsEmpty ((ρ i).toRepresentation.asModule ≃ₗ[MonoidAlgebra ℂ G]
        (ρ j).toRepresentation.asModule))
    (hsum : ∑ i, d i ^ 2 = Fintype.card G) : IsCompleteMatrixFamily d ρ := by
  classical
  obtain ⟨δ, π, hp⟩ := exists_completeMatrixFamily_card (G := G)
  have hmatch (i : Fin l) :=
    let _ := hI i
    hp.exists_linearEquiv (ρ i).toRepresentation.asModule
  choose t ht using hmatch
  have hinj : Function.Injective t := by
    intro i j hij
    by_contra he
    have e := ht j
    rw [← hij] at e
    exact (hE he).false ((ht i).some.trans e.some.symm)
  have hdeg (i : Fin l) : d i = δ (t i) := MatrixRep.dim_eq_of_asModule (ht i).some
  have hδ := sum_degree_sq δ π hp
  have hpos (j : Fin (Nat.card (ConjClasses G))) : 0 < δ j :=
    MatrixRep.pos_of_isSimpleModule (hp.irreducible j)
  have hsurj : Function.Surjective t := by
    by_contra hns
    obtain ⟨j0, hj0⟩ : ∃ j0, ∀ i, t i ≠ j0 := by simpa [Function.Surjective] using hns
    have h1 : ∑ i, d i ^ 2 = ∑ j ∈ Finset.univ.image t, δ j ^ 2 := by
      rw [Finset.sum_image fun a _ b _ h => hinj h]
      exact Finset.sum_congr rfl fun i _ => by rw [hdeg]
    have h2 : ∑ j ∈ Finset.univ.image t, δ j ^ 2 < ∑ j, δ j ^ 2 :=
      Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ j0)
        (by simpa using hj0) (pow_pos (hpos j0) 2) fun _ _ _ => Nat.zero_le _
    omega
  have hcard : l = Nat.card (ConjClasses G) := by
    simpa using Fintype.card_of_bijective ⟨hinj, hsurj⟩
  exact isCompleteMatrixFamily_of_card hI hE hcard

/-- Let `ρ_1, …, ρ_l` be a complete irredundant family of irreducible complex matrix
representations of a finite group `G`, of degrees `d_i`. Then `G` has `l` conjugacy classes and
`ℂ[G] ≃ₐ M_{d_1}(ℂ) × ⋯ × M_{d_l}(ℂ)`. -/
theorem CharacterData.of_isCompleteMatrixFamily (h : IsCompleteMatrixFamily d ρ) :
    CharacterData G l (Multiset.map d Finset.univ.val) :=
  ⟨(card_irreducibles_eq_card_conjClasses h).symm,
    d, fun i => MatrixRep.pos_of_isSimpleModule (h.irreducible i), rfl,
    ⟨fourierAlgEquiv d ρ h⟩⟩

end Completeness

section Blocks

variable {l : ℕ} {d : Fin l → ℕ}

/-- The matrix representation in the `i`-th block of a decomposition
`ℂ[G] ≃ₐ M_{d_1}(ℂ) × ⋯ × M_{d_l}(ℂ)`. -/
noncomputable def blockRep (e : MonoidAlgebra ℂ G ≃ₐ[ℂ] ((i : Fin l) → Matrix (Fin (d i)) (Fin (d i)) ℂ))
    (i : Fin l) : MatrixRep ℂ G (d i) :=
  ((Pi.evalAlgHom ℂ _ i).comp e.toAlgHom).toMonoidHom.comp (MonoidAlgebra.of ℂ G)

variable (e : MonoidAlgebra ℂ G ≃ₐ[ℂ] ((i : Fin l) → Matrix (Fin (d i)) (Fin (d i)) ℂ))

omit [Fintype G] in
/-- The Fourier map of the block representations is the decomposition itself. -/
theorem fourierAlgHom_blockRep : fourierAlgHom d (blockRep e) = e.toAlgHom := by
  apply AlgHom.toLinearMap_injective
  apply (MonoidAlgebra.basis G ℂ).ext
  intro g
  funext i
  simp [MonoidAlgebra.basis_apply, fourierAlgHom, blockRep]

omit [Fintype G] in
private theorem blockRep_smul (a : MonoidAlgebra ℂ G) (i : Fin l)
    (v : (blockRep e i).toRepresentation.asModule) :
    (blockRep e i).toRepresentation.asModuleEquiv (a • v) =
      e a i *ᵥ (blockRep e i).toRepresentation.asModuleEquiv v := by
  rw [MatrixRep.asModuleEquiv_smul d (blockRep e), fourierAlgHom_blockRep]
  rfl

private theorem exists_matrix_mulVec {n : ℕ} (x y : Fin n → ℂ) (hx : x ≠ 0) :
    ∃ M : Matrix (Fin n) (Fin n) ℂ, M *ᵥ x = y := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  refine ⟨Matrix.of fun a b => if b = j then y a / x j else 0, funext fun a => ?_⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact div_mul_cancel₀ (y a) hj

omit [Fintype G] in
/-- The block representations of a decomposition with positive sizes are irreducible. -/
theorem blockRep_isSimpleModule (hd : ∀ i, 0 < d i) (i : Fin l) :
    IsSimpleModule (MonoidAlgebra ℂ G) (blockRep e i).toRepresentation.asModule := by
  let r := (blockRep e i).toRepresentation
  have : Nontrivial r.asModule := by
    have : Nonempty (Fin (d i)) := ⟨⟨0, hd i⟩⟩
    exact inferInstanceAs (Nontrivial (Fin (d i) → ℂ))
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨this, fun x hx y => ?_⟩
  have hx' : r.asModuleEquiv x ≠ 0 := fun h => hx (r.asModuleEquiv.injective (h.trans
    (map_zero _).symm))
  obtain ⟨M, hM⟩ := exists_matrix_mulVec (r.asModuleEquiv x) (r.asModuleEquiv y) hx'
  refine ⟨e.symm (Pi.single i M), r.asModuleEquiv.injective ?_⟩
  change r.asModuleEquiv (e.symm (Pi.single i M) • x) = _
  rw [blockRep_smul, AlgEquiv.apply_symm_apply, Pi.single_eq_same, hM]

omit [Fintype G] in
/-- Distinct blocks of a decomposition with positive sizes give inequivalent representations. -/
theorem blockRep_inequivalent (hd : ∀ i, 0 < d i) {i j : Fin l} (hij : i ≠ j) :
    IsEmpty ((blockRep e i).toRepresentation.asModule ≃ₗ[MonoidAlgebra ℂ G]
      (blockRep e j).toRepresentation.asModule) := by
  classical
  refine ⟨fun f => ?_⟩
  let ri := (blockRep e i).toRepresentation
  let rj := (blockRep e j).toRepresentation
  let a := e.symm (Pi.single i 1)
  let v : Fin (d i) → ℂ := fun _ => 1
  have hv : v ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hd i⟩)
  have hi : a • ri.asModuleEquiv.symm v = ri.asModuleEquiv.symm v := by
    apply ri.asModuleEquiv.injective
    rw [blockRep_smul, AlgEquiv.apply_symm_apply, Pi.single_eq_same, LinearEquiv.apply_symm_apply,
      Matrix.one_mulVec]
  have hj (w : rj.asModule) : a • w = 0 := by
    apply rj.asModuleEquiv.injective
    rw [blockRep_smul, AlgEquiv.apply_symm_apply, Pi.single_eq_of_ne' hij, Matrix.zero_mulVec,
      map_zero]
  have h0 : f (ri.asModuleEquiv.symm v) = 0 := by rw [← hi, map_smul, hj]
  have h1 : ri.asModuleEquiv.symm v = 0 := f.injective (h0.trans (map_zero f).symm)
  exact hv (ri.asModuleEquiv.symm.injective (h1.trans (map_zero _).symm))

/-- The sizes of the blocks of a decomposition `ℂ[G] ≃ₐ M_{d_1}(ℂ) × ⋯ × M_{d_l}(ℂ)` satisfy
`∑ d_i² = |G|`. -/
theorem sum_sq_of_algEquiv
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ] ((i : Fin l) → Matrix (Fin (d i)) (Fin (d i)) ℂ)) :
    ∑ i, d i ^ 2 = Fintype.card G := by
  have he := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G ℂ), Module.finrank_pi_fintype] at he
  simpa only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, pow_two, mul_one]
    using he.symm

/-- The block representations of a decomposition `ℂ[G] ≃ₐ M_{d_1}(ℂ) × ⋯ × M_{d_l}(ℂ)` with
positive sizes form a complete irredundant family of irreducible representations. -/
theorem blockRep_isCompleteMatrixFamily (hd : ∀ i, 0 < d i) :
    IsCompleteMatrixFamily d (blockRep e) :=
  isCompleteMatrixFamily_of_sum_sq (blockRep_isSimpleModule e hd)
    (fun _ _ hij => blockRep_inequivalent e hd hij) (sum_sq_of_algEquiv e)

/-- Let `G` be a finite group with `ℂ[G] ≃ₐ M_{d_1}(ℂ) × ⋯ × M_{d_l}(ℂ)` and every `d_i ≥ 1`. Then
the number `l` of simple components is the number `k(G)` of conjugacy classes of `G`. -/
theorem card_blocks_eq_card_conjClasses
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ] ((i : Fin l) → Matrix (Fin (d i)) (Fin (d i)) ℂ))
    (hd : ∀ i, 0 < d i) : l = Nat.card (ConjClasses G) :=
  card_irreducibles_eq_card_conjClasses (blockRep_isCompleteMatrixFamily e hd)

/-- Let `G` be a finite group with `ℂ[G] ≃ₐ M_{d_1}(ℂ) × ⋯ × M_{d_l}(ℂ)` and every `d_i ≥ 1`. Then
`G` has `l` conjugacy classes and character degrees `{d_1, …, d_l}`. -/
theorem CharacterData.of_algEquiv
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ] ((i : Fin l) → Matrix (Fin (d i)) (Fin (d i)) ℂ))
    (hd : ∀ i, 0 < d i) :
    CharacterData G l (Multiset.map d Finset.univ.val) :=
  ⟨(card_blocks_eq_card_conjClasses e hd).symm, d, hd, rfl, ⟨e⟩⟩

end Blocks

section Uniqueness

variable {k : ℕ} {D : Multiset ℕ}

/-- The character data of `G` is `k` classes with the degrees `D` exactly when `G` has a complete
irredundant family of `k` irreducible complex matrix representations whose degrees are `D`. -/
theorem characterData_iff_exists_complete :
    CharacterData G k D ↔ ∃ (d : Fin k → ℕ) (ρ : (i : Fin k) → MatrixRep ℂ G (d i)),
      IsCompleteMatrixFamily d ρ ∧ Multiset.map d Finset.univ.val = D := by
  constructor
  · rintro ⟨-, d, hd, hD, ⟨e⟩⟩
    exact ⟨d, blockRep e, blockRep_isCompleteMatrixFamily e hd, hD⟩
  · rintro ⟨d, ρ, h, rfl⟩
    exact CharacterData.of_isCompleteMatrixFamily h

/-- Let `G` have the character data `k` classes with the degrees `D`. Then the squared degrees add up
to the order: `∑_{d ∈ D} d² = |G|`. -/
theorem CharacterData.sum_sq (h : CharacterData G k D) :
    (D.map (· ^ 2)).sum = Fintype.card G := by
  obtain ⟨-, d, -, rfl, ⟨e⟩⟩ := h
  rw [Multiset.map_map, ← Finset.sum_eq_multiset_sum]
  exact sum_sq_of_algEquiv e

omit [Fintype G] in
/-- Let `G` have the character data `k` classes with the degrees `D`. Then `D` has `k` members. -/
theorem CharacterData.card_degrees (h : CharacterData G k D) : Multiset.card D = k := by
  obtain ⟨-, d, -, rfl, -⟩ := h
  simp

/-- Let `G` have the character data `k` classes with the degrees `D`, and also `k'` classes with the
degrees `D'`. Then `k = k'` and `D = D'`: the Wedderburn decomposition of `ℂ[G]` is unique up to the
order of its blocks. -/
theorem CharacterData.unique {k' : ℕ} {D' : Multiset ℕ} (h : CharacterData G k D)
    (h' : CharacterData G k' D') : k = k' ∧ D = D' := by
  classical
  have hk : k = k' := h.card_conjClasses.symm.trans h'.card_conjClasses
  subst hk
  refine ⟨rfl, ?_⟩
  obtain ⟨d, ρ, hρ, rfl⟩ := characterData_iff_exists_complete.mp h
  obtain ⟨δ, π, hπ, rfl⟩ := characterData_iff_exists_complete.mp h'
  have hmatch (i : Fin k) :=
    let _ := hρ.irreducible i
    hπ.exists_linearEquiv (ρ i).toRepresentation.asModule
  choose t ht using hmatch
  have hinj : Function.Injective t := by
    intro i j hij
    by_contra he
    have e := ht j
    rw [← hij] at e
    exact (hρ.inequivalent he).false ((ht i).some.trans e.some.symm)
  have hbij : Function.Bijective t := (Finite.injective_iff_bijective).mp hinj
  let te := Equiv.ofBijective t hbij
  have hdeg : d = δ ∘ te := funext fun i => MatrixRep.dim_eq_of_asModule (ht i).some
  rw [hdeg, ← Multiset.map_map, Multiset.map_univ_val_equiv]

end Uniqueness

section Criteria

/-- Let `ρ_i`, for `i` in a finite index set `ι`, be complex matrix representations of a finite
group `G` of degrees `d_i`, whose characters are orthonormal,
`∑_{g ∈ G} tr ρ_i(g) · conj(tr ρ_j(g)) = |G| δ_{ij}`, and with `∑ d_i² = |G|`. Then `G` has `|ι|`
conjugacy classes and its character degrees are the `d_i`. -/
theorem CharacterData.of_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
    (ρ : (i : ι) → MatrixRep ℂ G (d i))
    (horth : ∀ i j, ∑ g : G, Matrix.trace (ρ i g) * star (Matrix.trace (ρ j g)) =
      if i = j then (Fintype.card G : ℂ) else 0)
    (hsum : ∑ i, d i ^ 2 = Fintype.card G) :
    CharacterData G (Fintype.card ι) (Multiset.map d Finset.univ.val) := by
  classical
  have hinner (i j : ι) : classInnerProduct (characterClass (ρ i).toRepresentation)
      (characterClass (ρ j).toRepresentation) = if i = j then 1 else 0 := by
    have hG : (Nat.card G : ℂ) ≠ 0 := NeZero.ne _
    simp only [classInnerProduct, characterClass_mk, MatrixRep.character_toRepresentation, horth,
      ← Nat.card_eq_fintype_card]
    split_ifs
    · exact inv_mul_cancel₀ hG
    · exact mul_zero _
  let e := Fintype.equivFin ι
  let d' : Fin (Fintype.card ι) → ℕ := fun a => d (e.symm a)
  let ρ' : (a : Fin (Fintype.card ι)) → MatrixRep ℂ G (d' a) := fun a => ρ (e.symm a)
  have hI (a : Fin (Fintype.card ι)) :
      IsSimpleModule (MonoidAlgebra ℂ G) (ρ' a).toRepresentation.asModule := by
    apply (Representation.irreducible_iff_isSimpleModule_asModule _).mp
    apply (isIrreducible_iff_classInnerProduct_eq_one _).mpr
    rw [hinner, ite_eq_left rfl]
  have hE : ∀ ⦃a b : Fin (Fintype.card ι)⦄, a ≠ b →
      IsEmpty ((ρ' a).toRepresentation.asModule ≃ₗ[MonoidAlgebra ℂ G]
        (ρ' b).toRepresentation.asModule) := by
    intro a b hab
    refine ⟨fun f => ?_⟩
    have hc := character_eq_of_asModule f
    have h0 := hinner (e.symm a) (e.symm b)
    rw [ite_eq_right (e.symm.injective.ne hab)] at h0
    change classInnerProduct (characterClass (ρ' a).toRepresentation)
      (characterClass (ρ' b).toRepresentation) = 0 at h0
    have hcl : characterClass (ρ' b).toRepresentation = characterClass (ρ' a).toRepresentation := by
      funext c
      obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
      simp only [characterClass_mk, hc]
    rw [hcl] at h0
    have h1 := hinner (e.symm a) (e.symm a)
    rw [ite_eq_left rfl] at h1
    exact one_ne_zero (h1.symm.trans h0)
  have hsum' : ∑ a, d' a ^ 2 = Fintype.card G := by
    rw [← hsum]
    exact Equiv.sum_comp e.symm (fun i => d i ^ 2)
  have hc := CharacterData.of_isCompleteMatrixFamily (isCompleteMatrixFamily_of_sum_sq hI hE hsum')
  have hD : Multiset.map d' Finset.univ.val = Multiset.map d Finset.univ.val := by
    change Multiset.map (d ∘ e.symm) Finset.univ.val = _
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  rwa [hD] at hc

private theorem trace_reindex {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (M : Matrix m m ℂ) : Matrix.trace (Matrix.reindex e e M) = Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun j => M j j)

/-- Let `ρ_i`, for `i` in a finite index set `ι`, be complex representations of a finite group `G`
by matrices with rows and columns indexed by finite types `κ_i`, whose characters are
orthonormal, `∑_{g ∈ G} tr ρ_i(g) · conj(tr ρ_j(g)) = |G| δ_{ij}`, and with `∑ |κ_i|² = |G|`. Then
`G` has `|ι|` conjugacy classes and its character degrees are the `|κ_i|`. -/
theorem CharacterData.of_orthonormal' {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ι → Type*)
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (ρ : (i : ι) → G →* Matrix (κ i) (κ i) ℂ)
    (horth : ∀ i j, ∑ g : G, Matrix.trace (ρ i g) * star (Matrix.trace (ρ j g)) =
      if i = j then (Fintype.card G : ℂ) else 0)
    (hsum : ∑ i, Fintype.card (κ i) ^ 2 = Fintype.card G) :
    CharacterData G (Fintype.card ι) (Multiset.map (fun i => Fintype.card (κ i)) Finset.univ.val) :=
  let ρ' : (i : ι) → MatrixRep ℂ G (Fintype.card (κ i)) := fun i =>
    (Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin (κ i))).toAlgHom.toMonoidHom.comp (ρ i)
  have htr (i : ι) (g : G) : Matrix.trace (ρ' i g) = Matrix.trace (ρ i g) := by
    change Matrix.trace (Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin (κ i)) (ρ i g)) = _
    rw [Matrix.coe_reindexAlgEquiv, trace_reindex]
  CharacterData.of_orthonormal _ ρ' (by simpa only [htr] using horth) hsum

/-- The pairing `∑_g f(g) conj(h(g))` reversed is its conjugate. -/
theorem sum_mul_star_swap {X : Type*} [Fintype X] (f h : X → ℂ) :
    ∑ g, f g * star (h g) = star (∑ g, h g * star (f g)) := by
  rw [star_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [star_mul, star_star, mul_comm]

/-- Let `ρ_i` (`i ∈ ι₁`) and `σ_j` (`j ∈ ι₂`) be two families of complex representations of a finite
group `G`, by matrices indexed by finite types `κ₁` and `κ₂`, whose characters together are
orthonormal, and with `|ι₁| |κ₁|² + |ι₂| |κ₂|² = |G|`. Then `G` has `|ι₁| + |ι₂|` conjugacy classes,
and its character degrees are `|κ₁|`, `|ι₁|` times, and `|κ₂|`, `|ι₂|` times. -/
theorem CharacterData.of_orthonormal_sum {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂]
    [DecidableEq κ₂] (ρ : ι₁ → G →* Matrix κ₁ κ₁ ℂ) (σ : ι₂ → G →* Matrix κ₂ κ₂ ℂ)
    (h11 : ∀ i j, ∑ g : G, Matrix.trace (ρ i g) * star (Matrix.trace (ρ j g)) =
      if i = j then (Fintype.card G : ℂ) else 0)
    (h12 : ∀ i j, ∑ g : G, Matrix.trace (ρ i g) * star (Matrix.trace (σ j g)) = 0)
    (h22 : ∀ i j, ∑ g : G, Matrix.trace (σ i g) * star (Matrix.trace (σ j g)) =
      if i = j then (Fintype.card G : ℂ) else 0)
    (hsum : Fintype.card ι₁ * Fintype.card κ₁ ^ 2 + Fintype.card ι₂ * Fintype.card κ₂ ^ 2 =
      Fintype.card G) :
    CharacterData G (Fintype.card ι₁ + Fintype.card ι₂)
      (Multiset.replicate (Fintype.card ι₁) (Fintype.card κ₁) +
        Multiset.replicate (Fintype.card ι₂) (Fintype.card κ₂)) := by
  let e₁ := Fintype.equivFin κ₁
  let e₂ := Fintype.equivFin κ₂
  let d : ι₁ ⊕ ι₂ → ℕ := Sum.elim (fun _ => Fintype.card κ₁) (fun _ => Fintype.card κ₂)
  let π : (i : ι₁ ⊕ ι₂) → MatrixRep ℂ G (d i) := fun i =>
    match i with
    | .inl a => (Matrix.reindexAlgEquiv ℂ ℂ e₁).toAlgHom.toMonoidHom.comp (ρ a)
    | .inr b => (Matrix.reindexAlgEquiv ℂ ℂ e₂).toAlgHom.toMonoidHom.comp (σ b)
  have htr₁ (a : ι₁) (g : G) : Matrix.trace (π (.inl a) g) = Matrix.trace (ρ a g) := by
    change Matrix.trace (Matrix.reindexAlgEquiv ℂ ℂ e₁ (ρ a g)) = _
    rw [Matrix.coe_reindexAlgEquiv, trace_reindex]
  have htr₂ (b : ι₂) (g : G) : Matrix.trace (π (.inr b) g) = Matrix.trace (σ b g) := by
    change Matrix.trace (Matrix.reindexAlgEquiv ℂ ℂ e₂ (σ b g)) = _
    rw [Matrix.coe_reindexAlgEquiv, trace_reindex]
  have horth (i j : ι₁ ⊕ ι₂) : ∑ g : G, Matrix.trace (π i g) * star (Matrix.trace (π j g)) =
      if i = j then (Fintype.card G : ℂ) else 0 := by
    rcases i with a | b <;> rcases j with a' | b'
    · simp only [htr₁, h11, Sum.inl.injEq]
    · simp only [htr₁, htr₂, h12, reduceCtorEq, ite_false]
    · simp only [htr₁, htr₂]
      rw [sum_mul_star_swap, h12, star_zero, ite_eq_right Sum.inr_ne_inl]
    · simp only [htr₂, h22, Sum.inr.injEq]
  have hsum' : ∑ i, d i ^ 2 = Fintype.card G := by
    rw [Fintype.sum_sum_type]
    simp only [d, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact hsum
  have hc := CharacterData.of_orthonormal d π horth hsum'
  have hD : Multiset.map d Finset.univ.val =
      Multiset.replicate (Fintype.card ι₁) (Fintype.card κ₁) +
        Multiset.replicate (Fintype.card ι₂) (Fintype.card κ₂) := by
    change Multiset.map d (Multiset.map Sum.inl Finset.univ.val +
      Multiset.map Sum.inr Finset.univ.val) = _
    rw [Multiset.map_add, Multiset.map_map, Multiset.map_map]
    simp only [Function.comp_def, d, Sum.elim_inl, Sum.elim_inr, Multiset.map_const',
      Finset.card_val, Finset.card_univ]
  rwa [Fintype.card_sum, hD] at hc

omit [Fintype G] in
/-- Let `G ≃* H` be an isomorphism of groups. Then `G` and `H` have the same character data. -/
theorem CharacterData.congr {H : Type*} [Group H] {k : ℕ} {D : Multiset ℕ} (φ : G ≃* H)
    (h : CharacterData G k D) : CharacterData H k D := by
  obtain ⟨hk, d, hd, hD, ⟨e⟩⟩ := h
  refine ⟨?_, d, hd, hD, ⟨(MonoidAlgebra.domCongr ℂ ℂ φ).symm.trans e⟩⟩
  rw [← hk]
  refine (Nat.card_eq_of_bijective (ConjClasses.map φ.symm.toMonoidHom) ⟨?_, ?_⟩)
  · intro a b hab
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective a
    obtain ⟨y, rfl⟩ := ConjClasses.mk_surjective b
    have hab' : ConjClasses.mk (φ.symm x) = ConjClasses.mk (φ.symm y) := hab
    rw [ConjClasses.mk_eq_mk_iff_isConj] at hab' ⊢
    simpa using φ.toMonoidHom.map_isConj hab'
  · exact ConjClasses.map_surjective φ.symm.surjective

/-- Let `G` be a finite abelian group. Then `G` has `|G|` conjugacy classes and all of its
irreducible complex characters have degree `1`. -/
theorem CharacterData.of_commGroup {A : Type*} [CommGroup A] [Fintype A] :
    CharacterData A (Fintype.card A) (Multiset.replicate (Fintype.card A) 1) := by
  classical
  have hk : Nat.card (ConjClasses A) = Fintype.card A := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (ConjClasses.mkEquiv (α := A))).symm
  obtain ⟨δ, π, hp⟩ := exists_completeMatrixFamily_card (G := A)
  have hsq := sum_degree_sq δ π hp
  have hpos (j : Fin (Nat.card (ConjClasses A))) : 0 < δ j :=
    MatrixRep.pos_of_isSimpleModule (hp.irreducible j)
  have hone : ∀ j, δ j = 1 := by
    have hs : ∑ j, δ j ^ 2 = ∑ _j : Fin (Nat.card (ConjClasses A)), 1 := by
      rw [← hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hk, smul_eq_mul, mul_one]
    have hle : ∀ j ∈ Finset.univ, 1 ≤ δ j ^ 2 := fun j _ => Nat.one_le_pow _ _ (hpos j)
    have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hs.symm
    intro j
    have := (heq j (Finset.mem_univ j)).symm
    simpa using this
  have hc := CharacterData.of_isCompleteMatrixFamily hp
  have hD : Multiset.map δ Finset.univ.val = Multiset.replicate (Fintype.card A) 1 := by
    rw [Multiset.eq_replicate]
    refine ⟨by simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
      hk], fun b hb => ?_⟩
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hb
    exact hone j
  rw [hD] at hc
  rwa [hk] at hc

end Criteria

section LinearCharacters

/-- A homomorphism `χ : G →* ℂ` as a matrix representation of degree `1`. -/
noncomputable def linearRep (χ : G →* ℂ) : MatrixRep ℂ G 1 :=
  (Matrix.scalar (Fin 1) : ℂ →+* Matrix (Fin 1) (Fin 1) ℂ).toMonoidHom.comp χ

omit [Fintype G] in
/-- The character of the representation of degree `1` given by `χ` is `χ`. -/
@[simp] theorem trace_linearRep (χ : G →* ℂ) (g : G) : Matrix.trace (linearRep χ g) = χ g := by
  simp [linearRep]

/-- The values of a homomorphism `χ : G →* ℂ` of a finite group satisfy `conj (χ g) = χ g⁻¹`. -/
theorem star_hom_apply (χ : G →* ℂ) (g : G) : star (χ g) = χ g⁻¹ := by
  have hmul : χ g * χ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hne : χ g ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have hpow : χ g ^ Fintype.card G = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
  have hnorm : ‖χ g‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero
  have hinv : (χ g)⁻¹ = χ g⁻¹ := inv_eq_of_mul_eq_one_right hmul
  rw [← hinv, Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]
  simp

/-- Two homomorphisms `χ, ψ : G →* ℂ` of a finite group satisfy the orthogonality relation
`∑_{g ∈ G} χ(g) conj(ψ(g)) = |G|` if `χ = ψ` and `0` otherwise. -/
theorem sum_hom_mul_star (χ ψ : G →* ℂ) [Decidable (χ = ψ)] :
    ∑ g : G, χ g * star (ψ g) = if χ = ψ then (Fintype.card G : ℂ) else 0 := by
  simp only [star_hom_apply]
  have hmul (g : G) : ψ g * ψ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  let ν : G →* ℂ :=
    { toFun := fun g => χ g * ψ g⁻¹
      map_one' := by simp
      map_mul' := fun a b => by simp only [map_mul, mul_inv_rev]; ring }
  split_ifs with h
  · subst h
    rw [Finset.sum_congr rfl fun g _ => hmul g]
    simp
  · have hν : ν ≠ 1 := by
      intro hν
      apply h
      ext g
      have hg : χ g * ψ g⁻¹ = 1 := DFunLike.congr_fun hν g
      calc χ g = χ g * (ψ g⁻¹ * ψ g) := by rw [mul_comm (ψ g⁻¹), hmul, mul_one]
        _ = ψ g := by rw [← mul_assoc, hg, one_mul]
    exact sum_hom_units_eq_zero ν hν

end LinearCharacters

end OpenTanuki.RepresentationTheory
