import OpenTanuki.RepresentationTheory.CharacterDegrees

/-! Character data from integer combinations of known characters.

A character source of a group `G` is a representation `ρ_t : G → GL(ℂ^{κ_t})` by matrices indexed
by a finite type, with character `χ_t(g) = tr ρ_t(g)`; permutation representations, representations
given by explicit matrices, and their Kronecker products are sources. Integer combinations
`ψ_j = ∑_t a_{jt} χ_t` are virtual characters.

Let `G` be finite and let `ψ_1, …, ψ_m` be virtual characters that are orthonormal,
`∑_{g ∈ G} ψ_i(g) conj(ψ_j(g)) = |G| δ_{ij}`, with `ψ_j(1) = d_j ∈ ℕ` and `∑ d_j² = |G|`. Then each
`ψ_j` is the character of an irreducible representation of degree `d_j`, these are all the
irreducible representations, and `G` has `m` conjugacy classes and character degrees `d_1, …, d_m`
(`CharacterData.of_virtual`).

The proof expands each source in the irreducible characters `χ_c` of a complete family: the
coefficient `⟨χ_t, χ_c⟩` is the dimension of a space of intertwiners, a natural number, so
`ψ_j = ∑_c A_{jc} χ_c` with integers `A_{jc}`. Orthonormality gives `∑_c A_{ic} A_{jc} = δ_{ij}`, so
each row of `A` has a single entry `±1`, in pairwise distinct columns `c(j)`. Evaluation at the
identity gives `d_j = ±δ_{c(j)}`, hence the sign is `+` and `d_j = δ_{c(j)}`, and `∑ d_j² = |G| = ∑ δ_c²`
forces every column to be hit. -/

namespace OpenTanuki.RepresentationTheory

open Module GroupTheory

/-- A complex representation of `G` by matrices indexed by a finite type: a source of characters. -/
structure CharSource (G : Type*) [Group G] where
  /-- The index type of the matrices. -/
  κ : Type
  [fintype : Fintype κ]
  [decEq : DecidableEq κ]
  /-- The matrices of the group elements. -/
  rep : G →* Matrix κ κ ℂ

attribute [instance] CharSource.fintype CharSource.decEq

namespace CharSource

variable {G : Type*} [Group G]

/-- The representation of a source on column vectors. -/
noncomputable def toRepresentation (s : CharSource G) : Representation ℂ G (s.κ → ℂ) :=
  Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom.comp s.rep

/-- The character of a source: the trace of its matrices. -/
noncomputable def character (s : CharSource G) (g : G) : ℂ := (s.rep g).trace

theorem character_toRepresentation (s : CharSource G) (g : G) :
    s.toRepresentation.character g = s.character g := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ s.κ)]
  change Matrix.trace (LinearMap.toMatrix (Pi.basisFun ℂ s.κ) (Pi.basisFun ℂ s.κ)
    (Matrix.toLin' (s.rep g))) = _
  rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  rfl

/-- A character is a class function. -/
theorem character_conj (s : CharSource G) (g x : G) : s.character (x * g * x⁻¹) = s.character g := by
  simp only [character, map_mul]
  rw [Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]

/-- The Kronecker product of two sources: the tensor product of the representations. -/
noncomputable def kron (s u : CharSource G) : CharSource G where
  κ := s.κ × u.κ
  rep :=
    { toFun := fun g => Matrix.kroneckerMap (· * ·) (s.rep g) (u.rep g)
      map_one' := by simp only [map_one, Matrix.one_kronecker_one]
      map_mul' := fun g h => by simp only [map_mul, Matrix.mul_kronecker_mul] }

/-- The character of a Kronecker product is the product of the characters. -/
theorem character_kron (s u : CharSource G) (g : G) :
    (s.kron u).character g = s.character g * u.character g :=
  Matrix.trace_kronecker (s.rep g) (u.rep g)

end CharSource

variable {G : Type*} [Group G] [Fintype G]

/-- The virtual character `ψ_j = ∑_t a_{jt} χ_t` of an integer combination of sources. -/
noncomputable def virtualCharacter {T m : ℕ} (src : Fin T → CharSource G) (a : Fin m → Fin T → ℤ)
    (j : Fin m) (g : G) : ℂ :=
  ∑ t, (a j t : ℂ) * (src t).character g

section Expansion

variable {l : ℕ} {δ : Fin l → ℕ} {ρ : (c : Fin l) → MatrixRep ℂ G (δ c)}

/-- The characters of a complete family are orthonormal. -/
theorem classInnerProduct_family (h : IsCompleteMatrixFamily δ ρ) (c d : Fin l) :
    classInnerProduct (characterClass (ρ c).toRepresentation)
      (characterClass (ρ d).toRepresentation) = if c = d then 1 else 0 := by
  classical
  let _ (i : Fin l) : Representation.IsIrreducible (ρ i).toRepresentation :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mpr (h.irreducible i)
  rw [classInnerProduct_irreducible]
  by_cases he : c = d
  · subst d
    rw [ite_eq_left (show Nonempty _ from ⟨Representation.Equiv.refl _⟩), ite_eq_left rfl]
  · have hne : ¬ Nonempty ((ρ d).toRepresentation.Equiv (ρ c).toRepresentation) :=
      fun ⟨e⟩ => (h.inequivalent (Ne.symm he)).false (equivAsModule e)
    rw [ite_eq_right hne, ite_eq_right he]

/-- The inner product is linear in its first argument over finite sums. -/
theorem classInnerProduct_sum_smul {ι : Type*} (s : Finset ι) (x : ι → ℂ)
    (f : ι → ConjClasses G → ℂ) (ψ : ConjClasses G → ℂ) :
    classInnerProduct (∑ i ∈ s, x i • f i) ψ = ∑ i ∈ s, x i * classInnerProduct (f i) ψ := by
  simp only [classInnerProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => by ring

/-- Every class function is the combination of the characters of a complete family with its inner
products as coefficients. -/
theorem eq_sum_classInnerProduct (h : IsCompleteMatrixFamily δ ρ) (f : ConjClasses G → ℂ) :
    f = ∑ c, classInnerProduct f (characterClass (ρ c).toRepresentation) •
      characterClass (ρ c).toRepresentation := by
  let B := irreducibleCharacterBasis h
  have hrepr (d : Fin l) : B.repr f d = classInnerProduct f (characterClass (ρ d).toRepresentation) := by
    conv_rhs => rw [← B.sum_repr f]
    rw [classInnerProduct_sum_smul]
    simp only [B, irreducibleCharacterBasis_apply, classInnerProduct_family h, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  conv_lhs => rw [← B.sum_repr f]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hrepr, irreducibleCharacterBasis_apply]

/-- The inner product of a source with a member of a complete family is a natural number. -/
theorem exists_classInnerProduct_source_eq_nat (s : CharSource G) (c : Fin l) :
    ∃ N : ℕ, classInnerProduct (characterClass s.toRepresentation)
      (characterClass (ρ c).toRepresentation) = N := by
  refine ⟨finrank ℂ (Representation.IntertwiningMap (ρ c).toRepresentation s.toRepresentation), ?_⟩
  let _ := invertibleOfNonzero (NeZero.ne (Nat.card G : ℂ))
  rw [classInnerProduct_characters]
  exact Representation.card_inv_mul_sum_char_mul_char_eq_finrank _ _

end Expansion

section Integers

/-- An integer vector with square sum `1` has a single entry `±1`. -/
theorem exists_unique_of_sum_sq_eq_one {l : ℕ} (A : Fin l → ℤ) (h : ∑ c, A c ^ 2 = 1) :
    ∃ c, A c ^ 2 = 1 ∧ ∀ c', c' ≠ c → A c' = 0 := by
  classical
  have hle (c : Fin l) : A c ^ 2 ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun c => A c ^ 2) (fun i _ => sq_nonneg (A i))
      (Finset.mem_univ c)
  obtain ⟨c, hc⟩ : ∃ c, A c ≠ 0 := by
    by_contra hz
    push Not at hz
    simp [hz] at h
  have hc1 : A c ^ 2 = 1 := le_antisymm (hle c) (by
    have := sq_pos_of_ne_zero hc
    omega)
  refine ⟨c, hc1, fun c' hc' => ?_⟩
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin l)) (fun i => A i ^ 2)
    (Finset.mem_univ c)
  rw [h, hc1] at hsplit
  have hz : ∑ i ∈ Finset.univ.erase c, A i ^ 2 = 0 := by omega
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (A i))).mp hz c'
    (Finset.mem_erase.mpr ⟨hc', Finset.mem_univ c'⟩)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this

end Integers

variable {T m : ℕ}

/-- Let `ψ_1, …, ψ_m` be integer combinations of the characters of sources of a finite group `G`
that are orthonormal, `∑_{g ∈ G} ψ_i(g) conj(ψ_j(g)) = |G| δ_{ij}`, with natural numbers
`ψ_j(1) = d_j` and `∑ d_j² = |G|`. Then the `ψ_j` are the irreducible characters of `G`, so `G` has `m`
conjugacy classes and character degrees `d_1, …, d_m`. -/
theorem CharacterData.of_virtual (src : Fin T → CharSource G) (a : Fin m → Fin T → ℤ)
    (d : Fin m → ℕ)
    (horth : ∀ i j, ∑ g : G, virtualCharacter src a i g * star (virtualCharacter src a j g) =
      if i = j then (Fintype.card G : ℂ) else 0)
    (hdeg : ∀ j, virtualCharacter src a j 1 = d j)
    (hsum : ∑ j, d j ^ 2 = Fintype.card G) :
    CharacterData G m (Multiset.map d Finset.univ.val) := by
  classical
  obtain ⟨δ, ρ, hρ⟩ := exists_completeMatrixFamily_card (G := G)
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hNG : (Nat.card G : ℂ) = Fintype.card G := by rw [Nat.card_eq_fintype_card]
  -- the multiplicities of the irreducibles in the sources
  choose N hN using fun t c => exists_classInnerProduct_source_eq_nat (ρ := ρ) (src t) c
  have hexp (t : Fin T) (g : G) :
      (src t).character g = ∑ c, (N t c : ℂ) * (ρ c).toRepresentation.character g := by
    have h := congrFun (eq_sum_classInnerProduct hρ (characterClass (src t).toRepresentation))
      (ConjClasses.mk g)
    simp only [characterClass_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hN,
      CharSource.character_toRepresentation] at h
    exact h
  -- the coefficients of the virtual characters
  let A (j : Fin m) (c : Fin (Nat.card (ConjClasses G))) : ℤ := ∑ t, a j t * N t c
  have hψ (j : Fin m) (g : G) :
      virtualCharacter src a j g = ∑ c, (A j c : ℂ) * (ρ c).toRepresentation.character g := by
    simp only [virtualCharacter, hexp, A, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => by ring
  -- orthogonality of the irreducible characters as sums over the group
  have hfam (c d : Fin (Nat.card (ConjClasses G))) : ∑ g : G, (ρ c).toRepresentation.character g *
      star ((ρ d).toRepresentation.character g) = if c = d then (Fintype.card G : ℂ) else 0 := by
    have h := classInnerProduct_family hρ c d
    simp only [classInnerProduct, characterClass_mk, hNG] at h
    split_ifs at h ⊢ with hcd
    · field_simp at h
      linear_combination h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd (inv_eq_zero.mp h) hG
      · exact h
  have hpt (i j : Fin m) (g : G) : virtualCharacter src a i g * star (virtualCharacter src a j g) =
      ∑ c, ∑ d, ((A i c : ℂ) * A j d) * ((ρ c).toRepresentation.character g *
        star ((ρ d).toRepresentation.character g)) := by
    rw [hψ, hψ, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [star_mul', star_intCast]
    ring
  have hgram (i j : Fin m) : ∑ g : G, virtualCharacter src a i g * star (virtualCharacter src a j g) =
      (Fintype.card G : ℂ) * ∑ c, (A i c : ℂ) * A j c := by
    simp only [hpt]
    rw [Finset.sum_comm]
    calc ∑ c, ∑ g : G, ∑ d, ((A i c : ℂ) * A j d) * ((ρ c).toRepresentation.character g *
          star ((ρ d).toRepresentation.character g))
        = ∑ c, ∑ d, ((A i c : ℂ) * A j d) * ∑ g : G, (ρ c).toRepresentation.character g *
            star ((ρ d).toRepresentation.character g) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
      _ = (Fintype.card G : ℂ) * ∑ c, (A i c : ℂ) * A j c := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          simp only [hfam, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          ring
  have hA (i j : Fin m) : ∑ c, A i c * A j c = if i = j then 1 else 0 := by
    have h := (hgram i j).symm.trans (horth i j)
    apply Int.cast_injective (α := ℂ)
    push_cast
    split_ifs at h ⊢
    · exact mul_left_cancel₀ hG (h.trans (mul_one _).symm)
    · exact (mul_eq_zero.mp h).resolve_left hG
  -- each row has a single entry, at the column `col j`
  have hrow (j : Fin m) := exists_unique_of_sum_sq_eq_one (A j) (by
    simpa [sq] using hA j j)
  choose col hcol1 hcol0 using hrow
  have hδpos (c : Fin (Nat.card (ConjClasses G))) : 0 < δ c := MatrixRep.pos_of_isSimpleModule (hρ.irreducible c)
  have hdegA (j : Fin m) : (d j : ℤ) = A j (col j) * δ (col j) := by
    have h := hdeg j
    rw [hψ] at h
    simp only [MatrixRep.character_one] at h
    rw [Finset.sum_eq_single (col j) (fun c _ hc => by rw [hcol0 j c hc]; simp)
      (by simp)] at h
    exact_mod_cast h.symm
  have hone (j : Fin m) : A j (col j) = 1 := by
    have h1 := hcol1 j
    have h2 := hdegA j
    have hd : 0 < (δ (col j) : ℤ) := by exact_mod_cast hδpos (col j)
    have hdj : (0 : ℤ) ≤ d j := Int.natCast_nonneg _
    have hfac : (A j (col j) - 1) * (A j (col j) + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · have hm : A j (col j) = -1 := by linarith
      rw [hm] at h2
      nlinarith
  have hdcol (j : Fin m) : d j = δ (col j) := by
    have := hdegA j
    rw [hone, one_mul] at this
    exact_mod_cast this
  have hinj : Function.Injective col := by
    intro i j hij
    by_contra hne
    have h := hA i j
    rw [ite_eq_right hne, Finset.sum_eq_single (col i) (fun c _ hc => by rw [hcol0 i c hc, zero_mul])
      (by simp), hone, hij, hone] at h
    exact one_ne_zero h
  have hsurj : Function.Surjective col := by
    intro c
    by_contra hc
    push Not at hc
    have h1 : ∑ j, d j ^ 2 = ∑ c' ∈ Finset.univ.image col, δ c' ^ 2 := by
      rw [Finset.sum_image fun a _ b _ h => hinj h]
      exact Finset.sum_congr rfl fun j _ => by rw [hdcol]
    have h2 : ∑ c' ∈ Finset.univ.image col, δ c' ^ 2 < ∑ c', δ c' ^ 2 :=
      Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ c)
        (by simpa using hc) (pow_pos (hδpos c) 2) fun _ _ _ => Nat.zero_le _
    have h3 := sum_degree_sq δ ρ hρ
    omega
  have hcard : m = Nat.card (ConjClasses G) := by
    simpa using Fintype.card_of_bijective ⟨hinj, hsurj⟩
  -- the reindexed family is complete
  have hI (j : Fin m) : IsSimpleModule (MonoidAlgebra ℂ G) (ρ (col j)).toRepresentation.asModule :=
    hρ.irreducible (col j)
  have hE : ∀ ⦃i j : Fin m⦄, i ≠ j → IsEmpty ((ρ (col i)).toRepresentation.asModule ≃ₗ[MonoidAlgebra ℂ G]
      (ρ (col j)).toRepresentation.asModule) := fun i j hij => hρ.inequivalent (hinj.ne hij)
  have hc := CharacterData.of_isCompleteMatrixFamily
    (isCompleteMatrixFamily_of_card (d := fun j => δ (col j)) (ρ := fun j => ρ (col j)) hI hE hcard)
  have hD : Multiset.map (fun j => δ (col j)) Finset.univ.val = Multiset.map d Finset.univ.val :=
    Multiset.map_congr rfl fun j _ => (hdcol j).symm
  rwa [hD] at hc

/-- Let `G` be a finite group with class representatives `r_c` such that every class function
satisfies `∑_{g ∈ G} f(g) = ∑_c n_c f(r_c)`, with `r_{c_0} = 1`. Let sources `ρ_t` have the
characters `χ_t(r_c) = ι(v_{tc})` for a ring `R` with an embedding `ι : R → ℂ` into the real
numbers, and let `V_{jc} = ∑_t a_{jt} v_{tc}` satisfy the orthogonality relations
`∑_c n_c V_{ic} V_{jc} = |G| δ_{ij}`, with natural numbers `d_j = V_{j c_0}` and `∑ d_j² = |G|`. Then
`G` has `m` conjugacy classes and character degrees `d_1, …, d_m`, and the rows `V_j` are its
irreducible characters at the class representatives. -/
theorem CharacterData.of_table {R : Type*} [CommRing R] (ι : R →+* ℂ)
    (hreal : ∀ x, star (ι x) = ι x) (src : Fin T → CharSource G) {k : ℕ} (rep : Fin k → G)
    (n : Fin k → ℕ)
    (hclass : ∀ f : G → ℂ, (∀ g x, f (x * g * x⁻¹) = f g) → ∑ g, f g = ∑ c, (n c : ℂ) * f (rep c))
    (val : Fin T → Fin k → R) (hval : ∀ t c, (src t).character (rep c) = ι (val t c))
    (a : Fin m → Fin T → ℤ) (V : Fin m → Fin k → R)
    (hV : ∀ j c, V j c = ∑ t, (a j t : R) * val t c)
    (hgram : ∀ i j, ∑ c, (n c : R) * (V i c * V j c) =
      if i = j then (Fintype.card G : R) else 0)
    (c0 : Fin k) (hc0 : rep c0 = 1) (d : Fin m → ℕ) (hdeg : ∀ j, V j c0 = d j)
    (hsum : ∑ j, d j ^ 2 = Fintype.card G) :
    CharacterData G m (Multiset.map d Finset.univ.val) := by
  have hψ (j : Fin m) (c : Fin k) : virtualCharacter src a j (rep c) = ι (V j c) := by
    simp only [virtualCharacter, hval, hV, map_sum, map_mul, map_intCast]
  refine CharacterData.of_virtual src a d (fun i j => ?_) (fun j => ?_) hsum
  · rw [hclass _ (fun g x => by simp only [virtualCharacter, CharSource.character_conj])]
    simp only [hψ, hreal]
    have h := congrArg ι (hgram i j)
    simp only [map_sum, map_mul, map_natCast] at h
    rw [h]
    split_ifs <;> simp
  · rw [← hc0, hψ, hdeg, map_natCast]

end OpenTanuki.RepresentationTheory
