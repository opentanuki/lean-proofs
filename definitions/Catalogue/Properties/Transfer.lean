import Catalogue.Properties.Lemmas
import Mathlib.Algebra.Field.Equiv
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-! The transfer of the properties of `Catalogue.Properties.Basic` along embeddings and
isomorphisms, so that a property of one algebra follows from the same property of an algebra
that contains it or is isomorphic to it, such as a type of Mathlib, and so that a property fails
for an algebra that contains a subalgebra for which it fails.

* A product of `n` elements of `S` maps to a product of `n` elements of `f(S)` under a map with
  `f(xy) = f(x) f(y)` (`IsProductOf.map`).
* Flexibility, the Jordan property, power-associativity, anticommutativity, the property `lie`,
  and nilpotency pass from `A` to `B` along every injective map `f : B → A` with
  `f(xy) = f(x) f(y)`, which also preserves `0` and sums where the property involves them
  (`IsFlexible.of_injective`, `IsJordan.of_injective`, `IsPowerAssociative.of_injective`,
  `IsAnticommutative.of_injective`, `IsLie.of_injective`, `IsNilpotentAlgebra.of_injective`),
  as commutativity, associativity, and alternativity do by `Catalogue.Properties.Lemmas`. The
  property `unital` passes along every surjective such map (`IsUnital.of_surjective`).
* Every property is invariant under isomorphism: under a multiplicative bijection `A ≃* B` for the
  properties stated with the product alone (`isUnital_congr`, `isCommutative_congr`,
  `isAssociative_congr`, `isAlternative_congr`, `isFlexible_congr`, `isJordan_congr`,
  `isPowerAssociative_congr`, `isAnticommutative_congr`, `isNilpotentAlgebra_congr`,
  `isDivisionAlgebra_congr`, `isField_congr`), under a ring isomorphism `A ≃+* B` for those stated
  for rings (`isLie_congr`, `isSimple_congr`, `isSemisimple_congr`, `isLocal_congr`), under a
  multiplicative linear equivalence over `F` for `frobenius` (`isFrobenius_congr`), and under an
  isomorphism of Lie algebras `L ≃ₗ⁅R⁆ L'` for the Lie properties (`isSimpleLie_congr`,
  `isSemisimpleLie_congr`, `isNilpotentLie_congr`). -/

namespace Catalogue.Properties

variable {A B : Type*}

/-! ### Products of elements -/

/-- A product of `n` elements of `S` is a product of `n` elements of every set containing `S`. -/
theorem IsProductOf.mono [Mul A] {S S' : Set A} (hS : S ⊆ S') {n : ℕ} {y : A}
    (hy : IsProductOf S n y) : IsProductOf S' n y := by
  induction hy with
  | single hy => exact .single (hS hy)
  | mul _ _ ihy ihz => exact .mul ihy ihz

/-- A product of `n` elements of `S` maps to a product of `n` elements of `f(S)` under a map `f`
with `f(xy) = f(x) f(y)`. -/
theorem IsProductOf.map [Mul A] [Mul B] {f : A → B} (hmul : ∀ x y, f (x * y) = f x * f y)
    {S : Set A} {n : ℕ} {y : A} (hy : IsProductOf S n y) : IsProductOf (f '' S) n (f y) := by
  induction hy with
  | single hy => exact .single (Set.mem_image_of_mem f hy)
  | mul _ _ ihy ihz => rw [hmul]; exact .mul ihy ihz

/-! ### Subalgebras -/

/-- Flexibility passes along an injective multiplicative map `f : B → A`. -/
theorem IsFlexible.of_injective [Mul A] [Mul B] {f : B → A} (hf : Function.Injective f)
    (hmul : ∀ x y, f (x * y) = f x * f y) (h : IsFlexible A) : IsFlexible B :=
  fun x y => hf (by simp only [hmul, h (f x) (f y)])

/-- The Jordan property passes along an injective multiplicative map `f : B → A`. -/
theorem IsJordan.of_injective [Mul A] [Mul B] {f : B → A} (hf : Function.Injective f)
    (hmul : ∀ x y, f (x * y) = f x * f y) (h : IsJordan A) : IsJordan B :=
  ⟨fun x y => hf (by simp only [hmul, h.1 (f x) (f y)]),
    fun x y => hf (by simp only [hmul, h.2 (f x) (f y)])⟩

/-- Power-associativity passes along an injective multiplicative map `f : B → A`. -/
theorem IsPowerAssociative.of_injective [Mul A] [Mul B] {f : B → A} (hf : Function.Injective f)
    (hmul : ∀ x y, f (x * y) = f x * f y) (h : IsPowerAssociative A) : IsPowerAssociative B := by
  intro x n y z hy hz
  have hy' := hy.map hmul
  have hz' := hz.map hmul
  rw [Set.image_singleton] at hy' hz'
  exact hf (h (f x) n (f y) (f z) hy' hz')

/-- Anticommutativity passes along an injective multiplicative map `f : B → A` with `f(0) = 0`. -/
theorem IsAnticommutative.of_injective [Mul A] [Zero A] [Mul B] [Zero B] {f : B → A}
    (hf : Function.Injective f) (hmul : ∀ x y, f (x * y) = f x * f y) (h0 : f 0 = 0)
    (h : IsAnticommutative A) : IsAnticommutative B :=
  fun x => hf (by rw [hmul, h (f x), h0])

/-- The property `lie` passes along an injective map `f : B → A` with `f(xy) = f(x) f(y)`,
`f(x + y) = f(x) + f(y)`, and `f(0) = 0`. -/
theorem IsLie.of_injective [Mul A] [Add A] [Zero A] [Mul B] [Add B] [Zero B] {f : B → A}
    (hf : Function.Injective f) (hmul : ∀ x y, f (x * y) = f x * f y)
    (hadd : ∀ x y, f (x + y) = f x + f y) (h0 : f 0 = 0) (h : IsLie A) : IsLie B :=
  ⟨fun x => hf (by rw [hmul, h.1 (f x), h0]),
    fun x y z => hf (by simp only [hadd, hmul, h.2 (f x) (f y) (f z), h0])⟩

/-- Nilpotency passes along an injective multiplicative map `f : B → A` with `f(0) = 0`. -/
theorem IsNilpotentAlgebra.of_injective [Mul A] [Zero A] [Mul B] [Zero B] {f : B → A}
    (hf : Function.Injective f) (hmul : ∀ x y, f (x * y) = f x * f y) (h0 : f 0 = 0)
    (h : IsNilpotentAlgebra A) : IsNilpotentAlgebra B := by
  obtain ⟨n, hn, hzero⟩ := h
  exact ⟨n, hn, fun y hy => hf (by
    rw [hzero (f y) ((hy.map hmul).mono (Set.subset_univ _)), h0])⟩

/-- The property `unital` passes along a surjective multiplicative map `f : A → B`. -/
theorem IsUnital.of_surjective [Mul A] [Mul B] {f : A → B} (hf : Function.Surjective f)
    (hmul : ∀ x y, f (x * y) = f x * f y) (h : IsUnital A) : IsUnital B := by
  obtain ⟨u, hu⟩ := h.isUnital
  refine ⟨⟨f u, fun y => ?_⟩⟩
  obtain ⟨x, rfl⟩ := hf y
  rw [← hmul, ← hmul, (hu x).1, (hu x).2]
  exact ⟨rfl, rfl⟩

/-! ### Isomorphisms of algebras -/

/-- The property `unital` is invariant under a multiplicative bijection. -/
theorem isUnital_congr [Mul A] [Mul B] (e : A ≃* B) : IsUnital A ↔ IsUnital B :=
  ⟨IsUnital.of_surjective e.surjective (map_mul e),
    IsUnital.of_surjective e.symm.surjective (map_mul e.symm)⟩

/-- Commutativity is invariant under a multiplicative bijection. -/
theorem isCommutative_congr [Mul A] [Mul B] (e : A ≃* B) : IsCommutative A ↔ IsCommutative B :=
  ⟨IsCommutative.of_injective e.symm.injective (map_mul e.symm),
    IsCommutative.of_injective e.injective (map_mul e)⟩

/-- Associativity is invariant under a multiplicative bijection. -/
theorem isAssociative_congr [Mul A] [Mul B] (e : A ≃* B) : IsAssociative A ↔ IsAssociative B :=
  ⟨IsAssociative.of_injective e.symm.injective (map_mul e.symm),
    IsAssociative.of_injective e.injective (map_mul e)⟩

/-- Alternativity is invariant under a multiplicative bijection. -/
theorem isAlternative_congr [Mul A] [Mul B] (e : A ≃* B) : IsAlternative A ↔ IsAlternative B :=
  ⟨IsAlternative.of_injective e.symm.injective (map_mul e.symm),
    IsAlternative.of_injective e.injective (map_mul e)⟩

/-- Flexibility is invariant under a multiplicative bijection. -/
theorem isFlexible_congr [Mul A] [Mul B] (e : A ≃* B) : IsFlexible A ↔ IsFlexible B :=
  ⟨IsFlexible.of_injective e.symm.injective (map_mul e.symm),
    IsFlexible.of_injective e.injective (map_mul e)⟩

/-- The Jordan property is invariant under a multiplicative bijection. -/
theorem isJordan_congr [Mul A] [Mul B] (e : A ≃* B) : IsJordan A ↔ IsJordan B :=
  ⟨IsJordan.of_injective e.symm.injective (map_mul e.symm),
    IsJordan.of_injective e.injective (map_mul e)⟩

/-- Power-associativity is invariant under a multiplicative bijection. -/
theorem isPowerAssociative_congr [Mul A] [Mul B] (e : A ≃* B) :
    IsPowerAssociative A ↔ IsPowerAssociative B :=
  ⟨IsPowerAssociative.of_injective e.symm.injective (map_mul e.symm),
    IsPowerAssociative.of_injective e.injective (map_mul e)⟩

/-- Anticommutativity is invariant under a multiplicative bijection. -/
theorem isAnticommutative_congr [MulZeroClass A] [MulZeroClass B] (e : A ≃* B) :
    IsAnticommutative A ↔ IsAnticommutative B :=
  ⟨IsAnticommutative.of_injective e.symm.injective (map_mul e.symm) (map_zero e.symm),
    IsAnticommutative.of_injective e.injective (map_mul e) (map_zero e)⟩

/-- Nilpotency is invariant under a multiplicative bijection. -/
theorem isNilpotentAlgebra_congr [MulZeroClass A] [MulZeroClass B] (e : A ≃* B) :
    IsNilpotentAlgebra A ↔ IsNilpotentAlgebra B :=
  ⟨IsNilpotentAlgebra.of_injective e.symm.injective (map_mul e.symm) (map_zero e.symm),
    IsNilpotentAlgebra.of_injective e.injective (map_mul e) (map_zero e)⟩

/-- A division algebra stays one under a multiplicative bijection. -/
private theorem IsDivisionAlgebra.of_mulEquiv [MulZeroClass A] [MulZeroClass B] (e : A ≃* B)
    (h : IsDivisionAlgebra A) : IsDivisionAlgebra B := by
  obtain ⟨hnt, hdiv⟩ := h
  refine ⟨e.symm.toEquiv.nontrivial, fun b hb => ?_⟩
  have ha : e.symm b ≠ 0 := fun h0 => hb (by rw [← e.apply_symm_apply b, h0, map_zero])
  obtain ⟨hl, hr⟩ := hdiv (e.symm b) ha
  have hl' : (fun y => b * y) = e ∘ (fun x => e.symm b * x) ∘ e.symm :=
    funext fun y => by simp only [Function.comp, map_mul, MulEquiv.apply_symm_apply]
  have hr' : (fun y => y * b) = e ∘ (fun x => x * e.symm b) ∘ e.symm :=
    funext fun y => by simp only [Function.comp, map_mul, MulEquiv.apply_symm_apply]
  rw [hl', hr']
  exact ⟨e.bijective.comp (hl.comp e.symm.bijective), e.bijective.comp (hr.comp e.symm.bijective)⟩

/-- The property `division-algebra` is invariant under a multiplicative bijection. -/
theorem isDivisionAlgebra_congr [MulZeroClass A] [MulZeroClass B] (e : A ≃* B) :
    IsDivisionAlgebra A ↔ IsDivisionAlgebra B :=
  ⟨IsDivisionAlgebra.of_mulEquiv e, IsDivisionAlgebra.of_mulEquiv e.symm⟩

/-- The property `field` is invariant under a multiplicative bijection. -/
theorem isField_congr [Semiring A] [Semiring B] (e : A ≃* B) : IsField A ↔ IsField B :=
  e.isField_congr

/-- The property `lie` is invariant under a ring isomorphism. -/
theorem isLie_congr [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B] (e : A ≃+* B) :
    IsLie A ↔ IsLie B :=
  ⟨IsLie.of_injective e.symm.injective (map_mul e.symm) (map_add e.symm) (map_zero e.symm),
    IsLie.of_injective e.injective (map_mul e) (map_add e) (map_zero e)⟩

/-- The two-sided ideals of isomorphic rings correspond by taking preimages. -/
private def twoSidedIdealOrderIso [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]
    (e : A ≃+* B) : TwoSidedIdeal B ≃o TwoSidedIdeal A where
  toFun I := TwoSidedIdeal.comap e I
  invFun I := TwoSidedIdeal.comap e.symm I
  left_inv I := by
    ext x
    simp only [TwoSidedIdeal.mem_comap, RingEquiv.apply_symm_apply]
  right_inv I := by
    ext x
    simp only [TwoSidedIdeal.mem_comap, RingEquiv.symm_apply_apply]
  map_rel_iff' {I J} := by
    simp only [Equiv.coe_fn_mk, TwoSidedIdeal.le_iff]
    constructor
    · intro h x hx
      have hx' : e.symm x ∈ TwoSidedIdeal.comap e I := by
        rw [TwoSidedIdeal.mem_comap, RingEquiv.apply_symm_apply]
        exact hx
      have := h hx'
      rwa [SetLike.mem_coe, TwoSidedIdeal.mem_comap, RingEquiv.apply_symm_apply] at this
    · intro h x hx
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap] at hx ⊢
      exact h hx

/-- The property `simple` of associative and Jordan algebras is invariant under a ring
isomorphism. -/
theorem isSimple_congr [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B] (e : A ≃+* B) :
    IsSimple A ↔ IsSimple B := by
  unfold IsSimple
  rw [isSimpleRing_iff, isSimpleRing_iff]
  exact (twoSidedIdealOrderIso e).isSimpleOrder_iff.symm

/-- The property `semisimple` of associative algebras is invariant under a ring isomorphism. -/
theorem isSemisimple_congr [Ring A] [Ring B] (e : A ≃+* B) : IsSemisimple A ↔ IsSemisimple B :=
  e.isSemisimpleRing_iff

/-- The property `local` is invariant under a ring isomorphism. -/
theorem isLocal_congr [Semiring A] [Semiring B] (e : A ≃+* B) : IsLocal A ↔ IsLocal B :=
  ⟨fun h => @RingEquiv.isLocalRing _ _ _ h _ e, fun h => @RingEquiv.isLocalRing _ _ _ h _ e.symm⟩

/-- The property `frobenius` passes along a linear equivalence `e : A ≃ₗ[F] B` whose inverse is
multiplicative. -/
private theorem IsFrobenius.of_linearEquiv {F : Type*} [Field F] [Mul A] [AddCommGroup A]
    [Module F A] [Mul B] [AddCommGroup B] [Module F B] (e : A ≃ₗ[F] B)
    (hmul : ∀ x y, e.symm (x * y) = e.symm x * e.symm y) (h : IsFrobenius F A) :
    IsFrobenius F B := by
  obtain ⟨hfin, φ, hl, hr⟩ := h
  refine ⟨Module.Finite.equiv e, φ ∘ₗ e.symm.toLinearMap, fun a ha => ?_, fun b hb => ?_⟩
  · refine e.symm.injective ?_
    rw [map_zero]
    refine hl _ fun b => ?_
    have := ha (e b)
    rwa [LinearMap.comp_apply, LinearEquiv.coe_coe, hmul, LinearEquiv.symm_apply_apply] at this
  · refine e.symm.injective ?_
    rw [map_zero]
    refine hr _ fun a => ?_
    have := hb (e a)
    rwa [LinearMap.comp_apply, LinearEquiv.coe_coe, hmul, LinearEquiv.symm_apply_apply] at this

/-- The property `frobenius` over a field `F` is invariant under a linear equivalence over `F`
with `e(xy) = e(x) e(y)`. -/
theorem isFrobenius_congr {F : Type*} [Field F] [Mul A] [AddCommGroup A] [Module F A] [Mul B]
    [AddCommGroup B] [Module F B] (e : A ≃ₗ[F] B) (hmul : ∀ x y, e (x * y) = e x * e y) :
    IsFrobenius F A ↔ IsFrobenius F B := by
  have hmul' : ∀ x y, e.symm (x * y) = e.symm x * e.symm y := fun x y => e.injective (by
    rw [hmul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply])
  exact ⟨IsFrobenius.of_linearEquiv e hmul', IsFrobenius.of_linearEquiv e.symm fun x y => by
    rw [LinearEquiv.symm_symm]
    exact hmul x y⟩

/-! ### Isomorphisms of Lie algebras -/

section Lie

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- A simple Lie algebra stays simple under an isomorphism of Lie algebras. -/
private theorem IsSimpleLie.of_lieEquiv (e : L ≃ₗ⁅R⁆ L') (h : IsSimpleLie R L') :
    IsSimpleLie R L := by
  unfold IsSimpleLie at h ⊢
  refine ⟨fun I => ?_, fun hab => h.non_abelian (Function.Surjective.isLieAbelian
    (f := e.toLieHom) e.surjective hab)⟩
  have hmem : ∀ x : L, e x ∈ LieIdeal.comap e.symm.toLieHom I ↔ x ∈ I := fun x => by
    rw [LieIdeal.mem_comap, LieEquiv.coe_toLieHom, LieEquiv.symm_apply_apply]
  rcases h.eq_bot_or_eq_top (LieIdeal.comap e.symm.toLieHom I) with h0 | h1
  · left
    rw [LieSubmodule.eq_bot_iff] at h0 ⊢
    intro x hx
    exact e.injective ((h0 _ ((hmem x).2 hx)).trans (map_zero e).symm)
  · right
    rw [eq_top_iff]
    intro x _
    exact (hmem x).1 (by rw [h1]; exact LieSubmodule.mem_top _)

/-- The property `simple` of Lie algebras is invariant under an isomorphism of Lie algebras. -/
theorem isSimpleLie_congr (e : L ≃ₗ⁅R⁆ L') : IsSimpleLie R L ↔ IsSimpleLie R L' :=
  ⟨IsSimpleLie.of_lieEquiv e.symm, IsSimpleLie.of_lieEquiv e⟩

/-- A Lie algebra with trivial radical keeps it under an isomorphism of Lie algebras. -/
private theorem IsSemisimpleLie.of_lieEquiv (e : L ≃ₗ⁅R⁆ L') (h : IsSemisimpleLie R L') :
    IsSemisimpleLie R L := by
  unfold IsSemisimpleLie at h ⊢
  rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals] at h ⊢
  intro I hI
  have hmem : ∀ x : L', x ∈ LieIdeal.comap e.symm.toLieHom I ↔ e.symm x ∈ I := fun x => by
    rw [LieIdeal.mem_comap, LieEquiv.coe_toLieHom]
  -- the preimage of `I` under `e⁻¹` is an abelian ideal of `L'`, hence zero
  have hJ : LieIdeal.comap e.symm.toLieHom I = ⊥ := by
    refine h _ ⟨fun x y => ?_⟩
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    have hxy := hI.trivial ⟨e.symm x, (hmem x).1 hx⟩ ⟨e.symm y, (hmem y).1 hy⟩
    apply Subtype.ext
    have hval := congrArg Subtype.val hxy
    simp only [LieIdeal.coe_bracket_of_module, LieSubmodule.coe_bracket,
      ZeroMemClass.coe_zero] at hval ⊢
    rw [← LieEquiv.map_lie] at hval
    exact e.symm.injective (hval.trans (map_zero e.symm).symm)
  rw [LieSubmodule.eq_bot_iff] at hJ ⊢
  intro x hx
  have hex : e x ∈ LieIdeal.comap e.symm.toLieHom I := by
    rw [hmem, LieEquiv.symm_apply_apply]
    exact hx
  exact e.injective ((hJ _ hex).trans (map_zero e).symm)

/-- The property `semisimple` of Lie algebras is invariant under an isomorphism of Lie
algebras. -/
theorem isSemisimpleLie_congr (e : L ≃ₗ⁅R⁆ L') : IsSemisimpleLie R L ↔ IsSemisimpleLie R L' :=
  ⟨IsSemisimpleLie.of_lieEquiv e.symm, IsSemisimpleLie.of_lieEquiv e⟩

/-- The property `nilpotent` of Lie algebras is invariant under an isomorphism of Lie algebras. -/
theorem isNilpotentLie_congr (e : L ≃ₗ⁅R⁆ L') : IsNilpotentLie L ↔ IsNilpotentLie L' :=
  e.nilpotent_iff_equiv_nilpotent

end Lie

end Catalogue.Properties
