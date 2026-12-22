import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.Nilpotent.Basic

/-! Maximal two-sided ideals of a finite product of simple rings correspond to its
factors. Quotienting a ring by a nilpotent two-sided ideal preserves these ideals. -/

namespace OpenTanuki

/-- A maximal proper two-sided ideal of a ring. -/
abbrev MaximalTwoSidedIdeal (A : Type*) [Ring A] := {I : TwoSidedIdeal A // IsCoatom I}

private theorem asIdeal_le_asIdeal {A : Type*} [Ring A] {I J : TwoSidedIdeal A} :
    I.asIdeal ≤ J.asIdeal ↔ I ≤ J := by simp [IsConcreteLE.le_iff]

private theorem asIdeal_injective (A : Type*) [Ring A] :
    Function.Injective (TwoSidedIdeal.asIdeal (R := A)) :=
  fun _ _ h => le_antisymm (asIdeal_le_asIdeal.mp h.le) (asIdeal_le_asIdeal.mp h.ge)

private def twoSidedIdealPiOrderIso {ι : Type*} [Finite ι] (A : ι → Type*) [∀ i, Ring (A i)] :
    TwoSidedIdeal (∀ i, A i) ≃o ∀ i, TwoSidedIdeal (A i) := by
  let e := Ideal.piOrderIso (R := A)
  let f (I : TwoSidedIdeal (∀ i, A i)) (i : ι) : TwoSidedIdeal (A i) := by
    have : RingHomSurjective (Pi.evalRingHom A i) := ⟨Function.surjective_eval i⟩
    exact (I.asIdeal.map (Pi.evalRingHom A i)).toTwoSided
  let g (J : ∀ i, TwoSidedIdeal (A i)) : TwoSidedIdeal (∀ i, A i) :=
    (Ideal.pi fun i => (J i).asIdeal).toTwoSided
  have hf (I : TwoSidedIdeal (∀ i, A i)) : (fun i => (f I i).asIdeal) = e I.asIdeal := by
    funext i
    exact Ideal.asIdeal_toTwoSided _
  have hg (J : ∀ i, TwoSidedIdeal (A i)) : (g J).asIdeal = e.symm (fun i => (J i).asIdeal) :=
    Ideal.asIdeal_toTwoSided _
  refine ⟨⟨f, g, fun I => asIdeal_injective _ (by rw [hg, hf, e.symm_apply_apply]), ?_⟩, ?_⟩
  · intro J
    apply funext
    intro i
    apply asIdeal_injective _
    have he : (fun j => (f (g J) j).asIdeal) = fun j => (J j).asIdeal := by
      rw [hf, hg, e.apply_symm_apply]
    exact congrFun he i
  · intro I J
    change (∀ i, f I i ≤ f J i) ↔ I ≤ J
    simp only [← @asIdeal_le_asIdeal (∀ i, A i) _ I J]
    have he : (∀ i, (f I i).asIdeal ≤ (f J i).asIdeal) ↔ I.asIdeal ≤ J.asIdeal := by
      change (fun i => (f I i).asIdeal) ≤ (fun i => (f J i).asIdeal) ↔ _
      rw [hf, hf, e.le_iff_le]
    simpa only [asIdeal_le_asIdeal] using he

private theorem isCoatom_bot_of_simple (A : Type*) [Ring A] [IsSimpleRing A] :
    IsCoatom (⊥ : TwoSidedIdeal A) := isSimpleOrder_iff_isCoatom_bot.mp inferInstance

private theorem eq_bot_of_isCoatom_simple {A : Type*} [Ring A] [IsSimpleRing A]
    {I : TwoSidedIdeal A} (hI : IsCoatom I) : I = ⊥ :=
  (IsSimpleOrder.eq_bot_or_eq_top I).resolve_right hI.ne_top

/-- A simple ring has exactly one maximal two-sided ideal. -/
theorem natCard_maximalTwoSidedIdeal_simple (A : Type*) [Ring A] [IsSimpleRing A] :
    Nat.card (MaximalTwoSidedIdeal A) = 1 := by
  let _ : Unique (MaximalTwoSidedIdeal A) :=
    ⟨⟨⟨⊥, isCoatom_bot_of_simple A⟩⟩, fun I => Subtype.ext (eq_bot_of_isCoatom_simple I.2)⟩
  exact Nat.card_unique

/-- Each simple factor of a finite product gives one maximal two-sided ideal. -/
noncomputable def maximalTwoSidedIdealPiEquiv {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, Ring (A i)] [∀ i, IsSimpleRing (A i)] : ι ≃ MaximalTwoSidedIdeal (∀ i, A i) := by
  classical
  let e := twoSidedIdealPiOrderIso A
  let p (i : ι) : ∀ j, TwoSidedIdeal (A j) := Function.update ⊤ i ⊥
  have hp (i : ι) : IsCoatom (p i) := by
    refine ⟨fun h => ?_, fun q hq => ?_⟩
    · have he := congrFun h i
      simp [p] at he
    · have htop (j : ι) (hj : j ≠ i) : q j = ⊤ :=
        top_unique (by simpa only [p, Function.update_of_ne hj, Pi.top_apply] using hq.le j)
      rcases IsSimpleOrder.eq_bot_or_eq_top (q i) with hbot | hi
      · exfalso
        apply hq.ne
        funext j
        by_cases he : j = i
        · subst j; simp [p, hbot]
        · simp [p, he, htop j he]
      · funext j
        by_cases he : j = i
        · subst j; exact hi
        · exact htop j he
  let f (i : ι) : MaximalTwoSidedIdeal (∀ i, A i) :=
    ⟨e.symm (p i), (e.symm.isCoatom_iff _).mpr (hp i)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j h
    by_contra hne
    have he : p i = p j := e.symm.injective (congrArg Subtype.val h)
    have hc := congrFun he i
    simp [p, hne] at hc
  · intro I
    have hi : IsCoatom (e I) := (e.isCoatom_iff _).mpr I.2
    obtain ⟨i, hi'⟩ : ∃ i, (e I) i ≠ ⊤ := by
      by_contra! h
      exact hi.ne_top (funext h)
    have hbot : (e I) i = ⊥ := (IsSimpleOrder.eq_bot_or_eq_top _).resolve_right hi'
    have hle : e I ≤ p i := by
      intro j
      by_cases he : j = i
      · subst j; simp [p, hbot]
      · simp [p, he]
    refine ⟨i, Subtype.ext ?_⟩
    change e.symm (p i) = (I : TwoSidedIdeal (∀ i, A i))
    apply e.injective
    rw [e.apply_symm_apply]
    exact (hi.le_iff.mp hle).resolve_left (hp i).ne_top

private def twoSidedIdealQuotientOrderIso {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided] :
    TwoSidedIdeal (A ⧸ I) ≃o Set.Ici I.toTwoSided := by
  let q := Ideal.Quotient.mk I
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have : RingHomSurjective q := ⟨hq⟩
  have hker : Ideal.comap q ⊥ = I := Ideal.mk_ker
  have hcomap (J : TwoSidedIdeal (A ⧸ I)) : (J.comap q).asIdeal = J.asIdeal.comap q := by
    ext x
    simp only [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap, Ideal.mem_comap]
  let f (J : TwoSidedIdeal (A ⧸ I)) : Set.Ici I.toTwoSided := ⟨J.comap q, by
    apply asIdeal_le_asIdeal.mp
    rw [hcomap, Ideal.asIdeal_toTwoSided]
    exact hker.symm.le.trans (Ideal.comap_mono bot_le)⟩
  let g (J : Set.Ici I.toTwoSided) : TwoSidedIdeal (A ⧸ I) := (J.1.asIdeal.map q).toTwoSided
  refine ⟨⟨f, g, ?_, ?_⟩, ?_⟩
  · intro J
    apply asIdeal_injective _
    change ((J.comap q).asIdeal.map q).toTwoSided.asIdeal = J.asIdeal
    rw [Ideal.asIdeal_toTwoSided, hcomap, Ideal.map_comap_of_surjective q hq]
  · intro J
    apply Subtype.ext
    apply asIdeal_injective _
    change ((g J).comap q).asIdeal = J.1.asIdeal
    rw [hcomap, show (g J).asIdeal = J.1.asIdeal.map q from Ideal.asIdeal_toTwoSided _,
      Ideal.comap_map_of_surjective q hq, hker, sup_of_le_left]
    simpa only [Ideal.asIdeal_toTwoSided] using asIdeal_le_asIdeal.mpr J.2
  · intro J K
    change J.comap q ≤ K.comap q ↔ J ≤ K
    rw [← asIdeal_le_asIdeal, hcomap, hcomap, Ideal.comap_le_comap_iff_of_surjective q hq]
    exact asIdeal_le_asIdeal

private theorem nilpotent_le_coatom {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided]
    (hI : IsNilpotent I) (J : TwoSidedIdeal A) (hJ : IsCoatom J) : I.toTwoSided ≤ J := by
  by_contra h
  have hlt : J < J ⊔ I.toTwoSided := lt_of_le_not_ge le_sup_left (fun hle => h (le_sup_right.trans hle))
  have ht := hJ.2 _ hlt
  obtain ⟨y, hy, z, hz, hsum⟩ := TwoSidedIdeal.mem_sup.mp
    (show (1 : A) ∈ J ⊔ I.toTwoSided by rw [ht]; exact TwoSidedIdeal.mem_top _)
  have hn : IsNilpotent z := by
    obtain ⟨n, hn⟩ := hI
    have hm := Ideal.pow_mem_pow (Ideal.mem_toTwoSided.mp hz) n
    rw [hn] at hm
    exact ⟨n, Ideal.mem_bot.mp hm⟩
  have hu : IsUnit y := (eq_sub_of_add_eq hsum).symm ▸ hn.isUnit_one_sub
  obtain ⟨v, hv⟩ := hu
  have h1 : (1 : A) ∈ J := by
    have hm := J.mul_mem_left (↑v⁻¹ : A) y hy
    rwa [← hv, Units.inv_mul] at hm
  exact hJ.ne_top (J.one_mem_iff.mp h1)

/-- Quotient by a nilpotent two-sided ideal preserves the maximal two-sided ideals. -/
noncomputable def maximalTwoSidedIdealQuotientEquiv {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided]
    (hI : IsNilpotent I) : MaximalTwoSidedIdeal (A ⧸ I) ≃ MaximalTwoSidedIdeal A := by
  let e := twoSidedIdealQuotientOrderIso I
  let e' := e.toEquiv.subtypeEquiv (fun J => (e.isCoatom_iff J).symm)
  refine e'.trans ⟨fun J => ⟨J.1, IsCoatom.of_isCoatom_coe_Ici J.2⟩, fun J => ?_, ?_, ?_⟩
  · let J' : Set.Ici I.toTwoSided := ⟨J.1, nilpotent_le_coatom I hI J.1 J.2⟩
    exact ⟨J', J.2.Ici J'.2⟩
  · intro J
    exact Subtype.ext (Subtype.ext rfl)
  · intro J
    rfl

end OpenTanuki
