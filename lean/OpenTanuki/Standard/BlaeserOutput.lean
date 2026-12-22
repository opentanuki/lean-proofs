import OpenTanuki.Bilinear.TermSpan
import OpenTanuki.Standard.ColumnFlagConstruction

/-! Column flags for output spaces that contain all maps into a fixed subspace. -/

namespace OpenTanuki

open Finset Module

variable {F : Type*} [Field F] {X U : Type*}
  [AddCommGroup X] [Module F X] [AddCommGroup U] [Module F U]

/-- The linear maps whose range lies in a specified subspace. -/
def mapsInto (P : Submodule F U) : Submodule F (X →ₗ[F] U) :=
  LinearMap.range (LinearMap.llcomp F X P U P.subtype : (X →ₗ[F] P) →ₗ[F] (X →ₗ[F] U))

theorem mem_mapsInto {P : Submodule F U} {f : X →ₗ[F] U} :
    f ∈ mapsInto P ↔ ∀ v, f v ∈ P := by
  constructor
  · rintro ⟨g, rfl⟩ v
    exact (g v).2
  · intro hf
    exact ⟨f.codRestrict P hf, rfl⟩

variable [Module.Finite F X] [Module.Finite F U]

omit [Module.Finite F U] in
theorem finrank_mapsInto (P : Submodule F U) :
    finrank F (mapsInto (X := X) P) = finrank F P * finrank F X := by
  have hi : Function.Injective (LinearMap.llcomp F X P U P.subtype :
      (X →ₗ[F] P) →ₗ[F] (X →ₗ[F] U)) := by
    intro f g h
    ext v
    exact LinearMap.congr_fun h v
  rw [mapsInto, LinearMap.finrank_range_of_inj hi, Module.finrank_linearMap, mul_comm]

private theorem finrank_inf_sup_le {M : Type*} [AddCommGroup M] [Module F M]
    [Module.Finite F M] {A B S : Submodule F M} (h : Disjoint A S) :
    finrank F ((A ⊔ B) ⊓ S : Submodule F M) ≤ finrank F B := by
  let R := (A ⊔ B) ⊓ S
  have hd : Disjoint A R := h.mono_right inf_le_right
  have h₁ := A.finrank_sup_add_finrank_inf_eq R
  rw [hd.eq_bot, finrank_bot, add_zero] at h₁
  have h₂ := Submodule.finrank_mono (show A ⊔ R ≤ A ⊔ B from sup_le le_sup_left inf_le_left)
  have h₃ := Submodule.finrank_add_le_finrank_add_finrank A B
  change finrank F R ≤ finrank F B
  omega

private theorem sup_inf_ker_le {M N : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] {A B : Submodule F M} {l : M →ₗ[F] N}
    (hA : A ≤ LinearMap.ker l) (hB : Disjoint B (LinearMap.ker l)) :
    (A ⊔ B) ⊓ LinearMap.ker l ≤ A := by
  intro w hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw.1
  have hbw : b ∈ LinearMap.ker l := by
    have hz := LinearMap.mem_ker.mp hw.2
    rwa [map_add, LinearMap.mem_ker.mp (hA ha), zero_add] at hz
  simpa only [(Submodule.disjoint_def.mp hB _ hb hbw), add_zero] using ha

omit [Module.Finite F X] [Module.Finite F U] in
private theorem eval_surjective {v : X} (hv : v ≠ 0) :
    Function.Surjective (LinearMap.applyₗ (R := F) (M₂ := U) v) := by
  intro u
  obtain ⟨f, -, hf⟩ := exists_mapVanishingOn_eval (⊥ : Submodule F X)
    (fun h => hv ((Submodule.mem_bot F).mp h)) u
  exact ⟨f, hf⟩

omit [Module.Finite F X] [Module.Finite F U] in
private theorem mapsInto_map_eval (P : Submodule F U) {v : X} (hv : v ≠ 0) :
    (mapsInto P).map (LinearMap.applyₗ (R := F) v) = P := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    exact mem_mapsInto.mp hf v
  · intro u hu
    obtain ⟨f, hf⟩ := (eval_surjective (F := F) (U := P) hv) ⟨u, hu⟩
    exact Submodule.mem_map.mpr ⟨P.subtype.comp f, ⟨f, rfl⟩, congrArg Subtype.val hf⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ι → X →ₗ[F] U}

omit [Fintype ι] [DecidableEq ι] in
private theorem exists_basis_mod_subspace (I : Finset ι) (S : Submodule F (X →ₗ[F] U))
    (hS : S ≤ termSpan c I) :
    ∃ D : Finset ι, D ⊆ I ∧ Disjoint (termSpan c D) S ∧
      S ⊔ termSpan c D = termSpan c I ∧
      D.card + finrank F S = finrank F (termSpan (F := F) c I) := by
  obtain ⟨D, hDI, hli, hspan⟩ := termSpan.exists_basis_subset (F := F) (S.mkQ ∘ c) I
  have hDJ : Disjoint (termSpan c D) S := by
    simpa only [S.ker_mkQ] using termSpan.disjoint_ker hli
  have heq : S ⊔ termSpan c D = termSpan c I := by
    refine le_antisymm (sup_le hS (termSpan.mono c hDI)) fun w hw => ?_
    have hq : S.mkQ w ∈ (termSpan c D).map S.mkQ := by
      rw [termSpan.map, hspan, ← termSpan.map]
      exact Submodule.mem_map.mpr ⟨w, hw, rfl⟩
    obtain ⟨v, hv, hev⟩ := hq
    have hws : w - v ∈ S := by
      rw [← S.ker_mkQ, LinearMap.mem_ker, map_sub, hev, sub_self]
    exact Submodule.mem_sup.mpr ⟨w - v, hws, v, hv, sub_add_cancel _ _⟩
  have hdim := S.finrank_sup_add_finrank_inf_eq (termSpan (F := F) c D)
  rw [heq, hDJ.symm.eq_bot, finrank_bot, add_zero] at hdim
  have hd := finrank_map_add_finrank_inf_ker (termSpan c D) S.mkQ
  rw [S.ker_mkQ, hDJ.eq_bot, finrank_bot, add_zero, termSpan.map,
    termSpan.finrank_eq_card hli] at hd
  exact ⟨D, hDI, hDJ, heq, by omega⟩

private theorem eval_complement (I : Finset ι) (v : X) (hv : v ≠ 0)
    (htop : termSpan (F := F) c univ = ⊤) {k : ℕ}
    (hk : k + finrank F ((termSpan c I).map (LinearMap.applyₗ (R := F) v)) ≤ finrank F U) :
    ∃ O : Finset ι, O ⊆ univ \ I ∧ O.card = k ∧
    ∀ A ≤ termSpan c I,
      ((A ⊔ termSpan c O) ⊓ LinearMap.ker (LinearMap.applyₗ (R := F) v)) ≤ A := by
  let l : (X →ₗ[F] U) →ₗ[F] U := LinearMap.applyₗ (R := F) v
  let E := (termSpan c I).map l
  let q := E.mkQ.comp l
  have hker : termSpan c I ≤ LinearMap.ker q := fun w hw => by
    change E.mkQ (l w) = 0
    exact LinearMap.mem_ker.mp (E.ker_mkQ.symm ▸ Submodule.mem_map.mpr ⟨w, hw, rfl⟩)
  have hd := E.finrank_quotient_add_finrank
  have hk' : k ≤ finrank F (U ⧸ E) := by change k + finrank F E ≤ _ at hk; omega
  obtain ⟨O, hO, hOc, hli⟩ := termSpan.exists_complement_independent c I q hker htop
    (E.mkQ_surjective.comp (eval_surjective hv)) hk'
  refine ⟨O, hO, hOc, fun A hA => ?_⟩
  have hle : LinearMap.ker l ≤ LinearMap.ker q := by
    intro x hx
    change E.mkQ (l x) = 0
    rw [LinearMap.mem_ker.mp hx, map_zero]
  exact (inf_le_inf_left _ hle).trans
    (sup_inf_ker_le (hA.trans hker) (termSpan.disjoint_ker hli))

omit [Module.Finite F U] [DecidableEq ι] in
private theorem exists_annihilating_column (P : Submodule F U)
    (row : U →ₗ[F] F) (hrow : P ≤ LinearMap.ker row) (D : Finset ι)
    (Q : Submodule F X) (hQ : finrank F Q + D.card < finrank F X) :
    ∃ v, v ∉ Q ∧ ∀ w ∈ mapsInto P ⊔ termSpan c D, row (w v) = 0 := by
  let l : X →ₗ[F] (D → F) := LinearMap.pi fun i : D => row.comp (c i)
  have hd := l.finrank_range_add_finrank_ker
  have hl := Submodule.finrank_le l.range
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hl
  have hnot : ¬ Q ≥ l.ker := fun h => by
    have := Submodule.finrank_mono h
    omega
  obtain ⟨v, hv, hvQ⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  refine ⟨v, hvQ, fun w hw => ?_⟩
  have hwker : w ∈ LinearMap.ker (row.comp (LinearMap.applyₗ (R := F) v)) := by
    have hle : mapsInto P ⊔ termSpan c D ≤ LinearMap.ker (row.comp (LinearMap.applyₗ (R := F) v)) :=
      sup_le (fun w hw => hrow (mem_mapsInto.mp hw v))
        (termSpan.le fun i hi => congrFun (LinearMap.mem_ker.mp hv) ⟨i, hi⟩)
    exact hle hw
  exact LinearMap.mem_ker.mp hwker

private theorem finrank_pair_eval_ge (P : Submodule F U) {W : Submodule F (X →ₗ[F] U)}
    (hP : mapsInto P ≤ W) {v₁ v₂ : X} (hv₂ : v₂ ∉ F ∙ v₁) :
    finrank F (W.map (LinearMap.applyₗ (R := F) v₁)) + finrank F P ≤
      finrank F (W.map ((LinearMap.applyₗ (R := F) v₁).prod (LinearMap.applyₗ (R := F) v₂))) := by
  let l : (X →ₗ[F] U) →ₗ[F] U × U :=
    (LinearMap.applyₗ (R := F) v₁).prod (LinearMap.applyₗ (R := F) v₂)
  let E := W.map l
  let fst : U × U →ₗ[F] U := LinearMap.fst F U U
  let inr : U →ₗ[F] U × U := LinearMap.inr F U U
  have hf : E.map fst = W.map (LinearMap.applyₗ (R := F) v₁) := by
    change (W.map l).map fst = _
    rw [← Submodule.map_comp]
    rfl
  have hin : P.map inr ≤ E ⊓ LinearMap.ker fst := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨w, hw, hwe⟩ := exists_mapVanishingOn_eval (Y := P) (F ∙ v₁) hv₂ ⟨u, hu⟩
    have hw₁ := mem_mapsVanishingOn.mp hw v₁ (Submodule.mem_span_singleton_self _)
    have hval : l (P.subtype.comp w) = inr u := by
      apply Prod.ext
      · exact congrArg Subtype.val hw₁
      · exact congrArg Subtype.val hwe
    exact ⟨Submodule.mem_map.mpr ⟨_, hP ⟨w, rfl⟩, hval⟩, rfl⟩
  have hdim := finrank_map_add_finrank_inf_ker E fst
  have hle := Submodule.finrank_mono hin
  rw [hf] at hdim
  rw [← (P.equivMapOfInjective inr LinearMap.inr_injective).finrank_eq] at hle
  change finrank F (W.map (LinearMap.applyₗ (R := F) v₁)) + finrank F P ≤ finrank F E
  omega

/-- If an output span contains all maps into a proper subspace of dimension at least
two, it has enough independent evaluations to start a column flag at zero. -/
theorem exists_columnFlag_of_mapsInto {n : ℕ} (hn : 3 ≤ n) (hX : finrank F X = n)
    (hU : finrank F U = n) (P : Submodule F U) (hP₂ : 2 ≤ finrank F P)
    (hPn : finrank F P < n) (I : Finset ι) (hS : mapsInto P ≤ termSpan c I)
    (hdefect : finrank F (termSpan (F := F) c I) ≤ finrank F (mapsInto (X := X) P) + n - 2)
    (htop : termSpan (F := F) c univ = ⊤) :
    ∃ s : Finset ι, 2 * n - 2 ≤ s.card ∧ ∃ row : U →ₗ[F] F,
      row ≠ 0 ∧ ColumnFlag row (termSpan c s) ⊥ := by
  classical
  let W₀ := termSpan (F := F) c I
  obtain ⟨D, -, -, hD, hd⟩ := exists_basis_mod_subspace I (mapsInto P) hS
  have hDn : D.card ≤ n - 2 := by omega
  obtain ⟨row₀, hrow₀ne, hrow₀⟩ := exists_nonzero_row P (by rwa [hU])
  obtain ⟨v₁, hv₁, hcol₁⟩ := exists_annihilating_column (c := c) P row₀ hrow₀ D ⊥
    (by rw [finrank_bot, zero_add, hX]; omega)
  have hv₁' : v₁ ≠ 0 := fun h => hv₁ ((Submodule.mem_bot F).mpr h)
  let l₁ : (X →ₗ[F] U) →ₗ[F] U := LinearMap.applyₗ (R := F) v₁
  let E₁ := W₀.map l₁
  let e := finrank F E₁
  have he : e < n := by
    have hle : E₁ ≤ LinearMap.ker row₀ := by
      rintro _ ⟨w, hw, rfl⟩
      exact hcol₁ w (hD.symm ▸ hw)
    have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hrow₀ne
    have h := Submodule.finrank_mono hle
    change e ≤ _ at h
    omega
  let k := n - 1 - e
  obtain ⟨O, hO, hOc, hOker⟩ := eval_complement I v₁ hv₁' htop
    (show k + finrank F E₁ ≤ finrank F U by rw [hU]; dsimp [k]; omega)
  let E := (W₀ ⊔ termSpan c O).map l₁
  have hE : finrank F E ≤ e + O.card := by
    change finrank F ((W₀ ⊔ termSpan c O).map l₁) ≤ e + O.card
    rw [Submodule.map_sup]
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _)
    rw [termSpan.map]
    exact termSpan.finrank_le_card _ _
  obtain ⟨row, hrow, hrowE⟩ := exists_nonzero_row E (by rw [hU]; rw [hOc] at hE; dsimp [k] at hE; omega)
  have hrowP : P ≤ LinearMap.ker row := by
    rw [← mapsInto_map_eval P hv₁']
    exact (Submodule.map_mono (hS.trans le_sup_left)).trans hrowE
  let Q := F ∙ v₁
  have hQ : finrank F Q = 1 := finrank_span_singleton hv₁'
  obtain ⟨v₂, hv₂, hcol₂⟩ := exists_annihilating_column (c := c) P row hrowP D Q (by omega)
  let l₂ : (X →ₗ[F] U) →ₗ[F] U := LinearMap.applyₗ (R := F) v₂
  let pair := l₁.prod l₂
  obtain ⟨J₁, hJ₁I, hJ₁li, hJ₁span⟩ := termSpan.exists_basis_subset (F := F) (l₁ ∘ c) I
  have hJ₁card : J₁.card = e := by
    rw [← termSpan.finrank_eq_card hJ₁li, hJ₁span, ← termSpan.map]
  have hJ₁pair : LinearIndepOn F (pair ∘ c) (J₁ : Set ι) :=
    LinearIndepOn.of_comp (LinearMap.fst F U U) hJ₁li
  obtain ⟨J₂, hJ₁₂, hJ₂I, hJ₂li, hJ₂span⟩ := termSpan.exists_extension hJ₁I hJ₁pair
  have hJ₂card : e + 2 ≤ J₂.card := by
    rw [← termSpan.finrank_eq_card hJ₂li, hJ₂span, ← termSpan.map]
    exact (Nat.add_le_add_left hP₂ e).trans (finrank_pair_eval_ge P hS hv₂)
  have hroom : 2 ≤ (J₂ \ J₁).card := by rw [card_sdiff_of_subset hJ₁₂, hJ₁card]; omega
  obtain ⟨J', hJ', hJ'card⟩ := exists_subset_card_eq hroom
  let J := J₁ ∪ J'
  have hJI : J ⊆ I := union_subset hJ₁I ((hJ'.trans sdiff_subset).trans hJ₂I)
  have hJli : LinearIndepOn F (pair ∘ c) (J : Set ι) :=
    hJ₂li.mono (coe_subset.mpr (union_subset hJ₁₂ (hJ'.trans sdiff_subset)))
  have hJcard : J.card = e + 2 := by
    rw [card_union_of_disjoint (disjoint_left.mpr (fun i hi₁ hi' => (mem_sdiff.mp (hJ' hi')).2 hi₁)),
      hJ₁card, hJ'card]
  have hIcard : 2 * n ≤ I.card := by
    have hs := Submodule.finrank_mono hS
    rw [finrank_mapsInto, hX] at hs
    exact (Nat.mul_le_mul_right n hP₂).trans (hs.trans (termSpan.finrank_le_card _ _))
  obtain ⟨L, hL, hLc⟩ := exists_subset_card_eq (show n - 3 ≤ (I \ J).card by
    rw [card_sdiff_of_subset hJI, hJcard]; omega)
  let s := (J ∪ O) ∪ L
  have hJO : Disjoint J O := disjoint_left.mpr fun i hj ho => (mem_sdiff.mp (hO ho)).2 (hJI hj)
  have hJL : Disjoint (J ∪ O) L := disjoint_left.mpr fun i hi hl => by
    obtain hj | ho := mem_union.mp hi
    · exact (mem_sdiff.mp (hL hl)).2 hj
    · exact (mem_sdiff.mp (hO ho)).2 (sdiff_subset (hL hl))
  have hs : 2 * n - 2 ≤ s.card := by
    rw [card_union_of_disjoint hJL, card_union_of_disjoint hJO, hJcard, hOc, hLc]
    dsimp [k]
    omega
  let W := termSpan (F := F) c s
  let Q' := Q ⊔ F ∙ v₂
  have hW : W = (termSpan c J ⊔ termSpan c O) ⊔ termSpan c L := by simp only [W, s, termSpan.union]
  have hWle : W ≤ W₀ ⊔ termSpan c O := by
    rw [hW]
    exact sup_le (sup_le ((termSpan.mono c hJI).trans le_sup_left) le_sup_right)
      ((termSpan.mono c (hL.trans sdiff_subset)).trans le_sup_left)
  have hWker : W ⊓ LinearMap.ker l₁ ≤ W₀ :=
    (inf_le_inf_right _ hWle).trans (hOker W₀ le_rfl)
  have hdisj : Disjoint (termSpan c J ⊔ termSpan c O) (mapsVanishingOn (Y := U) Q') := by
    rw [Submodule.disjoint_def]
    intro w hw hwQ
    have hw₁ : w v₁ = 0 := mem_mapsVanishingOn.mp hwQ v₁
      ((le_sup_left : Q ≤ Q') (Submodule.mem_span_singleton_self _))
    have hw₂ : w v₂ = 0 := mem_mapsVanishingOn.mp hwQ v₂
      ((le_sup_right : F ∙ v₂ ≤ Q') (Submodule.mem_span_singleton_self _))
    have hwJ := hOker (termSpan c J) (termSpan.mono c hJI) ⟨hw, hw₁⟩
    exact Submodule.disjoint_def.mp (termSpan.disjoint_ker hJli) w hwJ (Prod.ext hw₁ hw₂)
  have hrem : finrank F (W ⊓ mapsVanishingOn Q' : Submodule F (X →ₗ[F] U)) ≤ n - 3 := by
    rw [hW, ← hLc]
    exact (finrank_inf_sup_le hdisj).trans (termSpan.finrank_le_card _ _)
  have hQ' : finrank F Q' = 2 := by rw [finrank_sup_singleton_of_notMem Q hv₂, hQ]
  refine ⟨s, hs, row, hrow, .step ⊥ v₁ hv₁ (fun w hw => ?_) ?_⟩
  · exact LinearMap.mem_ker.mp (hrowE (Submodule.mem_map.mpr ⟨w, hWle hw.1, rfl⟩))
  · rw [bot_sup_eq]
    refine .step Q v₂ hv₂ (fun w hw => hcol₂ w (hD.symm ▸ hWker ⟨hw.1,
      mem_mapsVanishingOn.mp hw.2 v₁ (Submodule.mem_span_singleton_self _)⟩))
      (ColumnFlag.of_small_remaining row W Q' (by omega) (by omega))

omit [Module.Finite F U] in
/-- The maps vanishing on `Q` have dimension `dim (X ⧸ Q) * dim U`. -/
theorem finrank_mapsVanishingOn (Q : Submodule F X) :
    finrank F (mapsVanishingOn (Y := U) Q) = finrank F (X ⧸ Q) * finrank F U := by
  let l : ((X ⧸ Q) →ₗ[F] U) →ₗ[F] (X →ₗ[F] U) := (LinearMap.llcomp F X (X ⧸ Q) U).flip Q.mkQ
  have hl : Function.Injective l := by
    intro f g h
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := Q.mkQ_surjective v
    exact LinearMap.congr_fun h w
  have he : l.range = mapsVanishingOn Q := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      exact mem_mapsVanishingOn.mpr fun x hx => by
        change f (Q.mkQ x) = 0
        rw [show Q.mkQ x = 0 from LinearMap.mem_ker.mp (Q.ker_mkQ.symm ▸ hx), map_zero]
    · intro f hf
      have hker : Q ≤ f.ker := fun x hx => mem_mapsVanishingOn.mp hf x hx
      exact ⟨Q.liftQ f hker, Q.liftQ_mkQ f hker⟩
  rw [← he, LinearMap.finrank_range_of_inj hl, Module.finrank_linearMap]

/-- A nearly spanned space of maps vanishing on a hyperplane also yields a column flag. -/
theorem exists_columnFlag_of_hyperplane {n : ℕ} (hn : 3 ≤ n) (hX : finrank F X = n)
    (hU : finrank F U = n) (H : Submodule F X) (hH : finrank F H + 1 = n)
    (I : Finset ι) (hS : mapsVanishingOn (Y := U) H ≤ termSpan c I)
    (hdefect : finrank F (termSpan (F := F) c I) ≤ n + n - 2)
    (htop : termSpan (F := F) c univ = ⊤) :
    ∃ s : Finset ι, 2 * n - 2 ≤ s.card ∧ ∃ row : U →ₗ[F] F,
      row ≠ 0 ∧ ColumnFlag row (termSpan c s) ⊥ := by
  classical
  let S := mapsVanishingOn (Y := U) H
  let W₀ := termSpan (F := F) c I
  have hSn : finrank F S = n := by
    have h := H.finrank_quotient_add_finrank
    rw [hX] at h
    have hq : finrank F (X ⧸ H) = 1 := by omega
    rw [finrank_mapsVanishingOn, hq, hU, one_mul]
  obtain ⟨D, hDI, hDdisjoint, -, hd⟩ := exists_basis_mod_subspace I S hS
  have hDn : D.card ≤ n - 2 := by rw [hSn] at hd; omega
  have hv : ∃ v ∈ H, v ≠ 0 ∧ (0 < D.card → ∃ w ∈ W₀, w v ≠ 0) := by
    by_cases h : 0 < D.card
    · have hne : ¬ W₀ ≤ S := fun hle => by
        have hm := Submodule.finrank_mono hle
        change D.card + finrank F S = finrank F W₀ at hd
        omega
      obtain ⟨w, hw, hwS⟩ := IsConcreteLE.not_le_iff_exists.mp hne
      change w ∉ mapsVanishingOn H at hwS
      rw [mem_mapsVanishingOn] at hwS
      push Not at hwS
      obtain ⟨v, hvH, hv⟩ := hwS
      exact ⟨v, hvH, fun he => hv (he.symm ▸ map_zero w), fun _ => ⟨w, hw, hv⟩⟩
    · have hpos : 0 < finrank F H := by omega
      obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
      exact ⟨v, v.2, fun he => hv (Subtype.ext he), fun hh => (h hh).elim⟩
  obtain ⟨v, hvH, hv, hvW⟩ := hv
  let l : (X →ₗ[F] U) →ₗ[F] U := LinearMap.applyₗ (R := F) v
  let E₀ := W₀.map l
  let e := finrank F E₀
  have hepos : 0 < D.card → 0 < e := fun h => by
    obtain ⟨w, hw, hwv⟩ := hvW h
    refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨l w, Submodule.mem_map.mpr ⟨w, hw, rfl⟩⟩, ?_⟩
    exact fun he => hwv (congrArg Subtype.val he)
  have hSker : S ≤ l.ker := fun _ hw => mem_mapsVanishingOn.mp hw _ hvH
  have hzerodim := finrank_map_add_finrank_inf_ker W₀ l
  change e + _ = _ at hzerodim
  have he : e ≤ D.card := by
    have hle := Submodule.finrank_mono (show S ≤ W₀ ⊓ l.ker from le_inf hS hSker)
    change D.card + finrank F S = finrank F W₀ at hd
    omega
  let k := n - 1 - D.card
  obtain ⟨O, hO, hOc, hOker⟩ := eval_complement I v hv htop
    (show k + e ≤ finrank F U by rw [hU]; dsimp [k]; omega)
  have hIcard := termSpan.finrank_le_card (F := F) c I
  obtain ⟨L, hL, hLc⟩ := exists_subset_card_eq (show n - 1 ≤ (I \ D).card by
    rw [card_sdiff_of_subset hDI]
    rw [hSn] at hd
    omega)
  let s := (D ∪ O) ∪ L
  have hDO : Disjoint D O := disjoint_left.mpr fun _ hi ho => (mem_sdiff.mp (hO ho)).2 (hDI hi)
  have hDL : Disjoint (D ∪ O) L := disjoint_left.mpr fun i hi hl => by
    obtain hj | ho := mem_union.mp hi
    · exact (mem_sdiff.mp (hL hl)).2 hj
    · exact (mem_sdiff.mp (hO ho)).2 (sdiff_subset (hL hl))
  have hs : 2 * n - 2 ≤ s.card := by
    rw [card_union_of_disjoint hDL, card_union_of_disjoint hDO, hOc, hLc]
    dsimp [k]
    omega
  let W := termSpan (F := F) c s
  let Q := F ∙ v
  let E := W.map l
  let R := W ⊓ mapsVanishingOn (Y := U) Q
  let T := W ⊓ S
  have hQ : Q ≤ H := (Submodule.span_singleton_le_iff_mem _ _).mpr hvH
  have hQdim : finrank F Q = 1 := finrank_span_singleton hv
  have hW : W = (termSpan c D ⊔ termSpan c O) ⊔ termSpan c L := by simp only [W, s, termSpan.union]
  have hWle : W ≤ W₀ ⊔ termSpan c O := by
    rw [hW]
    exact sup_le (sup_le ((termSpan.mono c hDI).trans le_sup_left) le_sup_right)
      ((termSpan.mono c (hL.trans sdiff_subset)).trans le_sup_left)
  have hR0 : R ≤ W₀ ⊓ l.ker := by
    intro w hw
    have hwker : w ∈ l.ker := mem_mapsVanishingOn.mp hw.2 v (Submodule.mem_span_singleton_self _)
    exact ⟨hOker W₀ le_rfl ⟨hWle hw.1, hwker⟩, hwker⟩
  have hTdim : finrank F T ≤ n - 1 := by
    have hDJ : Disjoint (termSpan c D ⊔ termSpan c O) S := by
      rw [Submodule.disjoint_def]
      intro w hw hwS
      have hwD := hOker (termSpan c D) (termSpan.mono c hDI) ⟨hw, hSker hwS⟩
      exact Submodule.disjoint_def.mp hDdisjoint w hwD hwS
    change finrank F (W ⊓ S : Submodule F (X →ₗ[F] U)) ≤ n - 1
    rw [hW, ← hLc]
    exact (finrank_inf_sup_le hDJ).trans (termSpan.finrank_le_card _ _)
  have hdef : finrank F R - finrank F T ≤ D.card - e := by
    have hRS : R ⊓ S = T := by
      change (W ⊓ mapsVanishingOn Q) ⊓ S = W ⊓ S
      rw [inf_assoc, inf_eq_right.mpr (mapsVanishingOn_antitone hQ)]
    have hm := Submodule.finrank_mono (show R ⊔ S ≤ W₀ ⊓ l.ker from sup_le hR0 (le_inf hS hSker))
    have hdim := R.finrank_sup_add_finrank_inf_eq S
    rw [hRS] at hdim
    change D.card + finrank F S = finrank F W₀ at hd
    omega
  have hEdim : finrank F E ≤ e + k := by
    have hmon := Submodule.finrank_mono (Submodule.map_mono (f := l) hWle)
    change finrank F E ≤ _ at hmon
    rw [Submodule.map_sup] at hmon
    have hrk := Submodule.finrank_add_le_finrank_add_finrank (W₀.map l) ((termSpan c O).map l)
    have hcard : finrank F ((termSpan c O).map l) ≤ k := by
      rw [termSpan.map, ← hOc]
      exact termSpan.finrank_le_card _ _
    exact hmon.trans (hrk.trans (Nat.add_le_add_left hcard e))
  have hcBudget : finrank F Q + (finrank F R - finrank F T) < finrank F H := by
    by_cases h : 0 < D.card
    · have hpos := hepos h
      omega
    · omega
  have hrBudget : finrank F E + (finrank F R - finrank F T) < finrank F U := by
    rw [hU]
    dsimp [k] at hEdim
    omega
  obtain ⟨row, hrow, hrowE, hflag⟩ := ColumnFlag.exists_of_terminal_subspace W H Q E hQ
    (by change finrank F T < _; omega) hcBudget hrBudget
  refine ⟨s, hs, row, hrow, .step ⊥ v (fun h => hv ((Submodule.mem_bot F).mp h)) (fun w hw => ?_) ?_⟩
  · exact LinearMap.mem_ker.mp (hrowE (Submodule.mem_map.mpr ⟨w, hw.1, rfl⟩))
  · simpa only [bot_sup_eq] using hflag

end OpenTanuki
