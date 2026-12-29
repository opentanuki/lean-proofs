import MatrixAlgebras.R017773.Narrow

/-! Growth by two for a family of scalar words.  No nonzero product may
live on a single projective direction.  Splitting along a plane which
supports at least one word then costs one dimension on either side. -/
namespace MatrixAlgebras.R017773.ThreeGrowth
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
noncomputable section
abbrev Idx := Fin 21
abbrev Col := Vec 3 ℂ
abbrev Word := Idx → ℂ
abbrev Space := Submodule ℂ Word

variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable (p : Idx → Col) (g : Idx → A →ₗ[ℂ] ℂ)

def word (u : Col) : A →ₗ[ℂ] Word :=
  LinearMap.pi fun i => (u ⬝ᵥ p i) • g i

@[simp] lemma word_apply (u : Col) (x : A) (i : Idx) :
    word p g u x i = (u ⬝ᵥ p i) * g i x := rfl

def Wide : Prop :=
  ∀ (u : Col) (x : A) (i : Idx), word p g u x i ≠ 0 →
    ∃ j, word p g u x j ≠ 0 ∧ p j ∉ ℂ ∙ p i

def mask (J : Finset Idx) : Word →ₗ[ℂ] Word where
  toFun w i := if i ∈ J then w i else 0
  map_add' _ _ := by ext i; simp [ite_add_ite]
  map_smul' _ _ := by ext i; simp [mul_ite]

lemma masked (J : Finset Idx) (w : Word) (i : Idx) (hi : i ∈ J) :
    mask J w i = w i := ite_eq_left hi

lemma generic_row (np : ∀ i, p i ≠ 0) : ∃ v : Col, ∀ i, v ⬝ᵥ p i ≠ 0 := by
  have ok (i : Idx) : (Placement.row (p i)).ker ≠ ⊤ := by
    intro h
    apply np i
    funext a
    have e : p i ⬝ᵥ Pi.single a 1 = 0 := show Pi.single a 1 ∈ (Placement.row (p i)).ker by
      rw [h]; exact Submodule.mem_top
    simpa using e
  obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ ok
  exact ⟨v,fun i h => hv i ((dotProduct_comm _ _).trans h)⟩

def supportWord (w : Word) : Finset Idx := by
  classical
  exact univ.filter fun i => w i ≠ 0

@[simp] lemma supportWord_iff (w : Word) (i : Idx) : i ∈ supportWord w ↔ w i ≠ 0 := by
  classical
  simp [supportWord]

/-- A nonzero image supported inside J cannot already contain every
other product restricted to J. Choose a word of least positive weight. -/
lemma more (np : ∀ i, p i ≠ 0) (hw : Wide p g)
    (J : Finset Idx) (u : Col)
    (on : ∀ i ∈ J, u ⬝ᵥ p i ≠ 0)
    (off : ∀ i ∉ J, ∀ x, word p g u x i = 0)
    (nz : ∃ x i, word p g u x i ≠ 0) :
    ∃ v x, mask J (word p g v x) ∉ (word p g u).range := by
  classical
  by_contra! bad
  have ex : ∃ n : ℕ, ∃ x i, word p g u x i ≠ 0 ∧ (supportWord (word p g u x)).card = n := by
    obtain ⟨x,i,hi⟩ := nz
    exact ⟨_,x,i,hi,rfl⟩
  obtain ⟨x,i,hi,hs⟩ := Nat.find_spec ex
  obtain ⟨j,hj,notin⟩ := hw u x i hi
  obtain ⟨v,hvi,hvj⟩ : ∃ v : Col, v ⬝ᵥ p i = 0 ∧ v ⬝ᵥ p j ≠ 0 := by
    by_contra! h
    exact notin (Extras.vector_in_line (np i) h)
  obtain ⟨y,hy⟩ := bad v x
  have iy : word p g u y i = 0 := by
    rw [hy,masked J _ _ (by_contra fun h => hi (off i h x)),word_apply,hvi,zero_mul]
  have jy : word p g u y j ≠ 0 := by
    rw [hy,masked J _ _ (by_contra fun h => hj (off j h x)),word_apply]
    exact mul_ne_zero hvj (right_ne_zero_of_mul hj)
  have sub : supportWord (word p g u y) ⊂ supportWord (word p g u x) := by
    constructor
    · intro k hk
      have nk := (supportWord_iff _ _).mp hk
      have mem : k ∈ J := by_contra fun h => nk (off k h y)
      rw [hy,masked _ _ _ mem,word_apply] at nk
      exact (supportWord_iff _ _).mpr (mul_ne_zero (on k mem) (right_ne_zero_of_mul nk))
    · intro h
      exact (supportWord_iff _ _).mp (h ((supportWord_iff _ _).mpr hi)) iy
  exact (Nat.find_min ex ((card_lt_card sub).trans_eq hs)) ⟨y,j,jy,rfl⟩

lemma no_kernel (np : ∀ i, p i ≠ 0)
    (det : ∀ x, (∀ i, g i x = 0) → x = 0) :
    ∃ u, Function.Injective (word p g u) ∧ ∀ i, u ⬝ᵥ p i ≠ 0 := by
  obtain ⟨u,hu⟩ := generic_row p np
  refine ⟨u, ?_,hu⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x h
  exact det x fun i => (mul_eq_zero.mp (congrFun h i)).resolve_left (hu i)

variable [Module.Finite ℂ A]
lemma cut (E : Space) (inc : ∀ u x, word p g u x ∈ E)
    (small : Module.finrank ℂ E < Module.finrank ℂ A + 2)
    (pos : 0 < Module.finrank ℂ A) :
    ∃ u, u ≠ 0 ∧ ∃ x : A, x ≠ 0 ∧ word p g u x = 0 := by
  let e := fun i : Idx => (LinearMap.proj i).comp E.subtype
  have inj (x : ↥E) (h : ∀ i ∈ univ, e i x = 0) : x = 0 :=
    Subtype.ext (funext fun i => h i (mem_univ i))
  obtain ⟨S,_,size,iso,eval⟩ := exists_eval_basis_in _ e inj
  obtain ⟨I,sub,hi⟩ := exists_subset_card_eq (min_le_left S.card 2)
  obtain ⟨u,hu,hz⟩ := ProductGrowth.avoid_two p I (hi.le.trans (min_le_right _ _))
  refine ⟨u,hu,?_⟩
  by_contra! hn
  let f (i : Idx) := (LinearMap.proj i).comp (word p g u)
  have det (x : A) (h : ∀ i ∈ S \ I, f i x = 0) : x = 0 := by
    by_contra ne
    apply hn x ne
    suffices eq : (⟨_,inc u x⟩ : ↥E) = 0 from congrArg Subtype.val eq
    apply iso.injective
    rw [map_zero]
    funext i
    rw [eval]
    change word p g u x i.val = 0
    by_cases mem : i.val ∈ I
    · rw [word_apply,hz _ mem,zero_mul]
    exact h _ (mem_sdiff.mpr ⟨i.property,mem⟩)
  obtain ⟨L,sl,sz,_⟩ := exists_eval_basis_in _ f det
  have := card_le_card sl
  rw [sz,card_sdiff_of_subset sub,hi,size] at this
  omega

lemma strict_rank {X Y : Space} (sub : X ≤ Y) {w : Word} (mem : w ∈ Y) (out : w ∉ X) :
    Module.finrank ℂ X < Module.finrank ℂ Y := by
  by_contra! le
  exact out ((Submodule.eq_of_le_of_finrank_eq sub (le_antisymm (Submodule.finrank_mono sub) le)).symm ▸ mem)

/-- The plane y=0 supports some but not all test words. Restriction to
its complement and restriction to the plane each cost a dimension. -/
theorem growth (E : Space) (inc : ∀ u x, word p g u x ∈ E)
    (np : ∀ i, p i ≠ 0) (det : ∀ x, (∀ i, g i x = 0) → x = 0)
    (pos : 0 < Module.finrank ℂ A) (hw : Wide p g)
    (full : ∀ u, u ≠ 0 → ∃ x i, word p g u x i ≠ 0) :
    Module.finrank ℂ A + 2 ≤ Module.finrank ℂ E := by
  classical
  by_contra! small
  obtain ⟨u,hu,x,hx,hxu⟩ := cut p g E inc small pos
  let J := univ.filter fun i => u ⬝ᵥ p i ≠ 0
  have hj (i : Idx) : i ∈ J ↔ u ⬝ᵥ p i ≠ 0 := by simp [J]
  let G := word p g u
  let F := (mask J).comp E.subtype
  have off (i : Idx) (ni : i ∉ J) (t) : G t i = 0 := by
    rw [hj,not_not] at ni
    simp [G,ni]
  have on (i) (hi : i ∈ J) := (hj i).mp hi
  have sub : G.range ≤ F.range := by
    rintro _ ⟨t,rfl⟩
    refine ⟨⟨_,inc u t⟩,?_⟩
    funext i
    by_cases h : i ∈ J
    · exact masked J _ i h
    · exact (ite_eq_right h).trans (off i h t).symm
  obtain ⟨v,t,hvt⟩ := more p g np hw J u on off (full u hu)
  have outside := strict_rank sub (show mask J (word p g v t) ∈ F.range from ⟨⟨_,inc v t⟩,rfl⟩) hvt
  let f (i : Idx) := (g i).comp G.ker.subtype
  have wide : Wide p f := fun z y i h => hw z y.val i h
  have miss (i) (hi : i ∈ J) (y : ↥G.ker) : f i y = 0 := by
    have h : G y.val = 0 := y.property
    exact (mul_eq_zero.mp (congrFun h i)).resolve_left (on i hi)
  have into (z) (y : ↥G.ker) : word p f z y ∈ F.ker.map E.subtype := by
    refine ⟨⟨_,inc z y.val⟩,?_,rfl⟩
    change mask J (word p f z y) = 0
    funext i
    by_cases hi : i ∈ J
    · rw [masked J _ i hi,word_apply,miss i hi,mul_zero]; rfl
    exact ite_eq_right hi
  obtain ⟨w,inj,nw⟩ := no_kernel p f np (fun y h => Subtype.ext (det _ h))
  have nz : ∃ y i, word p f w y i ≠ 0 := by
    by_contra! nh
    have nil : (⟨x,hxu⟩ : ↥G.ker) = 0 := inj (by rw [map_zero]; exact funext (nh _))
    exact hx (congrArg Subtype.val nil)
  have gone (i) (hi : i ∉ Jᶜ) (y) : word p f w y i = 0 := by
    rw [word_apply,miss i (notMem_compl.mp hi),mul_zero]
  obtain ⟨w',y,ny⟩ := more p f np wide Jᶜ w (fun i _ => nw i) gone nz
  have eq : mask Jᶜ (word p f w' y) = word p f w' y := by
    funext i
    by_cases hi : i ∈ Jᶜ
    · exact masked _ _ _ hi
    rw [word_apply,miss i (notMem_compl.mp hi),mul_zero]
    exact ite_eq_right hi
  rw [eq] at ny
  have inclusion : (word p f w).range ≤ F.ker.map E.subtype := by
    rintro _ ⟨z,rfl⟩
    exact into _ _
  have inside := strict_rank inclusion (into w' y) ny
  rw [LinearMap.finrank_range_of_inj inj] at inside
  have kle : Module.finrank ℂ (F.ker.map E.subtype) ≤ Module.finrank ℂ F.ker := by
    conv => lhs; rw [← Submodule.range_subtype F.ker,← LinearMap.range_comp]
    exact (E.subtype.comp F.ker.subtype).finrank_range_le
  have rangeG := G.finrank_range_add_finrank_ker
  have rangeF := F.finrank_range_add_finrank_ker
  omega

end
end MatrixAlgebras.R017773.ThreeGrowth
