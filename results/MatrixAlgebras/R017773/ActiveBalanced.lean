import MatrixAlgebras.R017773.ActiveGeneric

/-! At four distinct fixed levels, the balance equation determines
the four summands up to a common scalar. The second probe cannot
therefore achieve a moving image on every projection vector. -/
namespace MatrixAlgebras.R017773.CubicCode.Pair
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
set_option Elab.async false
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {d : SquareAlgorithm ℂ 21} {v : Vec 3 ℂ} (F : Pair d v)
variable (S : Support 21) (sub : S ⊆ F.still) (sz : S.card = 4)
variable (inj : Set.InjOn F.param (S : Set Label))
variable {i j : Label}

private lemma in_line {t : Label} (ht : t ∈ F.still) {x : Column}
    (hx : x ∈ (U d t).mulVecLin.range) : x ∈ ℂ ∙ point d v t := by
  obtain ⟨z,rfl⟩ := hx
  exact ((F.mem_still _).mp ht).2 z

include sub sz inj in
private lemma balanced_zero
    (nz : ∀ t ∈ S, ratio d (F.cluster t) F.moving t i ≠ 0)
    {x : Label → Column} (hx : ∀ t ∈ S, x t ∈ (U d t).mulVecLin.range)
    (xi : balance d S F.moving F.cluster i x = 0) {a : Label} (ha : a ∈ S) (xa : x a = 0) :
    ∀ t ∈ S, x t = 0 := by
  intro t ht
  by_cases eq : t = a
  · exact eq.symm ▸ xa
  have te := mem_erase.mpr ⟨eq,ht⟩
  have two : ((S.erase a).erase t).card = 2 := by
    rw [card_erase_of_mem te,card_erase_of_mem ha,sz]
  obtain ⟨b,c,_,bc⟩ := card_eq_two.mp two
  have pair (l : Label) (hl : l ∈ ({b,c} : Finset Label)) : l ∈ F.G ∧ F.param t ≠ F.param l := by
    rw [← bc] at hl
    obtain ⟨ne,h⟩ := mem_erase.mp hl
    have h' := (mem_erase.mp h).2
    exact ⟨((F.mem_still _).mp (sub h')).1, fun e => ne (inj ht h' e).symm⟩
  obtain ⟨gb,nb⟩ := pair b (by simp)
  obtain ⟨gc,nc⟩ := pair c (by simp)
  obtain ⟨u,ut,ub,uc⟩ := F.interp ((F.mem_still _).mp (sub ht)).1 gb gc nb nc
  have off (l) (hl : l ∈ S) (h : l ≠ t) : u ⬝ᵥ x l = 0 := by
    by_cases he : l = a
    · rw [he,xa,dotProduct_zero]
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp (F.in_line (sub hl) (hx l hl))
    rw [← hr,dotProduct_smul]
    have hm : l ∈ (S.erase a).erase t := mem_erase.mpr ⟨h,mem_erase.mpr ⟨he,hl⟩⟩
    rw [bc,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl
    · rw [ub,smul_zero]
    rw [uc,smul_zero]
  have s := congrArg (fun z : Column => u ⬝ᵥ z) xi
  change u ⬝ᵥ (∑ l ∈ S, ratio d (F.cluster l) F.moving l i • x l) = u ⬝ᵥ 0 at s
  rw [dotProduct_sum,dotProduct_zero,sum_eq_single_of_mem t ht] at s
  · obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (F.in_line (sub ht) (hx t ht))
    rw [dotProduct_smul,← hc,dotProduct_smul,smul_eq_mul,smul_eq_mul] at s
    have z := (mul_eq_zero.mp ((mul_eq_zero.mp s).resolve_left (nz t ht))).resolve_right ut
    rw [← hc,z,zero_smul]
  intro l hl h
  rw [dotProduct_smul,off l hl h,smul_zero]

private lemma balance_off {x : Label → Column} (hx : ∀ t ∈ S, x t = 0) :
    balance d S F.moving F.cluster j x = 0 :=
  sum_eq_zero fun t ht => by rw [hx t ht,smul_zero]

include sub sz inj in
theorem locus_proper (_hi : i ∈ F.moving) (hj : j ∈ F.moving)
    (nz : ∀ t ∈ S, ratio d (F.cluster t) F.moving t i ≠ 0) :
    locus d S F.moving F.cluster i j ≠ ⊤ := by
  intro top
  have all (z : Column) : z ∈ locus d S F.moving F.cluster i j := by rw [top]; exact Submodule.mem_top
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨x,hx,xi,xj⟩ := all v
  have n : x a ≠ 0 := fun h => F.R.nonzero j (xj.symm.trans
    (F.balance_off S (F.balanced_zero S sub sz inj nz hx xi ha h)))
  apply ((F.mem_moving _).mp hj).2
  intro z
  obtain ⟨y,hy,yi,yj⟩ := all z
  have line := Submodule.mem_span_singleton_trans (F.in_line (sub ha) (hy a ha))
    (Extras.reverse_line n (F.in_line (sub ha) (hx a ha)))
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp line
  have zero := F.balanced_zero S sub sz inj nz (x := y - c • x)
    (fun t ht => Submodule.sub_mem _ (hy _ ht) (Submodule.smul_mem _ _ (hx _ ht)))
    (by rw [map_sub,map_smul,yi,xi,smul_zero,sub_zero]) ha (sub_eq_zero.mpr hc.symm)
  have e := F.balance_off S (j := j) zero
  rw [map_sub,map_smul,xj,yj,sub_eq_zero] at e
  exact Submodule.mem_span_singleton.mpr ⟨c,e.symm⟩

end
end MatrixAlgebras.R017773.CubicCode.Pair
