import MatrixAlgebras.R017773.RayBound

/-! Four independent output labels survive outside the support of
the first conductor. In the equality case these exhaust its complement. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable (P : Setup d s)

def rest : Support 21 := P.J \ (live P).image Subtype.val

lemma rest_iff (i : P.J) : i.val ∈ rest P ↔ i ∉ live P := by
  rw [rest,mem_sdiff]
  exact ⟨fun h hi => h.2 (mem_image_of_mem _ hi),fun h => ⟨i.property,
    fun hi => by
      obtain ⟨j,hj,e⟩ := mem_image.mp hi
      exact h ((Subtype.ext e : j = i) ▸ hj)⟩⟩

lemma sum_card : (rest P).card + (live P).card = P.J.card := by
  have sub : (live P).image Subtype.val ⊆ P.J := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property
  have he := card_sdiff_add_card_eq_card sub
  change (rest P).card + ((live P).image Subtype.val).card = _ at he
  rwa [card_image_of_injective _ Subtype.val_injective] at he

variable [Infinite K]

lemma fixed_live (full : Full P) (i : P.J) (hi : i ∈ live P)
    (z : Vec 3 K) (hz : s ⬝ᵥ z = 0) : point d z i.val ∈ K ∙ direction P i := by
  have ha := (rays_iff P _).mpr ⟨i,hi,rfl⟩
  obtain ⟨C,hc,he⟩ := supported P full ha
  obtain ⟨t,rfl⟩ := shape P (direction_ne P i) hc
  exact fixed P full (direction_ne P i) hc i
    ((he i).mpr ((cell_iff P _ _).mpr ⟨i,hi,rfl,rfl⟩)) z hz

variable {X : Support 21} {B : Mat K} (A : AtomData d B X)
variable (P Q : Setup d A.y)

lemma reserve (hx : X ∈ parts d 1) (full : Full P) (L : Sampling.Pair A) :
    Response.high L ⊆ rest P := by
  intro i hi
  have hj : i ∈ P.J := by
    rw [complement A P hx]
    exact (mem_filter.mp hi).1
  apply (rest_iff P ⟨i,hj⟩).mpr
  intro h
  exact Shortening.low (fixed_live P full ⟨i,hj⟩ h) hi

lemma four (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (hp : Rich A P) (hq : Rich A Q) (hn : Q.v ∉ K ∙ P.v) (full : Full P) :
    ∃ I ⊆ rest P, I.card = 4 ∧ LinearIndependent K (fun i : I => W d i.val) := by
  obtain ⟨w⟩ := witness A P Q hp hq hn hx hs
  obtain ⟨L,hL⟩ := Conductor.regular w
  obtain ⟨I,hi,hc,hl⟩ := Response.independent_high L hL hx
  exact ⟨I,hi.trans (reserve A P hx full L),hc,hl⟩

theorem fourteen (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (hp : Rich A P) (hq : Rich A Q) (hn : Q.v ∉ K ∙ P.v) (full : Full P) :
    (live P).card ≤ 14 := by
  obtain ⟨_,hi,hc,_⟩ := four A P Q hx hs hp hq hn full
  have le := card_le_card hi
  have he := (sum_card P).trans full.labels
  omega

lemma tight (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (hp : Rich A P) (hq : Rich A Q) (hn : Q.v ∉ K ∙ P.v) (full : Full P)
    (total : 14 ≤ (live P).card) :
    LinearIndependent K (fun i : rest P => W d i.val) := by
  obtain ⟨I,hi,hc,hl⟩ := four A P Q hx hs hp hq hn full
  have he := (sum_card P).trans full.labels
  rwa [← eq_of_subset_of_card_le hi (by omega)]

end
end MatrixAlgebras.R017773.RayDimension
