import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic

/-!
Local constancy of a finite family of matrix ranks and the resulting
tangent condition for kernel elements. We only need continuity of each
evaluated column and an explicit first-order expansion in one direction.
-/
namespace MatrixAlgebras.R017773.LocalRank
open Filter Topology Finset
noncomputable section
variable {K X Y V : Type*} [NontriviallyNormedField K]
variable [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace K Y]
variable [AddCommGroup V] [Module K V] [Module.Finite K V]

lemma witnesses (L : V →ₗ[K] Y) :
    ∃ f : Fin (Module.finrank K L.range) → V, LinearIndependent K (fun i => L (f i)) := by
  let b := Module.finBasis K L.range
  choose f hf using fun i => (b i).property
  refine ⟨f,?_⟩
  simp_rw [hf]
  exact b.linearIndependent.map' L.range.subtype
    (LinearMap.ker_eq_bot.mpr L.range.injective_subtype)

lemma rank_lower {ι : Type*} [Fintype ι] (L : V →ₗ[K] Y) (g : ι → Y)
    (hg : LinearIndependent K g) (mem : ∀ i, g i ∈ L.range) :
    Fintype.card ι ≤ Module.finrank K L.range := by
  let b : ι → ↥L.range := fun i => ⟨_,mem i⟩
  have hi : LinearIndependent K b := LinearIndependent.of_comp L.range.subtype hg
  exact hi.fintype_card_le_finrank

variable [CompleteSpace K]

lemma lower (A : X → V →ₗ[K] Y) (ha : ∀ z, Continuous (fun x => A x z)) (x : X) :
    ∀ᶠ w in 𝓝 x, Module.finrank K (A x).range ≤ Module.finrank K (A w).range := by
  obtain ⟨f,hf⟩ := witnesses (A x)
  have h : Continuous (fun w i => A w (f i)) := continuous_pi fun _ => ha _
  filter_upwards [(h.tendsto x).eventually hf.eventually] with w hw
  simpa using (rank_lower (A w) _ hw (fun i => ⟨f i,rfl⟩))

lemma tangent (A : K → V →ₗ[K] Y) (ha : ∀ z, Continuous (fun x => A x z))
    (max : ∀ᶠ t in 𝓝 (0 : K), Module.finrank K (A t).range ≤ Module.finrank K (A 0).range)
    (g : K → Y) (hg : Continuous g) (z : V) (eq : ∀ t, A t z = t • g t) :
    g 0 ∈ (A 0).range := by
  obtain ⟨f,hf⟩ := witnesses (A 0)
  by_contra hn
  have out : g 0 ∉ Submodule.span K (Set.range (fun i => A 0 (f i))) :=
    fun h => hn ((Submodule.span_le (p := (A 0).range) (s := Set.range (fun i => A 0 (f i)))).mpr
      (fun _ ⟨i,hi⟩ => ⟨f i,hi⟩) h)
  let W (t : K) := fun o => Option.casesOn' o (g t) (fun i => A t (f i))
  have cw : Continuous W := continuous_pi fun o => by
    cases o
    · exact hg
    · exact ha _
  have hw : LinearIndependent K (W 0) := hf.option out
  have ev := (cw.tendsto 0).eventually hw.eventually
  have nz : ∀ᶠ t in 𝓝[≠] (0 : K), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,⟨li,le⟩,ht⟩ := (((ev.and max).filter_mono nhdsWithin_le_nhds).and nz).exists
  have mem (o) : W t o ∈ (A t).range := by
    cases o with
    | none =>
      refine ⟨t⁻¹ • z,?_⟩
      rw [map_smul,eq,inv_smul_smul₀ ht]
      rfl
    | some i => exact ⟨f i,rfl⟩
  have h := (rank_lower _ _ li mem).trans le
  simp at h

/-- Choose a simultaneous local maximum of the ranks in any
nonempty open set. -/
theorem stable {ι : Type*} [Fintype ι] (A : ι → X → V →ₗ[K] Y)
    (cont : ∀ i z, Continuous (fun x => A i x z))
    (U : Set X) (openU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, ∀ i, ∀ᶠ w in 𝓝 x, Module.finrank K (A i w).range ≤ Module.finrank K (A i x).range := by
  let score := fun x => ∑ i, Module.finrank K (A i x).range
  have bounded : BddAbove (score '' U) := by
    refine ⟨∑ _i : ι, Module.finrank K V,?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact sum_le_sum (fun i _ => (A i x).finrank_range_le)
  obtain ⟨x,hx,hmax⟩ := Nat.sSup_mem (hne.image score) bounded
  refine ⟨x,hx,fun i => ?_⟩
  have all : ∀ᶠ w in 𝓝 x, ∀ j, Module.finrank K (A j x).range ≤
      Module.finrank K (A j w).range := eventually_all.mpr fun j => lower _ (cont j) x
  filter_upwards [all,openU.mem_nhds hx] with w hw hw'
  by_contra! h
  have lt : score x < score w := sum_lt_sum (fun j _ => hw j) ⟨i,mem_univ _,h⟩
  exact lt.not_ge (hmax.symm ▸ le_csSup bounded (Set.mem_image_of_mem score hw'))

end
end MatrixAlgebras.R017773.LocalRank

