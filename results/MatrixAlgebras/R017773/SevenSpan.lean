import MatrixAlgebras.R017773.FixedSpan
import MatrixAlgebras.R017773.RowRectangular

/-! Six or seven exterior labels cannot realize a fixed projected
plane. If they did, the restrictions of their output tests would lie
on a line. One equation and one pivot would delete eight labels. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness MatrixAlgebras.R017773.RectCut
set_option Elab.async false
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
open Filter Topology
variable {s : Vec 3 K} (P Q : Setup d s)

variable (l : Vec 3 K)

lemma six_observed (hn : Q.v ∉ K ∙ P.v) (hl : l ≠ 0) :
    6 ≤ Module.finrank K (observed P Q l).range := by
  obtain ⟨f,fq,fp⟩ := Conductor.dual Q.nv (fun h => hn (Extras.reverse_line P.nv h))
  obtain ⟨g,gp,gq⟩ := Conductor.dual P.nv hn
  let L : Vec 3 K × Vec 3 K →ₗ[K] Mat K := {
    toFun z := vecMulVec z.1 f + vecMulVec z.2 g
    map_add' := by intros; ext; simp [vecMulVec_apply]; ring
    map_smul' := by intros; ext; simp [vecMulVec_apply]; ring }
  have inj : Function.Injective ((observed P Q l).comp L) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz
    change observed P Q l (L z) = 0 at hz
    have hp := missing P Q l hn hl hz P.sv
    have hq := missing P Q l hn hl hz Q.sv
    apply Prod.ext
    · simpa [L,add_mulVec,Frame.outer_mulVec,fp,gp] using hp
    · simpa [L,add_mulVec,Frame.outer_mulVec,fq,gq] using hq
  have h := Submodule.finrank_mono (LinearMap.range_comp_le_range L (observed P Q l))
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_prod,
    show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at h
  exact h

private lemma single {M : Type*} [AddCommGroup M] [Module K M] [Module.Finite K M]
    (L : Submodule K M) (le : Module.finrank K L ≤ 1) : ∃ v : L, ∀ w : L, ∃ c : K, c • v = w :=
  finrank_le_one_iff.mp le

lemma over_seven (hn : Q.v ∉ K ∙ P.v) (hl : l ≠ 0) : 8 ≤ (outer P Q l).card := by
  classical
  by_contra! small
  obtain ⟨z,hz,hout⟩ := outer_generic P Q l
  have big := six_observed P Q l hn hl
  have n := Subspace.finrank_add_finrank_dualAnnihilator_eq (observed P Q l).range
  rw [Module.finrank_pi,Fintype.card_coe] at n
  obtain ⟨j,hj,C,hc,hit⟩ : ∃ j ∈ outer P Q l, ∃ C : Mat K,
      l ᵥ* C = 0 ∧ gamma d j C ≠ 0 := by
    by_contra! zero
    have upper := Line.capacity (cycle d) le_rfl l hl (outer P Q l) (by
      intro i hi u hu
      rw [cycle_V]
      funext b
      let v : Vec 3 K := Pi.single b 1
      have hv : l ᵥ* vecMulVec u v = 0 := by rw [vecMul_vecMulVec,hu,zero_smul]
      simpa [gamma_pair,v,single_dotProduct] using zero i hi _ hv)
    omega
  let D := (observed P Q l).range.dualAnnihilator
  have nz : D ≠ ⊥ := by
    intro e
    have h : relation P Q l z C ∈ D := annihilate P Q l hn hz hc
    rw [e,Submodule.mem_bot] at h
    exact mul_ne_zero (hout j hj) hit ((relation_apply P Q l z C ⟨j,hj⟩).symm.trans
      (by rw [h]; rfl))
  have r : Module.finrank K (observed P Q l).range.dualAnnihilator ≠ 0 :=
    fun he => nz (Submodule.finrank_eq_zero.mp he)
  have seven : (outer P Q l).card = 7 := by omega
  obtain ⟨w,hw⟩ := single D (by unfold D; omega)
  have val (T : Mat K) (ht : l ᵥ* T = 0) :
      ∃ c : K, ∀ i : outer P Q l, c * w.val (Pi.single i 1) =
        (l ⬝ᵥ point d z i.val) * gamma d i.val T := by
    obtain ⟨c,he⟩ := hw ⟨_,annihilate P Q l hn hz ht⟩
    refine ⟨c,fun i => ?_⟩
    rw [← relation_apply]
    exact congrArg (fun f : D => f.val (Pi.single i 1)) he
  have nj : w.val (Pi.single (⟨j,hj⟩ : outer P Q l) 1) ≠ 0 := by
    obtain ⟨c,h⟩ := val C hc
    intro e
    exact mul_ne_zero (hout j hj) hit ((h ⟨j,hj⟩).symm.trans (by rw [e,mul_zero]))

  obtain ⟨S⟩ := axes (s := l)
  obtain ⟨i,hi,⟨M⟩⟩ := pivotB (cycle (cycle d)) hl (G := (outer P Q l)ᶜ)
      (by rw [card_compl,Fintype.card_fin,seven]; decide)
  have h := RectCut.fourteen S M (G := (insert i (outer P Q l))ᶜ)
    (form S (cycle (cycle d)) j) (by
      intro k hk
      rcases mem_insert.mp (not_not.mp (fun hn => hk (mem_compl.mpr hn))) with e | h
      · exact Or.inl (mem_singleton.mpr e)
      right
      intro T ht
      change form _ _ _ _ = 0 at ht
      rw [PlaneSpace.form_eq] at ht ⊢
      obtain ⟨c,hc⟩ := val (S.into * T) (by rw [← vecMul_vecMul,S.zero,zero_vecMul])
      have ej := hc ⟨j,hj⟩
      rw [show gamma d j (S.into * T) = 0 from ht,mul_zero] at ej
      have ek := hc ⟨k,h⟩
      rw [(mul_eq_zero.mp ej).resolve_right nj,zero_mul] at ek
      exact (mul_eq_zero.mp ek.symm).resolve_left (hout k h))
  rw [card_compl,Fintype.card_fin,card_insert_of_notMem (mem_compl.mp hi),seven] at h
  omega

lemma second_sep (hp : Separated P) :
    ∃ Q : Setup d s, Separated Q ∧ Q.v ∉ K ∙ P.v := by
  obtain ⟨Q,_,hn⟩ := Line.generic d P.ns P.nv
  have near := (valid_near P Q).and (sep_near P Q hp)
  have nz : ∀ᶠ t in 𝓝[≠] (0 : K), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,⟨hv,hr⟩,ht⟩ := ((near.filter_mono nhdsWithin_le_nhds).and nz).exists
  refine ⟨move P Q t hv,hr hv,fun h => hn ?_⟩
  have h' : P.v + t • Q.v ∈ K ∙ P.v := h
  have hm : t • Q.v ∈ K ∙ P.v := by
    simpa using Submodule.sub_mem _ h' (Submodule.mem_span_singleton_self P.v)
  exact (Submodule.smul_mem_iff _ ht).mp hm

lemma fixed_outer (gen : P.Strong) (hn : Q.v ∉ K ∙ P.v)
    {k : Vec 3 K} (hl : l ≠ 0) (hk : k ≠ 0)
    (hp : ∀ i ∈ on d s, l ⬝ᵥ point d P.v i = 0)
    (hq : ∀ i ∈ on d s, k ⬝ᵥ point d Q.v i = 0) :
    outer P Q l = Line.off d s ∧ (Line.off d s).card = 8 := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (fixed_plane P Q gen hl hk hp hq)
  have nc : c ≠ 0 := fun h => hk (by rw [← hc,h,zero_smul])
  have sub : outer P Q l ⊆ Line.off d s := by
    intro i hi
    obtain ⟨hj,out⟩ := mem_sdiff.mp hi
    by_contra no
    have active : i ∈ on d s := mem_sdiff.mpr ⟨by rwa [← P.retained_eq],no⟩
    have eq := hq _ active
    rw [← hc,smul_dotProduct,smul_eq_mul] at eq
    exact out ((in_iff (⟨i,hj⟩ : P.J)).mpr ⟨hp _ active,(mul_eq_zero.mp eq).resolve_left nc⟩)
  have hi := Line.off_size le_rfl d P.ns
  have lo := over_seven P Q l hn hl
  have le := card_le_card sub
  exact ⟨eq_of_subset_of_card_le sub (by omega),by omega⟩

variable {X : Support 21} {B : Mat K} (A : AtomData d B X)

theorem exists_span (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (seven : (Line.off d A.y).card ≤ 7) (_sep : ∃ P : Setup d A.y, Separated P) :
    ∃ P : Setup d A.y, Separated P ∧ ∀ l : Vec 3 K,
      (∀ i ∈ on d A.y, l ⬝ᵥ point d P.v i = 0) → l = 0 := by
  obtain ⟨P,gen,sep⟩ := exists_strong_sep A hx hs
  obtain ⟨Q,sep',hn⟩ := second_sep P sep
  by_contra! bad
  obtain ⟨l,hp,hl⟩ := bad P sep
  obtain ⟨k,hq,hk⟩ := bad Q sep'
  have eq := (fixed_outer P Q l gen hn hl hk hp hq).2
  omega

end
end MatrixAlgebras.R017773.RayDimension

