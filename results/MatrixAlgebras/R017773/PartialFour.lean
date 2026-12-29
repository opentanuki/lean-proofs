import MatrixAlgebras.R017773.PartialEqual

/-!
At equality in the physical count, a fourth test forces all
nonexceptional matrix functionals to vanish on a fixed direction.
The exceptional ones are proportional by genericity.
-/
namespace MatrixAlgebras.R017773.Rect.Model
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence
set_option Elab.async false
noncomputable section
variable {K ι T : Type*} [Field K] [Fintype ι]
variable [AddCommGroup T] [Module K T]
variable (P : Model K ι T 3)

namespace Projection
variable {P} (Q : P.Projection)

lemma saturated [Module.Finite K T] (r : Module.finrank K T = 5)
    (n : Module.finrank K Q.E = 4) (cap : P.active.card ≤ 13) :
    ∃ j k, Q.physical.range ≤ (Q.three j k).range := by
  obtain ⟨i,hi⟩ := nonzero_coord Q.hv
  obtain ⟨j,k,hij,hik,hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact ⟨1,2,by decide⟩
    · exact ⟨0,2,by decide⟩
    · exact ⟨0,1,by decide⟩
  let F := (Q.three j k).codRestrict (Q.physical.range) (Q.three_mem j k)
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro f hf
    have zero : Q.three j k f = 0 := congrArg Subtype.val hf
    have h₁ : P.test f.1 = 0 := by
      simpa [three,Pi.single_apply,hij,hik,hi] using congrFun zero i
    have h₂ : P.test f.2.1.val = 0 := by
      simpa [three,Pi.single_apply,h₁,hjk] using congrFun zero j
    have h₃ : P.test f.2.2.val = 0 := by
      simpa [three,Pi.single_apply,h₁,hjk.symm] using congrFun zero k
    exact Prod.ext (P.inj (h₁.trans (map_zero _).symm)) (Prod.ext
      (Subtype.ext (P.inj (h₂.trans (map_zero _).symm))) (Subtype.ext (P.inj (h₃.trans (map_zero _).symm))))

  refine ⟨j,k,?_⟩
  have h : Function.Injective (Q.three j k) := fun x y e => inj (Subtype.ext e)
  apply ge_of_eq
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨f,rfl⟩
    exact Q.three_mem _ _ f
  rw [LinearMap.finrank_range_of_inj h,Module.finrank_prod,Module.finrank_prod,r,n]
  exact Q.ceiling.trans cap

lemma separating [Module.Finite K T] (r : Module.finrank K T = 5)
    (n : Module.finrank K Q.E = 4) :
    ∃ F : Eqn K, (∀ C ∈ Q.E, F (P.test C) = 0) ∧ ∃ C, F (P.test C) ≠ 0 := by
  let S := (P.test.comp Q.E.subtype).range
  have h : Function.Injective (P.test.comp Q.E.subtype) := fun _ _ h => Subtype.ext (P.inj h)
  have m : Module.finrank K S = 4 := (LinearMap.finrank_range_of_inj h).trans n
  have a := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  have b := Subspace.finrank_add_finrank_dualAnnihilator_eq P.test.range
  rw [m] at a
  rw [LinearMap.finrank_range_of_inj P.inj,r] at b
  have bad : ¬ S.dualAnnihilator ≤ P.test.range.dualAnnihilator := by
    intro le
    have := Submodule.finrank_mono le
    omega
  obtain ⟨F,hf,hf'⟩ := Set.not_subset.mp bad
  refine ⟨F,fun C hc => (Submodule.mem_dualAnnihilator _).mp hf _ ⟨⟨C,hc⟩,rfl⟩,?_⟩
  by_contra! hh
  apply hf'
  exact (Submodule.mem_dualAnnihilator _).mpr (by rintro _ ⟨C,rfl⟩; exact hh C)

def weight (i : P.active) (b : Fin 3) : Vec 3 K := fun e => P.β i.val (unit K b e)

def atom (i : P.active) (b : Fin 3) := vecMulVec (Q.p i) (weight (P := P) i b)

lemma atom_eval (F : Eqn K) (i : P.active) (b : Fin 3) :
    F (Q.atom i b) = P.V i (normal F (Q.p i)) b := by
  rw [atom,← normal_apply,dotProduct_comm]
  let f : Vec 3 K →ₗ[K] K := {
    toFun := fun x => P.β i.val (vecMulVec x (Pi.single b 1))
    map_add' := by intros; simp [add_vecMulVec]
    map_smul' := by intros; simp [smul_vecMulVec] }
  exact coord_apply f _

lemma superposition (f : X P) (b : Fin 3) :
    Q.physical f b = ∑ i : P.active, f i • Q.atom i b := by
  ext a e
  simp only [physical,LinearMap.coe_mk,AddHom.coe_mk,of_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,atom,vecMulVec_apply,weight]
  exact sum_congr rfl fun _ _ => by ring

lemma atom_mem (i : P.active) : Q.atom i ∈ Q.physical.range := by
  classical
  refine ⟨Pi.single i 1,?_⟩
  funext b
  rw [Q.superposition]
  simp [Pi.single_apply]

lemma hit {F : Eqn K} {C : T} (nc : F (P.test C) ≠ 0) :
    ∃ j, P.V j (normal F (Q.p j)) ≠ 0 := by
  obtain ⟨k,hk⟩ := nonzero_coord Q.hv
  obtain ⟨f,hf⟩ := Q.projected C
  by_contra! h
  apply mul_ne_zero hk nc
  change Q.v k • F (P.test C) = 0
  rw [← map_smul,← show Q.physical f k = Q.v k • P.test C from congrFun hf k,
    Q.superposition,map_sum]
  exact sum_eq_zero fun i _ => by rw [map_smul,Q.atom_eval,h]; exact smul_zero _

lemma collapse {j k : Fin 3} (sub : Q.physical.range ≤ (Q.three j k).range)
    {F : Eqn K} (hf : ∀ C ∈ Q.E, F (P.test C) = 0) (i : P.active) :
    P.V i (normal F (Q.p i)) ∈ K ∙ Q.v := by
  obtain ⟨f,h⟩ := sub (Q.atom_mem i)
  apply Submodule.mem_span_singleton.mpr
  refine ⟨F (P.test f.1),?_⟩
  funext b
  rw [← Q.atom_eval,← h]
  simp only [three,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul,hf _ f.2.1.property,
    hf _ f.2.2.property,zero_mul,add_zero,Pi.smul_apply,smul_eq_mul,mul_comm]

lemma vanish {j k : Fin 3} (sub : Q.physical.range ≤ (Q.three j k).range)
    {L : Eqn K} (e : P.test.range = L.ker) (i : P.active) :
    P.V i (normal L (Q.p i)) = 0 := by
  obtain ⟨f,h⟩ := sub (Q.atom_mem i)
  have l (C : T) : L (P.test C) = 0 := show P.test C ∈ L.ker by rw [← e]; exact ⟨C,rfl⟩
  funext b
  rw [← Q.atom_eval,← h]
  simp only [three,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul,l,
    smul_zero,add_zero,Pi.zero_apply]

variable {Q}

lemma no_four [Module.Finite K T] {L : Eqn K} (good : P.Good Q L) (hl : L ≠ 0)
    (e : P.test.range = L.ker) (cap : P.active.card ≤ 13)
    (r : Module.finrank K T = 5) (n : Module.finrank K Q.E = 4) : False := by
  obtain ⟨k,l,sub⟩ := Q.saturated r n cap
  obtain ⟨F,hf,C,hc⟩ := Q.separating r n
  obtain ⟨j,hj⟩ := Q.hit hc
  obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp (Q.collapse sub hf j)
  have nc : c ≠ 0 := fun z => hj (by rw [← eq,z,zero_smul])
  let x := c⁻¹ • normal F (Q.p j)
  have hx : P.V j x = Q.v := by
    unfold x
    rw [map_smul,← eq,inv_smul_smul₀ nc]
  have inj := LinearMap.injective_iff_surjective.mpr (good.onto j ⟨x,hx⟩)
  have zero : normal L (Q.p j) = 0 := inj ((Q.vanish sub e j).trans (map_zero _).symm)
  obtain ⟨b,hb⟩ := normal_ne hl
  obtain ⟨ker,ran⟩ := singular (Q.clean_p j) zero hb
  let t := normal L b
  have nt : t ≠ 0 := hb
  have span (i) : P.V i t ∈ K ∙ P.V j t := by
    by_cases hz : normal L (Q.p i) = 0
    · obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp (show Q.p i ∈ K ∙ Q.p j by
        rw [← ker]; exact hz)
      have nq : q ≠ 0 := fun z => Q.clean_p i (by rw [← hq,z,zero_smul])
      apply good.fixed i j x hx
      have hh := Q.collapse sub hf i
      rw [← hq,map_smul,map_smul] at hh
      unfold x
      rw [map_smul]
      exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ nq).mp hh)
    · obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp (show normal L (Q.p i) ∈ K ∙ t by
        unfold t; rw [← ran]; exact ⟨_,rfl⟩)
      have neq : q ≠ 0 := fun z => hz (by rw [← hq,z,zero_smul])
      have hh := Q.vanish sub e i
      rw [← hq,map_smul,smul_eq_zero] at hh
      rw [hh.resolve_left neq]
      exact Submodule.zero_mem _
  obtain ⟨d,nd,hd,_⟩ := common_kernel (Placement.row (P.V j t)) (Placement.row (P.V j t))
  have bad : vecMulVec t d = 0 := by
    apply P.beta_detect
    intro i
    obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp (span i)
    have h : d ⬝ᵥ P.V i t = 0 := by
      rw [← hq,dotProduct_smul,dotProduct_comm,show P.V j t ⬝ᵥ d = 0 from hd,smul_zero]
    exact (coord_apply ((P.β i.val).comp (outerMap t)) d).symm.trans h
  obtain ⟨a,ha⟩ := nonzero_coord nt
  obtain ⟨j,hj⟩ := nonzero_coord nd
  exact mul_ne_zero ha hj (congrFun (congrFun bad a) j)

end Projection

include P in
theorem fourteen [Module.Finite K T] [Infinite K] (five : 5 ≤ Module.finrank K T) :
    14 ≤ Fintype.card ι := by
  by_contra! small
  have cap : P.active.card ≤ 13 := (card_le_univ _).trans (by omega)
  have r : Module.finrank K T = 5 := by
    obtain ⟨Q⟩ := P.projection
    have h := Q.first_bound
    have l := Q.de
    have m := Q.floor
    have n := Q.ceiling
    omega
  obtain ⟨L,hl,e⟩ := P.annihilator r
  obtain ⟨Q,good⟩ := P.choose L
  have h := Q.first_bound
  have l := Q.de
  have m := Q.floor
  have n := Q.ceiling
  by_cases four : Module.finrank K Q.E = 4
  · exact Projection.no_four good hl e cap r four
  apply Projection.no_equal good hl e cap _ (by omega)
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨C,rfl⟩
    exact Q.mix_mem Q.u C
  rw [LinearMap.finrank_range_of_inj Q.mix_inj]
  omega

end
end MatrixAlgebras.R017773.Rect.Model

