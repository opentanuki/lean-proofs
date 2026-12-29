import MatrixAlgebras.R017773.CubicCode

/-! The relation space of two hyperplanes in the test space
contains two overlapping pairs (b,a) and (c,b). Reading in the
resulting basis puts the projected points on a conic. -/
namespace MatrixAlgebras.R017773.CubicCode
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K]
variable {d : SquareAlgorithm K 21} {v : Vec 3 K}

namespace Pair
variable (F : Pair d v)

include F in
lemma inject {T : Triple K} (ht : T ∈ D d v) (nt : T ≠ 0) :
    Function.Injective (combine (C := T)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro u h
  by_contra n
  apply F.non T ht nt
  refine ⟨u,n,fun i hi => (combine_eval F.R.nonzero ht _ i hi).mp ?_⟩
  simp [h,gamma]

def diff : Vec 3 K × Vec 3 K →ₗ[K] Mat K :=
  ((combine (C := F.A)).comp (LinearMap.fst _ _ _)) -
    ((combine (C := F.B)).comp (LinearMap.snd _ _ _))

abbrev relations := F.diff.ker

lemma relation_eq (w : ↥F.relations) :
    combine (C := F.A) w.val.1 = combine (C := F.B) w.val.2 := sub_eq_zero.mp w.property

lemma large : 2 ≤ Module.finrank K F.relations := by
  have sub : F.diff.range ≤ E d v := by
    rintro _ ⟨w,rfl⟩
    exact (E d v).sub_mem (combine_mem F.R.generic.1 F.R.nonzero F.ha (subset_univ _) _)
      (combine_mem F.R.generic.1 F.R.nonzero F.hb (subset_univ _) _)
  have h := Submodule.finrank_mono sub
  rw [F.he] at h
  have n := F.diff.finrank_range_add_finrank_ker
  rw [Module.finrank_prod,show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at n
  unfold relations
  omega

lemma second_zero (w : ↥F.relations) (zero : w.val.2 = 0) : w = 0 := by
  have na : F.A ≠ 0 := fun h => F.ind (by rw [h]; exact Submodule.zero_mem _)
  have h := F.relation_eq w
  rw [zero,map_zero] at h
  exact Subtype.ext (Prod.ext (F.inject F.ha na (h.trans (map_zero _).symm)) zero)

lemma first_zero (w : ↥F.relations) (zero : w.val.1 = 0) : w = 0 := by
  have h := F.relation_eq w
  rw [zero,map_zero] at h
  exact F.second_zero w (F.inject F.hb F.nb (h.symm.trans (map_zero _).symm))

lemma no_ratio (w : ↥F.relations) (t : K) (eq : w.val.1 = t • w.val.2) : w = 0 := by
  have h := F.relation_eq w
  rw [eq,map_smul] at h
  have mem := (D d v).sub_mem ((D d v).smul_mem t F.ha) F.hb
  have ne : t • F.A - F.B ≠ 0 := by
    intro he
    have e := sub_eq_zero.mp he
    have nt : t ≠ 0 := fun ht => F.nb (by rw [← e,ht,zero_smul])
    exact F.ind (Submodule.mem_span_singleton.mpr ⟨t⁻¹,by rw [← e,inv_smul_smul₀ nt]⟩)
  apply F.second_zero
  apply F.inject mem ne
  rw [map_zero]
  change (∑ a, w.val.2 a • (t • F.A a - F.B a)) = 0
  simp_rw [smul_sub,fun a => smul_comm (w.val.2 a) t (F.A a)]
  rw [sum_sub_distrib,← smul_sum]
  exact sub_eq_zero.mpr h

def overlap : ↥F.relations × ↥F.relations →ₗ[K] Vec 3 K where
  toFun w := w.1.val.1 - w.2.val.2
  map_add' _ _ := by simp; abel
  map_smul' _ _ := by simp [smul_sub]

lemma shared : ∃ p q : ↥F.relations, p ≠ 0 ∧ p.val.1 = q.val.2 := by
  have n : F.overlap.ker ≠ ⊥ := by
    intro e
    have h := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp e)
    rw [Module.finrank_prod,show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at h
    have := F.large
    omega
  obtain ⟨⟨p,q⟩,hp,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  have eq : p.val.1 = q.val.2 := sub_eq_zero.mp hp
  exact ⟨p,q,fun he => nz (Prod.ext he (F.second_zero q (by rw [← eq,he]; rfl))),eq⟩

lemma relation_value (w : ↥F.relations) (i : Fin 21) (hi : i ∈ F.G) :
    w.val.1 ⬝ᵥ point d v i = F.param i * (w.val.2 ⬝ᵥ point d v i) := by
  have h := congrArg (External.gammaForm d i) (F.relation_eq w)
  change External.gammaForm d i (∑ a, w.val.1 a • F.A a) =
    External.gammaForm d i (∑ a, w.val.2 a • F.B a) at h
  rw [map_sum,map_sum] at h
  apply mul_left_cancel₀ ((F.mem i).mp hi)
  simp only [dotProduct,mul_sum]
  refine Eq.trans ?_ (h.trans ?_)
  · exact sum_congr rfl fun a _ => by
      rw [map_smul,smul_eq_mul,show External.gammaForm d i (F.A a) = _ from F.av i a]; ring
  · exact sum_congr rfl fun a _ => by
      rw [map_smul,smul_eq_mul,show External.gammaForm d i (F.B a) = _ from F.bv i a]; ring

def dir (t : K) : ↥F.relations →ₗ[K] Vec 3 K where
  toFun w := w.val.1 - t • w.val.2
  map_add' _ _ := by simp [smul_add]; abel
  map_smul' c x := by simp only [Submodule.coe_smul,Prod.smul_fst,Prod.smul_snd,
    RingHom.id_apply,smul_sub]; rw [smul_comm]

lemma dir_inj (t : K) : Function.Injective (F.dir t) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  exact fun w hw => F.no_ratio w t (sub_eq_zero.mp hw)

lemma dir_range (i) (hi : i ∈ F.G) :
    (F.dir (F.param i)).range = (Placement.row (point d v i)).ker := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨w,rfl⟩
    change point d v i ⬝ᵥ (w.val.1 - F.param i • w.val.2) = 0
    rw [dotProduct_comm,sub_dotProduct,smul_dotProduct,smul_eq_mul,F.relation_value w i hi,sub_self]
  rw [LinearMap.finrank_range_of_inj (F.dir_inj _)]
  exact (Cubic.row_dim (F.R.nonzero i)).trans F.large

lemma line_iff (i) (hi : i ∈ F.G) (x : Vec 3 K) :
    x ∈ K ∙ point d v i ↔ ∀ w, F.dir (F.param i) w ⬝ᵥ x = 0 := by
  constructor
  · intro h w
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    have h0 : (F.dir (F.param i) w) ∈ (Placement.row (point d v i)).ker := by
      rw [← F.dir_range i hi]
      exact ⟨w,rfl⟩
    rw [← hc,dotProduct_smul,dotProduct_comm,show point d v i ⬝ᵥ _ = 0 from h0,smul_zero]
  intro h
  apply Extras.vector_in_line (F.R.nonzero i)
  intro u hu
  obtain ⟨w,rfl⟩ := show u ∈ (F.dir (F.param i)).range by
    rw [F.dir_range i hi]
    exact (dotProduct_comm (point d v i) u).trans hu
  exact h w

structure Chain where
  p : ↥F.relations
  q : ↥F.relations
  np : p ≠ 0
  link : p.val.1 = q.val.2

lemma chain : Nonempty F.Chain := by
  obtain ⟨p,q,hp,hq⟩ := F.shared
  exact ⟨⟨p,q,hp,hq⟩⟩

namespace Chain
variable {F} (H : F.Chain)

abbrev a := H.p.val.2
abbrev b := H.p.val.1
abbrev c := H.q.val.1

lemma a_ne : H.a ≠ 0 := fun e => H.np (F.second_zero _ e)
lemma b_ne : H.b ≠ 0 := fun e => H.np (F.first_zero _ e)
lemma ba : H.b ∉ K ∙ H.a := by
  intro h
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp h
  exact H.np (F.no_ratio H.p t ht.symm)

lemma ab : H.a ∉ K ∙ H.b := fun h => H.ba (Extras.reverse_line H.a_ne h)

lemma independent (t : K) : F.dir t H.q ∉ K ∙ F.dir t H.p := by
  intro h
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp h
  rw [← map_smul] at hs
  have e := (F.dir_inj _) hs
  exact H.ba (Submodule.mem_span_singleton.mpr ⟨s,(congrArg (fun w : ↥F.relations => w.val.2) e).trans
    H.link.symm⟩)

lemma values (i : Fin 21) (hi : i ∈ F.G) :
    H.b ⬝ᵥ point d v i = F.param i * (H.a ⬝ᵥ point d v i) ∧
    H.c ⬝ᵥ point d v i = F.param i * (H.b ⬝ᵥ point d v i) :=
  ⟨F.relation_value H.p i hi,(F.relation_value H.q i hi).trans (by rw [← H.link])⟩

lemma full {x : Vec 3 K} (ax : H.a ⬝ᵥ x = 0) (bx : H.b ⬝ᵥ x = 0)
    (cx : H.c ⬝ᵥ x = 0) : x = 0 := by
  by_contra nx
  have all (i) (hi : i ∈ F.G) : x ∈ K ∙ point d v i := by
    apply (F.line_iff i hi x).mpr
    intro w
    have u := (F.line_iff i hi _).mp (Submodule.mem_span_singleton_self (point d v i))
    have hp : F.dir (F.param i) H.p ≠ 0 := fun hz =>
      H.np (F.dir_inj _ (hz.trans (map_zero _).symm))
    obtain ⟨z,hz⟩ := Joint.normalize (F.R.nonzero i)
    obtain ⟨a,b,he⟩ := OneWord.decompose (a := point d v i) (u := z)
      (by rw [dotProduct_comm,hz]; exact one_ne_zero)
      ((dotProduct_comm _ _).trans (u H.p)) ((dotProduct_comm _ _).trans (u H.q))
      hp (H.independent _) ((dotProduct_comm _ _).trans (u w))
    have eq1 : F.dir (F.param i) H.p ⬝ᵥ x = 0 := by
      change (H.b - _ • H.a) ⬝ᵥ _ = _
      rw [sub_dotProduct,smul_dotProduct,ax,bx,smul_zero,sub_zero]
    have eq2 : F.dir (F.param i) H.q ⬝ᵥ x = 0 := by
      change (H.c - _ • H.q.val.2) ⬝ᵥ _ = _
      rw [← H.link,sub_dotProduct,smul_dotProduct,cx,show H.p.val.1 ⬝ᵥ x = 0 from bx,
        smul_zero,sub_zero]
    rw [he,add_dotProduct,smul_dotProduct,smul_dotProduct,eq1,eq2,smul_zero,smul_zero,add_zero]
  obtain ⟨l,hl,lx,_⟩ := common_kernel (Placement.row x) (Placement.row x)
  have na : F.A ≠ 0 := fun h => F.ind (by rw [h]; exact Submodule.zero_mem _)
  apply F.non _ F.ha na
  refine ⟨l,hl,fun i hi => ?_⟩
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (Extras.reverse_line nx (all _ hi))
  rw [← ht,dotProduct_smul,dotProduct_comm,show x ⬝ᵥ l = 0 from lx,smul_zero]

def read : Module.End K (Vec 3 K) where
  toFun x := ![H.a ⬝ᵥ x,H.b ⬝ᵥ x,H.c ⬝ᵥ x]
  map_add' x y := by funext j; fin_cases j <;> simp [dotProduct_add]
  map_smul' t x := by funext j; fin_cases j <;> simp [dotProduct_smul]

lemma bijective : Function.Bijective H.read := by
  have inj : Function.Injective H.read := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    exact H.full (congrFun hx 0) (congrFun hx 1) (congrFun hx 2)
  exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

lemma value (i) (hi : i ∈ F.G) :
    H.read (point d v i) =
      (H.a ⬝ᵥ point d v i) • ![1,F.param i,F.param i ^ 2] := by
  obtain ⟨h,h'⟩ := H.values i hi
  funext j
  fin_cases j <;> simp [read,h',h] <;> ring

lemma weight_ne (i) (hi : i ∈ F.G) : H.a ⬝ᵥ point d v i ≠ 0 := by
  intro e
  apply F.R.nonzero i
  apply H.bijective.1
  rw [H.value _ hi,e,zero_smul,map_zero]

end Chain

lemma parameter_iff {i j} (hi : i ∈ F.G) (hj : j ∈ F.G) :
    F.param i = F.param j ↔ point d v j ∈ K ∙ point d v i := by
  constructor
  · intro e
    rw [F.line_iff i hi,e,← F.line_iff j hj]
    exact Submodule.mem_span_singleton_self _
  intro h
  obtain ⟨H⟩ := F.chain
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp h
  apply mul_right_cancel₀ (H.weight_ne j hj)
  rw [← (H.values j hj).1,← ht,dotProduct_smul,dotProduct_smul,(H.values i hi).1,
    smul_eq_mul,smul_eq_mul,mul_left_comm]

end Pair

end
end MatrixAlgebras.R017773.CubicCode

