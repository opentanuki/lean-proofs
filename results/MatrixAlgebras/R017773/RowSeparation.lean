import MatrixAlgebras.R017773.TransverseCut
import MatrixAlgebras.R017773.RectLine
/-! Existence of separated samples by interpolation at three
distinct points of the projection line. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness MatrixAlgebras.R017773.RectCut
set_option Elab.async false
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {X : Support 21} {B : Mat K}
variable (A : AtomData d B X) (P : Setup d A.y) {x a : Vec 3 K}

theorem no_line (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (nz : P.rows x ≠ 0) (ha : a ≠ 0)
    (gone : ∀ i ∈ classLabels P x, Gone d A.y a i) : False := by
  obtain ⟨five,w,nw,out⟩ := cost_line A P hs hx nz ha gone
  obtain ⟨⟨f,fw,fx,ft⟩,g,gw,gx⟩ := row_forms A P hs hx nz ha five nw out
  obtain ⟨u,ua⟩ := Joint.normalize ha
  obtain ⟨m,my⟩ := Joint.normalize A.y_ne
  let H : Cage A P x a :=
    ⟨hs,hx,nz,ha,gone,five,w,nw,out,f,fw,fx,ft,g,gw,gx,u,ua,m,(dotProduct_comm _ _).trans my⟩
  obtain ⟨l,hl,lx,lt⟩ := common_kernel (row A.x) (row x)
  rw [Placement.row_apply,dotProduct_comm] at lx lt
  have h := Transverse.seven hl nw (flat_row A P hs hx nz five lx lt) (by
    intro i hi
    rw [cycle_W,cycle_U]
    rcases mem_union.mp hi with h | h
    · exact H.old_kernel ⟨i,h⟩
    · exact H.row_kernel i h)
  rw [card_union_of_disjoint (disjoint_row A P hx x),parts_triple _ _ _ hx,five] at h
  omega

section
variable {s : Vec 3 K} {G : Support 21} {P Q R : Setup d s}
open TripleRigidity

structure Coincident (P : Setup d s) (G : Support 21) : Prop where
  sub : G ⊆ P.J
  source : ∃ x, P.rows x ≠ 0 ∧ G = classLabels P x
  parallel : ∀ i ∈ G, ∀ j ∈ G, point d P.v i ∈ K ∙ point d P.v j

lemma coincide (hp : Coincident P G) (hq : Coincident Q G) (hr : Coincident R G)
    (ne : Q.v ∉ K ∙ P.v) (rp : R.v ∉ K ∙ P.v) (rq : R.v ∉ K ∙ Q.v)
    {j} (hj : j ∈ G) (ny : point d Q.v j ∉ K ∙ point d P.v j)
    (i) (hi : i ∈ G) : ∃ t : K, ∀ z, s ⬝ᵥ z = 0 → U d i *ᵥ z = t • (U d j *ᵥ z) := by
  obtain ⟨p,hp'⟩ := Submodule.mem_span_singleton.mp (hp.parallel i hi j hj)
  obtain ⟨q,hq'⟩ := Submodule.mem_span_singleton.mp (hq.parallel i hi j hj)
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (hr.parallel i hi j hj)
  obtain ⟨a,b,he⟩ := span ne R.v R.sv
  have na : a ≠ 0 := fun h => rq (Submodule.mem_span_singleton.mpr ⟨b,by rw [he,h,zero_smul,zero_add]⟩)
  have nb : b ≠ 0 := fun h => rp (Submodule.mem_span_singleton.mpr ⟨a,by rw [he,h,zero_smul,add_zero]⟩)
  have nx := P.active j (hp.sub hj)
  have nz := Q.active j (hq.sub hj)
  obtain ⟨l,ly,lx⟩ := Conductor.dual nz (fun h => ny (Extras.reverse_line nx h))
  obtain ⟨m,mx,my⟩ := Conductor.dual nx ny
  unfold point at hp' hq' ht ly lx mx my
  rw [he,mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul,mulVec_smul,
    ← hp',← hq'] at ht
  have tp : t = p := by
    have e := congrArg (fun v => l ⬝ᵥ v) ht
    simp only [dotProduct_add,dotProduct_smul,ly,lx,smul_eq_mul,mul_zero,add_zero,mul_one] at e
    exact mul_right_cancel₀ na (e.trans (mul_comm a p))
  have tq : t = q := by
    have e := congrArg (fun v => m ⬝ᵥ v) ht
    simp only [dotProduct_add,dotProduct_smul,mx,my,smul_eq_mul,mul_zero,zero_add,mul_one] at e
    exact mul_right_cancel₀ nb (e.trans (mul_comm b q))
  refine ⟨t,fun z hz => ?_⟩
  obtain ⟨c,e,rfl⟩ := span ne z hz
  rw [mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul,mulVec_smul,
    ← hp',← hq',← tp,← tq,smul_add,smul_comm c t,smul_comm e t]


end

lemma exists_strong_sep (hx : X ∈ parts d 1) (hs : IsSupport d B X) :
    ∃ P : Setup d A.y, P.Strong ∧ Separated P := by
  classical
  by_contra! no
  obtain ⟨G,P,Q,R,hp,hq,hr,ne,rp,rq⟩ := Unsupported.many A.y_ne
    (d := d) Coincident (by
      intro P strong
      have h := no P strong
      unfold Separated at h
      push Not at h
      obtain ⟨x,nz,a,na,h⟩ := h
      have on (i) (hi : i ∈ classLabels P x) : point d P.v i ∈ K ∙ a :=
        h ⟨i,class_sub _ hi⟩ ((class_iff _ (⟨i,class_sub _ hi⟩ : P.J)).mp hi)
      exact ⟨_,class_sub x,⟨x,nz,rfl⟩,fun i hi j hj => Submodule.mem_span_singleton_trans
        (on _ hi) (Extras.reverse_line (P.active j (class_sub _ hj)) (on _ hj))⟩)
  obtain ⟨x,nz,rfl⟩ := hp.source
  have five := at_least_five A P hs hx nz
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (classLabels P x).card by omega)
  by_cases hy : point d Q.v j ∈ K ∙ point d P.v j
  · apply no_line A P hx hs nz (P.active j (hp.sub hj))
    intro i hi z hz
    obtain ⟨a,b,rfl⟩ := TripleRigidity.span ne z hz
    rw [mulVec_add,mulVec_smul,mulVec_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ a (hp.parallel i hi j hj))
      (Submodule.smul_mem _ b (Submodule.mem_span_singleton_trans (hq.parallel i hi j hj) hy))
  · exact no_repeat A P hx (x := x) (by omega) j (coincide hp hq hr ne rp rq hj hy)

theorem exists_sep (hx : X ∈ parts d 1) (hs : IsSupport d B X) :
    ∃ P : Setup d A.y, Separated P := by
  obtain ⟨P,_,sep⟩ := exists_strong_sep A hx hs
  exact ⟨P,sep⟩

end
end MatrixAlgebras.R017773.RayDimension

