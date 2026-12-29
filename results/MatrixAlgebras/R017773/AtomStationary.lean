import MatrixAlgebras.R017773.AtomSym

/-! At second conductor dimension at least two, an independent pair
of words accounts for the full restricted product space. Four common
symmetrizers remain and the first conductor is stationary. -/
namespace MatrixAlgebras.R017773.AtomProjection
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)
set_option synthInstance.maxSize 512

lemma find_two {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (high : 2 ≤ Module.finrank K V) : ∃ z w : V, z ≠ 0 ∧ w ≠ 0 ∧ z ∉ K ∙ w := by
  have : Nontrivial V := Module.finrank_pos_iff.mp (show 0 < Module.finrank K V by omega)
  obtain ⟨w,nw⟩ := exists_ne (0 : V)
  have h : ¬ ∀ z : V, z ∈ K ∙ w := by
    intro all
    have le : Module.finrank K V ≤ 1 := finrank_le_one_iff.mpr
      ⟨w,fun z => Submodule.mem_span_singleton.mp (all z)⟩
    omega
  push Not at h
  obtain ⟨z,hz⟩ := h
  exact ⟨z,w,fun e => hz (e.symm ▸ Submodule.zero_mem _),nw,hz⟩

def Onto : Prop := ∀ Z W, Independent P Z W → Function.Surjective (pair P Z W)

lemma upper (h : Onto P) (hy : Module.finrank K P.Y = 2) :
    Module.finrank K P.Z ≤ 2 := by
  have ne : P.Y ≠ ⊥ := fun e => by rw [e,finrank_bot] at hy; omega
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nv
  by_contra! high
  let _ : AddCommGroup ↥P.Z := Submodule.addCommGroup (R := K) (M := P.SecondDom) P.Z
  let _ : AddCommGroup ↥(P.proj i).ker :=
    Submodule.addCommGroup (R := K) (M := ↥P.Z) (P.proj i).ker
  let _ : Module.Finite K ↥(P.proj i).ker :=
    FiniteDimensional.finiteDimensional_submodule (K := K) (V := ↥P.Z) (P.proj i).ker
  have big : 2 ≤ Module.finrank K (P.proj i).ker := by
    have he := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥P.Z)
      (V₂ := K) (P.proj i)
    have le := Submodule.finrank_le (P.proj i).range
    rw [Module.finrank_self] at le
    omega
  obtain ⟨z,w,nz,nw,ne⟩ := find_two (K := K) (V := ↥(P.proj i).ker) big
  have ind : Independent P z.val w.val := by
    refine ⟨fun e => nz (Subtype.ext e),fun e => nw (Subtype.ext e),fun e => ne ?_⟩
    obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp e
    exact Submodule.mem_span_singleton.mpr ⟨c,Subtype.ext eq⟩
  obtain ⟨⟨u,t⟩,eq⟩ := h z.val w.val ind ⟨v,P.y_le hv⟩
  have e := congrArg (fun f : ↥P.B => f.val i) eq
  change (act P z.val u).val i - (act P w.val t).val i = v i at e
  rw [act_apply,act_apply,show z.val.val.2 i = 0 from z.property,
    show w.val.val.2 i = 0 from w.property,zero_mul,zero_mul,sub_zero] at e
  exact hi e.symm

structure Weak (P Q : Setup d s) where
  Z : ↥P.Z
  W : ↥P.Z
  ind : Independent P Z W
  onto : Function.Surjective (pair P Z W)
  gen : P.Strong
  escapes : Escapes P
  transverse : Q.v ∉ K ∙ P.v
  four : 4 ≤ Module.finrank K (D d P.v)
  u : Vec 3 K
  v : Vec 3 K
  nz : u ≠ 0
  nonparallel : v ∉ K ∙ u
  relation : act P Z u = act P W v

lemma Weak.closed (H : Weak P Q) : Closed P := by
  obtain ⟨t,h₁,h₂⟩ := wide P Q H.escapes H.transverse H.ind H.onto
  have le := sym_le (jointly P Q H.transverse H.onto) h₁ h₂
  have eq : (ProjectedStationary.sum P P.u).range =
      symmetric (operator P Q H.Z) ⊓ symmetric (operator P Q H.W) := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨C,rfl⟩
      exact ⟨common_sym P Q _ _ _,common_sym P Q _ _ _⟩
    rw [LinearMap.finrank_range_of_inj (sum_inj P)]
    exact le.trans H.four
  intro l C
  change ProjectedStationary.sum P l C ∈ (ProjectedStationary.sum P P.u).range
  rw [eq]
  exact ⟨common_sym P Q _ _ _,common_sym P Q _ _ _⟩

variable {X : Support 21} {B : Mat K} (A : AtomData d B X)
variable (P Q : Setup d A.y)

theorem weak [CompleteSpace K] [CharZero K] [IsAlgClosed K]
    (hx : X ∈ parts d 1) (hs : IsSupport d B X) (hp : Rich A P)
    (gen : P.Strong) (st : Stable P Q) (hn : Q.v ∉ K ∙ P.v)
    (high : 2 ≤ Module.finrank K P.Z) : Nonempty (Weak P Q) := by
  have e : Escapes P := fun z => escapes P z (ysmall A P hs (complement A P hx)) hp.1 hp.2
  have onto : Onto P := fun Z W h => (pencil A P Q Z W hx hs hp gen st hn h).1
  have le := upper P onto (RectCut.row_rank A P hx hs)
  obtain ⟨Z,W,nz,nw,ne⟩ := find_two (K := K) (V := ↥P.Z) high
  have ind : Independent P Z W := ⟨nz,nw,ne⟩
  have rel := (pencil A P Q Z W hx hs hp gen st hn ind).2
  have : Nontrivial ↥(Rel P Z W) :=
    Module.finrank_pos_iff.mp (show 0 < Module.finrank K (Rel P Z W) by omega)
  obtain ⟨Y,nY⟩ := exists_ne (0 : ↥(Rel P Z W))
  have f := rel_first P Z W e gen nw Y nY
  refine ⟨⟨Z,W,ind,onto Z W ind,gen,e,hn,?_,Y.val.1,Y.val.2,f,?_,rel_eq P Z W Y⟩⟩
  · have h := P.conductors
    rw [b_five A P hx hs,show P.J.card = 18 by
      rw [complement A P hx,card_compl,Fintype.card_fin,parts_triple d 1 _ hx]] at h
    omega
  intro h
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp h
  exact f (rel_prop P Z W e gen ind (rel_eq P Z W Y) ht.symm)

end
end MatrixAlgebras.R017773.AtomProjection
