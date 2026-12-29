import MatrixAlgebras.R017773.PairLines

/-!
Six pivot labels in a planar first-conductor support.
-/
namespace MatrixAlgebras.R017773.PlaneSpace
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.Joint
open MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Internal
set_option Elab.async false
noncomputable section
variable {K : Type*} [Field K]
variable {d : SquareAlgorithm K 21} {v : Vec 3 K}
variable {G J : Support 21}

structure Basis (d : SquareAlgorithm K 21) (G J : Support 21) : Prop where
  sub : J ⊆ G
  size : J.card = 6
  ind : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → U d j ∉ K ∙ U d i
  zero : ∀ M, Supported d G M → ∀ B : Mat K, (∀ z, M *ᵥ (B *ᵥ z) = 0) →
    (∀ i ∈ G \ J, beta d B i * gamma d i M = 0) → ∀ i ∈ G, beta d B i * gamma d i M = 0

def form (d : SquareAlgorithm K 21) (p q : Vec 3 K) (i : Fin 21) :
    (Vec 3 K × Vec 3 K) →ₗ[K] K where
  toFun z := b d p i z.1 + b d q i z.2
  map_add' x y := by simp only [b, Prod.fst_add, Prod.snd_add, mulVec_add,dotProduct_add]; abel
  map_smul' c x := by
    simp only [b,Prod.smul_fst,Prod.smul_snd,mulVec_smul,dotProduct_smul,smul_add,RingHom.id_apply]

lemma eval (p q : Vec 3 K) {M} (hm : Supported d G M) (B : Mat K) (z : Vec 3 K × Vec 3 K) :
    (∑ i ∈ G, form d p q i z * (beta d B i * gamma d i M)) =
      p ⬝ᵥ (M *ᵥ (B *ᵥ z.1)) + q ⬝ᵥ (M *ᵥ (B *ᵥ z.2)) := by
  rw [← Internal.pair hm,← Internal.pair hm,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [form,LinearMap.coe_mk,AddHom.coe_mk]; ring

theorem basis (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0)
    {C : Triple K} (hc : C ∈ D d v) (many : ¬ TwoDirections d v C)
    (g : G = support d C) : ∃ J, Basis d G J := by
  obtain ⟨i,hi,j,hj,nj⟩ : ∃ i ∈ G, ∃ j ∈ G, point d v j ∉ K ∙ point d v i := by
    by_contra! no
    apply many
    rw [TwoDirections,← g]
    by_cases h : G.Nonempty
    · obtain ⟨i,hi⟩ := h
      exact ⟨_,0,fun j hj => Or.inl (no i hi j hj)⟩
    exact ⟨0,0,fun k hk => (h ⟨k,hk⟩).elim⟩
  obtain ⟨q,qi,qj⟩ := Conductor.dual (hp i) nj
  obtain ⟨p,pj,pi⟩ := Conductor.dual (hp j) (fun h => nj (Extras.reverse_line (hp i) h))
  have inj (z) (zero : ∀ k ∈ G, form d p q k z = 0) : z = 0 := by
    have key (y : Vec 3 K) (k) (hk : k ∈ G) :
        ((y ⬝ᵥ z.1) • p + (y ⬝ᵥ z.2) • q) ⬝ᵥ point d v k = 0 := by
      apply coordinate hv hc k (g ▸ hk)
      intro M hM
      funext a
      have he := eval p q (M := M) (G := G) (g.symm ▸ hM)
        (vecMulVec (Pi.single a 1) y) z
      rw [sum_eq_zero (fun i hi => by rw [zero i hi,zero_mul]),Frame.outer_mulVec,
        Frame.outer_mulVec,mulVec_smul,mulVec_smul,dotProduct_smul,dotProduct_smul,
        dotProduct_mulVec,dotProduct_mulVec,dotProduct_single_one,dotProduct_single_one] at he
      rw [add_vecMul,smul_vecMul,smul_vecMul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
      exact he.symm
    apply Prod.ext
    · funext a
      simpa [add_dotProduct,smul_dotProduct,pi,qi,single_dotProduct] using
        key (Pi.single a 1) i hi
    · funext a
      simpa [add_dotProduct,smul_dotProduct,pj,qj,single_dotProduct] using
        key (Pi.single a 1) j hj
  obtain ⟨J,sub,n,e,he⟩ := exists_eval_basis_in _ _ inj
  have unit (k) (hk : k ∈ J) :
      ∃ z, ∀ l ∈ J, form d p q l z = if l = k then 1 else 0 := by
    obtain ⟨z,hz⟩ := e.surjective (Pi.single ⟨k,hk⟩ 1)
    exact ⟨z,fun l hl => by rw [← he z ⟨l,hl⟩,hz]; simp [Pi.single_apply,Subtype.ext_iff]⟩
  refine ⟨J,sub,by simpa [Module.finrank_prod,Vec] using n,?_,?_⟩
  · intro k hk l hl ne mem
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp mem
    obtain ⟨z,hz⟩ := unit l hl
    have eq : form d p q l z = t * form d p q k z := by
      simp only [form,LinearMap.coe_mk,AddHom.coe_mk,b,← ht,smul_mulVec,dotProduct_smul,
        smul_eq_mul,mul_add]
    simp [hz l hl,hz k hk,ne] at eq
  intro M hm B hz out k hk
  by_cases kin : k ∈ J
  · obtain ⟨z,hz'⟩ := unit k kin
    have eq := eval p q hm B z
    rw [← sum_subset sub (fun i hi hni => by rw [out i (mem_sdiff.mpr ⟨hi,hni⟩),mul_zero]),
      hz,hz,dotProduct_zero,dotProduct_zero,add_zero,sum_eq_single_of_mem k kin,
      hz' k kin,ite_eq_left rfl,one_mul] at eq
    · exact eq
    intro l hl hlk
    rw [hz' l hl,ite_eq_right hlk,zero_mul]
  exact out k (mem_sdiff.mpr ⟨hk,kin⟩)

variable {s : Vec 3 K} {C : Triple K}

structure SingleRow (d : SquareAlgorithm K 21) (v s : Vec 3 K) (C : Triple K)
    (G J : Support 21) : Prop extends Basis d G J where
  hp : ∀ i, point d v i ≠ 0
  hc : C ∈ D d v
  g : G = support d C
  many : ¬ TwoDirections d v C
  cap : G.card ≤ 8
  hs : s ≠ 0
  kill : ∀ u z, s ⬝ᵥ z = 0 → combine (C := C) u *ᵥ z = 0
  no : ¬ (parts (cycle d) 1).Nonempty

variable (P : SingleRow d v s C G J)

include P

lemma transfer (u : Vec 3 K) (B : Mat K)
    (hb : ∀ z, s ⬝ᵥ (B *ᵥ z) = 0)
    (zero : ∀ i ∈ G \ J, beta d B i = 0 ∨ u ⬝ᵥ point d v i = 0)
    (i) (hi : i ∈ G) (ui : u ⬝ᵥ point d v i ≠ 0) : beta d B i = 0 := by
  let M := combine (C := C) u
  have hz (k) (hk : k ∈ G) : gamma d k M = 0 ↔ u ⬝ᵥ point d v k = 0 :=
    combine_eval P.hp P.hc _ _ (P.g ▸ hk)
  have supp : Supported d G M := by
    intro j hj
    change gammaForm d j (∑ a, u a • C a) = 0
    rw [map_sum]
    exact sum_eq_zero fun a _ => by
      rw [map_smul,show gammaForm d j (C a) = 0 from
        on_support d C a j (by rwa [← P.g]),smul_zero]
  apply (mul_eq_zero.mp (P.zero M supp B (fun z => P.kill u _ (hb z)) ?_ _ hi)).resolve_right
    ((hz i hi).not.mpr ui)
  intro k hk
  exact mul_eq_zero.mpr ((zero k hk).imp_right ((hz k (mem_sdiff.mp hk).1).mpr))

lemma force [Infinite K] (u : Vec 3 K)
    (zero : ∀ i ∈ G \ J, u ⬝ᵥ point d v i = 0)
    (i) (hi : i ∈ G) : u ⬝ᵥ point d v i = 0 := by
  classical
  by_contra hn
  let M := combine (C := C) u
  let I := G.filter fun k => u ⬝ᵥ point d v k ≠ 0
  have eq (k) : k ∈ I ↔ gamma d k M ≠ 0 := by
    rw [show I = _ from rfl,mem_filter]
    by_cases hk : k ∈ G
    · rw [and_iff_right hk]
      exact (combine_eval P.hp P.hc u k (P.g ▸ hk)).not.symm
    have he : gamma d k M = 0 := by
      change gammaForm d k (∑ a, u a • C a) = 0
      rw [map_sum]
      exact sum_eq_zero fun a _ => by
        rw [map_smul,show gammaForm d k (C a) = 0 from
          on_support d C a k (by rwa [← P.g]),smul_zero]
    simp [hk,he]
  have nz : M ≠ 0 := by
    have h := (eq i).mp (mem_filter.mpr ⟨hi,hn⟩)
    exact fun e => h (by simp [e,gamma])
  have supp : IsSupport (cycle d) M I := by
    intro k
    simpa [gamma,beta] using eq k
  obtain ⟨L,sub,n⟩ := exists_subset_card_eq (slice_weight _ _ _ supp nz)
  apply P.no
  refine ⟨L,TripleRigidity.rows (d := cycle d) P.hs L n ?_⟩
  intro k hk z hz
  obtain ⟨kg,uk⟩ := mem_filter.mp (sub hk)
  rw [cycle_U]
  funext a
  have he := transfer P u (vecMulVec z (Pi.single a 1))
    (fun w => by rw [Frame.outer_mulVec,dotProduct_smul,hz,smul_zero])
    (fun l hl => Or.inr (zero l hl)) k kg uk
  rw [Frame.eval_row,← dotProduct_mulVec,single_dotProduct,one_mul] at he
  exact he

theorem extras [Infinite K] :
    ∃ i j, i ≠ j ∧ G \ J = {i,j} ∧ G.card = 8 ∧ point d v j ∉ K ∙ point d v i := by
  have find (i) : ∃ j ∈ G \ J, point d v j ∉ K ∙ point d v i := by
    by_contra! no
    apply P.many
    refine ⟨point d v i,0,fun k hk => Or.inl ?_⟩
    apply Extras.vector_in_line (P.hp i)
    intro u hu
    apply force P u _ k (P.g.symm ▸ hk)
    intro j hj
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (no j hj)
    rw [← hc,dotProduct_smul,hu,smul_zero]
  obtain ⟨i,hi,_⟩ := find 0
  obtain ⟨j,hj,out⟩ := find i
  have ne : i ≠ j := fun h => out (h ▸ Submodule.mem_span_singleton_self _)
  have sub : ({i,j} : Support 21) ⊆ G \ J := insert_subset hi (singleton_subset_iff.mpr hj)
  have h := card_le_card sub
  have c := P.cap
  rw [card_sdiff_of_subset P.sub,P.size,card_pair ne] at h
  exact ⟨i,j,ne,(eq_of_subset_of_card_le sub (by
    rw [card_sdiff_of_subset P.sub,P.size,card_pair ne]; omega)).symm,by omega,out⟩

end
end MatrixAlgebras.R017773.PlaneSpace

