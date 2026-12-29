import MatrixAlgebras.R017773.UnsupportedGeneric

/-!
A triple on a single row line always supports an atom. This proof
uses only the two-dimensional conductor estimates of the rectangular
model and the projected rank bounds at eighteen surviving labels.
-/
namespace MatrixAlgebras.R017773.TripleRigidity
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Unsupported
set_option Elab.async false
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable {I G : Support 21} {P Q R : Setup d s}

lemma span (ne : Q.v ∉ K ∙ P.v) (z : Vec 3 K) (hz : s ⬝ᵥ z = 0) :
    ∃ a b : K, z = a • P.v + b • Q.v := by
  obtain ⟨t,ht⟩ := Joint.normalize P.ns
  exact OneWord.decompose (u := t) (by rw [dotProduct_comm,ht]; exact one_ne_zero)
    P.sv Q.sv P.nv ne hz

lemma scales (hp : Repeat P I G) (hq : Repeat Q I G) (hr : Repeat R I G)
    (ne : Q.v ∉ K ∙ P.v) (rp : R.v ∉ K ∙ P.v) (rq : R.v ∉ K ∙ Q.v)
    {j} (hj : j ∈ G) (ny : point d Q.v j ∉ K ∙ point d P.v j)
    (i) (hi : i ∈ G) : ∃ t : K, ∀ z, s ⬝ᵥ z = 0 → U d i *ᵥ z = t • (U d j *ᵥ z) := by
  obtain ⟨p,hp'⟩ := Submodule.mem_span_singleton.mp (hp.parallel i hi j hj)
  obtain ⟨q,hq'⟩ := Submodule.mem_span_singleton.mp (hq.parallel i hi j hj)
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (hr.parallel i hi j hj)
  obtain ⟨a,b,he⟩ := span ne R.v R.sv
  have na : a ≠ 0 := fun h => rq (Submodule.mem_span_singleton.mpr ⟨b,by rw [he,h,zero_smul,zero_add]⟩)
  have nb : b ≠ 0 := fun h => rp (Submodule.mem_span_singleton.mpr ⟨a,by rw [he,h,zero_smul,add_zero]⟩)
  have nx := P.active j (mem_sdiff.mp (hp.sub hj)).1
  have nz := Q.active j (mem_sdiff.mp (hq.sub hj)).1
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

variable [Infinite K]

theorem atom (hs : s ≠ 0) (size : (retained d s).card = 18) :
    (retained d s)ᶜ ∈ parts d 1 := by
  by_contra none
  obtain ⟨I,G,P,Q,R,hp,hq,hr,ne,rp,rq⟩ := samples hs size none
  obtain ⟨M⟩ := hp.erase
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < G.card by rw [hp.three]; decide)
  by_cases hy : point d Q.v j ∈ K ∙ point d P.v j
  · apply RectCut.no_three P M (P.active j (mem_sdiff.mp (hp.sub hj)).1)
      hp.size hp.sub hp.three
    intro i hi z hz
    obtain ⟨a,b,rfl⟩ := span ne z hz
    rw [mulVec_add,mulVec_smul,mulVec_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ a (hp.parallel i hi j hj))
      (Submodule.smul_mem _ b (Submodule.mem_span_singleton_trans (hq.parallel i hi j hj) hy))
  · exact RectCut.no_proportional M P hp.size hp.sub hp.three j
      (scales hp hq hr ne rp rq hj hy)

theorem rows (hs : s ≠ 0) (I : Support 21) (size : I.card = 3)
    (line : ∀ i ∈ I, ∀ z, s ⬝ᵥ z = 0 → U d i *ᵥ z = 0) :
    I ∈ parts d 1 := by
  have sub : I ⊆ (retained d s)ᶜ := by
    intro i hi
    apply mem_compl.mpr
    intro h
    obtain ⟨z,hz,ne⟩ := (retained_iff i).mp h
    exact ne (line i hi z hz)
  have h := card_le_card sub
  have n := Line.eighteen d le_rfl hs
  have eq : (retained d s).card = 18 := by
    have c : (retained d s).card + (retained d s)ᶜ.card = 21 := by simp
    omega
  rw [eq_of_subset_of_card_le sub (by rw [card_compl,Fintype.card_fin,eq,size])]
  exact atom hs eq

theorem columns (hs : s ≠ 0) (I : Support 21) (size : I.card = 3)
    (line : ∀ i ∈ I, ∀ z, U d i *ᵥ z ∈ K ∙ s) : I ∈ parts d 2 := by
  let d' := Few.flip (cycle d)
  have he : parts d' 1 = parts d 2 := Few.flip_source (cycle d)
  rw [← he]
  apply rows hs I size
  intro i hi z hz
  have eq : U d' i = (U d i)ᵀ := by
    change (W (cycle d) i)ᵀ = _
    rw [cycle_W]
  rw [eq,Matrix.mulVec_transpose]
  funext b
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (line i hi (Pi.single b 1))
  have zero : z ⬝ᵥ (U d i *ᵥ Pi.single b 1) = 0 := by
    rw [← hc,dotProduct_smul,dotProduct_comm,hz,smul_zero]
  rw [dotProduct_mulVec,dotProduct_single_one] at zero
  exact zero

end
end MatrixAlgebras.R017773.TripleRigidity
