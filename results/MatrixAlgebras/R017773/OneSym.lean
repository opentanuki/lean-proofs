import MatrixAlgebras.R017773.Joint

/-!
The large second-conductor case. A nonzero singular joint symmetrizer
must have rank one. It excludes invertible symmetrizers and determines
the direction of every other singular one.
-/
namespace MatrixAlgebras.R017773.Joint
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
variable {d : SquareAlgorithm K r} {v : Vec 3 K}

lemma normalize {x : Vec 3 K} (hx : x ≠ 0) : ∃ u : Vec 3 K, u ⬝ᵥ x = 1 := by
  obtain ⟨i,hi⟩ := nonzero_coord hx
  exact ⟨Pi.single i (x i)⁻¹,by rw [single_dotProduct,inv_mul_cancel₀ hi]⟩

lemma row_sym {x s : Vec 3 K} (h : Sym d v (vecMulVec x s))
    {u : Vec 3 K} (hu : u ⬝ᵥ x = 1) (B : ↥(Z d v)) (w z : Vec 3 K) :
    s ⬝ᵥ X d v z B w = (s ⬝ᵥ X d v u B w) * (z ⬝ᵥ x) := by
  have he := h B w u z
  rwa [Frame.outer_mulVec,Frame.outer_mulVec,dotProduct_smul,dotProduct_smul,hu,
    smul_eq_mul,mul_one,smul_eq_mul] at he

lemma bijective {T : Mat K} (h : ¬ Singular T) : Function.Bijective T.vecMulLinear := by
  have inj : Function.Injective T.vecMulLinear := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u hu
    exact by_contra fun hn => h ⟨u,hn,hu⟩
  exact ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩

lemma must_singular (high : Wide d v) {x s : Vec 3 K} (hx : x ≠ 0) (hs : s ≠ 0)
    (symm : Sym d v (vecMulVec x s)) {T : Mat K} (ht : Sym d v T) : Singular T := by
  by_contra inv
  have bij := bijective inv
  obtain ⟨u,hu⟩ := normalize hx
  obtain ⟨z,hz⟩ := bij.2 s
  change z ᵥ* T = s at hz
  have nz : z ≠ 0 := fun e => hs (hz.symm.trans (by rw [e,zero_vecMul]))
  have inj : Function.Injective T.mulVecLin := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro y hy
    funext i
    obtain ⟨a,ha⟩ := bij.2 (Pi.single i 1)
    change a ᵥ* T = Pi.single i 1 at ha
    have he := dotProduct_mulVec a T y
    change T *ᵥ y = 0 at hy
    rw [ha,hy,dotProduct_zero,single_dotProduct,one_mul] at he
    exact he.symm
  obtain ⟨p,hp⟩ := LinearMap.injective_iff_surjective.mp inj x
  have np : p ≠ 0 := fun e => hx (hp.symm.trans (by rw [e,map_zero]))
  obtain ⟨B,w,hout⟩ := high z nz p np
  apply hout
  apply Submodule.mem_span_singleton.mpr
  refine ⟨s ⬝ᵥ X d v u B w,inj ?_⟩
  rw [map_smul,hp]
  funext i
  have he := ht B w z (Pi.single i 1)
  rw [dotProduct_mulVec,hz,row_sym symm hu,single_dotProduct,one_mul,single_dotProduct,
    one_mul] at he
  exact he

lemma proportional (high : Wide d v) (full : Spanning d v)
    {x s : Vec 3 K} (hx : x ≠ 0) (hs : s ≠ 0)
    (symm : Sym d v (vecMulVec x s)) {T : Mat K} (ht : Sym d v T) :
    T ∈ K ∙ vecMulVec x s := by
  by_cases zero : T = 0
  · rw [zero]; exact Submodule.zero_mem _
  obtain ⟨y,t,hy,ht',rfl⟩ := rank_one d v high ht (must_singular high hx hs symm ht) zero
  obtain ⟨u,hu⟩ := normalize hx
  obtain ⟨z,hz⟩ := normalize hy
  obtain ⟨p,hp,hx',hy'⟩ := common_kernel (Placement.row x) (Placement.row y)
  have hpx : p ⬝ᵥ x = 0 := (dotProduct_comm _ _).trans hx'
  have hpy : p ⬝ᵥ y = 0 := (dotProduct_comm _ _).trans hy'
  have hs' (B w) : s ⬝ᵥ X d v p B w = 0 := by rw [row_sym symm hu,hpx,mul_zero]
  have ht'' (B w) : t ⬝ᵥ X d v p B w = 0 := by rw [row_sym ht hz,hpy,mul_zero]
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (row_line d v high hp hs hs' ht'')
  obtain ⟨a,B,w,ha⟩ := full _ ht'
  rw [row_sym ht hz] at ha
  have nz := (mul_ne_zero_iff.mp ha).1
  have line : y ∈ K ∙ x := by
    apply Extras.vector_in_line hx
    intro l hl
    apply (mul_eq_zero.mp (show (c • s ⬝ᵥ X d v z B w) * (l ⬝ᵥ y) = 0 from ?_)).resolve_left nz
    rw [← row_sym ht hz,smul_dotProduct,row_sym symm hu,hl,mul_zero,smul_zero]
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp line
  exact Submodule.mem_span_singleton.mpr ⟨c*b,by rw [vecMulVec_smul,smul_vecMulVec,mul_smul]⟩

theorem singular_of_two [IsAlgClosed K] (F : Submodule K (Mat K))
    (two : 2 ≤ Module.finrank K F) : ∃ T ∈ F, T ≠ 0 ∧ Singular T := by
  have hne : F ≠ ⊥ := by
    intro e
    rw [e,finrank_bot] at two
    omega
  obtain ⟨T,ht,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  by_cases sing : Singular T
  · exact ⟨T,ht,hn,sing⟩
  obtain ⟨Y,hy,hout⟩ : ∃ Y ∈ F, Y ∉ K ∙ T := by
    by_contra! h
    have le := Submodule.finrank_mono (show F ≤ K ∙ T from fun y => h y)
    rw [finrank_span_singleton hn] at le
    omega
  let e := LinearEquiv.ofBijective T.vecMulLinear (bijective sing)
  let A := e.symm.toLinearMap.comp Y.vecMulLinear
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue A
  obtain ⟨u,hu⟩ := hc.exists_hasEigenvector
  refine ⟨Y - c • T,F.sub_mem hy (F.smul_mem _ ht),?_,
    u,(Module.End.hasEigenvector_iff.mp hu).2,?_⟩
  · exact fun eq => hout (Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp eq).symm⟩)
  have he : e.symm (Y.vecMulLinear u) = c • u := hu.apply_eq_smul
  have he' := congrArg e he
  rw [LinearEquiv.apply_symm_apply,map_smul] at he'
  rw [vecMul_sub,vecMul_smul,sub_eq_zero]
  exact he'

theorem at_most_one [IsAlgClosed K] (high : Wide d v) (full : Spanning d v) :
    Module.finrank K (E d v) ≤ 1 := by
  by_contra! h
  obtain ⟨T,ht,hn,hs⟩ := singular_of_two (E d v) h
  have le : E d v ≤ K ∙ T := by
    obtain ⟨x,s,hx,hs',rfl⟩ := rank_one d v high (sym d v ht) hs hn
    exact fun _ hy => proportional high full hx hs' (sym d v ht) (sym d v hy)
  exact h.not_ge ((Submodule.finrank_mono le).trans (finrank_span_singleton hn).le)

theorem single (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0)
    (one : Module.finrank K (E d v) ≤ 1) (pos : 1 ≤ Module.finrank K (D d v)) :
    Near.Single d v := by
  obtain ⟨P⟩ := Near.basis d v hv
  have ne : D d v ≠ ⊥ := by
    intro h
    have z := Submodule.finrank_eq_zero.mpr h
    omega
  obtain ⟨C,hC,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
  have exists_label : ∃ i ∈ P.S, gamma d i (C a) ≠ 0 := by
    by_contra! zero
    exact ha (P.detect _ (conductor hv hp hC (subset_univ _) a) zero)
  obtain ⟨i,hi,_⟩ := exists_label
  exact P.lone hv hp hC hn i fun j hj _ => card_le_one.mp (P.card.le.trans one) j hj i hi

section
variable {F : Type*} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F] [IsAlgClosed F]
variable {d : SquareAlgorithm F r} {v : Vec 3 F}

theorem z_three (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0) (cov : Covers d v)
    (hs : Quadrics.Stable d v) (high : 3 ≤ Module.finrank F (Z d v)) :
    Module.finrank F (E d v) ≤ 1 :=
  at_most_one (wide d v hv hp cov high) (spanning d v hv hp cov hs (by omega))

theorem second_small (size : r ≤ 20) (hv : v ≠ 0) (hp : ∀ i, point d v i ≠ 0)
    (cov : Covers d v) (hs : Quadrics.Stable d v) : Module.finrank F (Z d v) ≤ 2 := by
  by_contra! h
  have h₁ := z_three hv hp cov hs h
  have h₂ := ZThree.upper d v hs hv hp cov
  have h₃ := Nineteen.first_le d v hv hp
  have h₄ := TwoConductors.bound d v
  omega
end

end
end MatrixAlgebras.R017773.Joint

