import MatrixAlgebras.R017773.AtomException

/-! A pair of coordinates determines all evaluations on the remaining
direction. Its shortened support has at least three labels. -/
namespace MatrixAlgebras.R017773.AtomProjection
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)
open MatrixAlgebras.R017773.AtomGraph
variable {X : Support 21} {B : Mat K} (A : AtomData d B X)
variable {P Q : Setup d A.y} {a t : Vec 3 K}
open MatrixAlgebras.R017773.StationaryRows

lemma Cover.size (C : Cover A P a) (hx : X ∈ parts d 1)
    (nt : t ≠ 0) (ht : RayTest P a t) : 3 ≤ (cell P a).card := by
  by_contra! h
  obtain ⟨u,hu⟩ := RayDimension.unit (ray_ne C.ha)
  rw [dotProduct_comm] at hu
  let G := cell P a
  have step (z : Vec 3 K) (hz : A.y ⬝ᵥ z = 0) :
      (∑ i : G, weights d G u a t z i • V d i.val) = vecMulVec z t := by
    let f := fun i => wt d u z (vecMulVec a t) i • V d i
    change (∑ i : G, f i.val) = _
    rw [sum_coe_sort G f,sum_subset (subset_univ G) (fun i _ hi => ?_)]
    · rw [show ∑ i, f i = _ from contraction d u z a t,hu,one_smul]
    dsimp only [f,wt]
    by_cases h' : i ∈ X
    · rw [A.first ⟨i,h'⟩,Frame.outer_mulVec,hz,zero_smul,dotProduct_zero,zero_mul,zero_smul]
    let j : P.J := ⟨i,by rw [complement A P hx]; exact mem_compl.mpr h'⟩
    have eq : gamma d i (vecMulVec a t) = 0 := not_ne_iff.mp (mt (ht j).mp hi)
    rw [eq,mul_zero,zero_smul]
  let f := (weights d G u a t).comp (row A.y).ker.subtype
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz
    have eq := step z.val z.property
    change weights d G u a t z.val = 0 at hz
    simp only [hz,Pi.zero_apply,zero_smul,sum_const_zero] at eq
    obtain ⟨e,he⟩ := nonzero_coord nt
    exact Subtype.ext (funext fun i =>
      (mul_eq_zero.mp (congrArg (fun M : Mat K => M i e) eq.symm)).resolve_right he)
  have surj : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have hker := LinearMap.finrank_range_add_finrank_ker (row A.y)
    have hr := Submodule.finrank_le (row A.y).range
    have he := LinearMap.finrank_range_of_inj inj
    have hl := Submodule.finrank_le f.range
    simp only [Vec, Module.finrank_fintype_fun_eq_card,Fintype.card_fin,
      Module.finrank_self,Fintype.card_coe] at hker hr he hl ⊢
    change G.card < 3 at h
    omega
  have line (i) (hi : i ∈ G) (v : Vec 3 K) (hz : t ⬝ᵥ v = 0) : V d i *ᵥ v = 0 := by
    obtain ⟨z,hz'⟩ := surj (Pi.single (⟨i,hi⟩ : G) 1)
    have he := step z.val z.property
    change weights d G u a t z.val = _ at hz'
    rw [hz'] at he
    have eq : V d i = vecMulVec z.val t := by simpa [Pi.single_apply,ite_smul] using he
    rw [eq,Frame.outer_mulVec,hz,zero_smul]
  obtain ⟨F,hF,eq,_⟩ := full_atom A hx nt C.ha ht line
  exact C.none A hF eq

variable {k : X} {z v : Vec 3 K}

lemma paired (H : Weak P Q) (hx : X ∈ parts d 1)
    (ha : a ∈ rays P) (nt : t ≠ 0) (seen : Seen P a (vecMulVec a t))
    (hz : A.y ⬝ᵥ z = 1) (diff : residual A P a t k z (pure P v) ≠ 0)
    {w f : Vec 3 K} (tw : t ⬝ᵥ w = 0) (hf : f ⬝ᵥ P.v = 0)
    (zero : gamma d k.val (vecMulVec a t) = 0 ∨ V d k.val *ᵥ w = 0) :
    nullInput A P w f hf ∈ (code P a).ker := by
  let R := residual A P a t k z
  let g := (read P Q t).prod R
  have sur : Function.Surjective g := by
    intro y
    obtain ⟨M,hM⟩ := read_surj H.transverse nt y.1
    let c := (y.2 - R M) / R (pure P v)
    refine ⟨M + c • pure P v, Prod.ext ?_ ?_⟩
    · change read P Q t (M + c • pure P v) = y.1
      rw [map_add,map_smul,hM,read_pure,smul_zero,add_zero]
    change R (M + c • pure P v) = y.2
    have nz : R (pure P v) ≠ 0 := diff
    rw [map_add,map_smul,smul_eq_mul,show c = _ from rfl,div_mul_cancel₀ _ nz,add_sub_cancel]
  have le : rank P a ≤ Module.finrank K (K × K) := by
    rw [Module.finrank_prod,Module.finrank_self]
    exact H.two a
  have sub : (code P a).ker ≤ g.ker := by
    intro M hM
    exact Prod.ext (readable Q (ray_ne ha) seen hM) (residual_eq A k hz seen hx hM)
  apply equal_kernel le sur sub
  apply Prod.ext
  · change t ⬝ᵥ (vecMulVec w f *ᵥ Q.v) = 0
    rw [Frame.outer_mulVec,dotProduct_smul,tw,smul_zero]
  change (A.u k ⬝ᵥ a) * (t ⬝ᵥ (vecMulVec w f *ᵥ z)) -
    gamma d k.val (vecMulVec a t) * beta d (vecMulVec w f) k.val = 0
  rw [Frame.outer_mulVec,dotProduct_smul,tw,smul_zero,mul_zero,
    Frame.eval_row,← dotProduct_mulVec]
  rcases zero with h | h <;> simp [h]

lemma Cover.nonzero (C : Cover A P a) (H : Weak P Q) (hx : X ∈ parts d 1)
    (hs : IsSupport d B X) (clean : Clean P) (nt : t ≠ 0)
    (ht : RayTest P a t) (seen : Seen P a (vecMulVec a t))
    (hz : A.y ⬝ᵥ z = 1) (diff : residual A P a t k z (pure P v) ≠ 0) :
    t ⬝ᵥ A.x ≠ 0 := by
  intro h
  have gamma0 : gamma d k.val (vecMulVec a t) = 0 := by
    have he := scaled_gamma d (A.last k) a t
    rw [h,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left ((hs k.val).mp k.property)
  have line (i) (hi : i ∈ cell P a) (w) (tw : t ⬝ᵥ w = 0) : V d i *ᵥ w = 0 :=
    restore A H hx hs clean C.ha nt ht seen ∅ (fun _ hw _ _ hf =>
      paired A H hx C.ha nt seen hz diff hw hf (.inl gamma0)) i hi w tw (by simp)
  obtain ⟨F,hF,eq,_⟩ := full_atom A hx nt C.ha ht line
  exact C.none A hF eq

end
end MatrixAlgebras.R017773.AtomProjection
