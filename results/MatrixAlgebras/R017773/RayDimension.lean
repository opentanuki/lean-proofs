import MatrixAlgebras.R017773.ShortTotal

/-! Two independent test rows at the same column require five
shortened labels. The contributions at the three removed labels
depend on one scalar, giving an injective map out of a hyperplane
in the direct sum of the two three-dimensional source spaces. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.StationaryRows
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21}
variable {X G : Support 21} {B : Mat K}
variable (A : AtomData d B X) (r t : Vec 3 K)

def defect : Vec 3 K × Vec 3 K →ₗ[K] K :=
  ((r ⬝ᵥ A.x) • ((row A.y).comp (LinearMap.fst _ _ _))) +
    ((t ⬝ᵥ A.x) • ((row A.y).comp (LinearMap.snd _ _ _)))

lemma five : 5 ≤ Module.finrank K (defect A r t).ker := by
  have h := LinearMap.finrank_range_add_finrank_ker (defect A r t)
  have le := Submodule.finrank_le (defect A r t).range
  rw [Module.finrank_self] at le
  rw [Module.finrank_prod,show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at h
  omega

variable {a u : Vec 3 K}

lemma vanish (hs : IsSupport d B X) (z : ↥(defect A r t).ker)
    (i : Fin 21) (hi : i ∈ X) :
    wt d u z.val.1 (vecMulVec a r) i + wt d u z.val.2 (vecMulVec a t) i = 0 := by
  let k : X := ⟨i,hi⟩
  have he : (r ⬝ᵥ A.x) * (A.y ⬝ᵥ z.val.1) + (t ⬝ᵥ A.x) * (A.y ⬝ᵥ z.val.2) = 0 :=
    z.property
  have hr := scaled_gamma d (A.last k) a r
  have ht := scaled_gamma d (A.last k) a t
  apply mul_left_cancel₀ ((hs _).mp hi)
  rw [mul_zero,wt,wt,show U d i = _ from A.first k,Frame.outer_mulVec,Frame.outer_mulVec,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  change beta d B k.val * (_ * gamma d k.val _ + _ * gamma d k.val _) = _
  calc
    _ = (u ⬝ᵥ A.z k) * ((A.y ⬝ᵥ z.val.1) * (beta d B k.val * gamma d k.val (vecMulVec a r))
        + (A.y ⬝ᵥ z.val.2) * (beta d B k.val * gamma d k.val (vecMulVec a t))) := by ring
    _ = (u ⬝ᵥ A.z k) * (A.u k ⬝ᵥ a) *
        ((r ⬝ᵥ A.x) * (A.y ⬝ᵥ z.val.1) + (t ⬝ᵥ A.x) * (A.y ⬝ᵥ z.val.2)) := by rw [hr,ht]; ring
    _ = 0 := by rw [he,mul_zero]

def Here (d : SquareAlgorithm K 21) (X G : Support 21) (a t : Vec 3 K) : Prop :=
  ∀ i, gamma d i (vecMulVec a t) ≠ 0 → i ∈ G ∨ i ∈ X

def joint (d : SquareAlgorithm K 21) (G : Support 21) (a u r t : Vec 3 K) :
    Vec 3 K × Vec 3 K →ₗ[K] (G → K) :=
  ((weights d G u a r).comp (LinearMap.fst _ _ _)) +
  ((weights d G u a t).comp (LinearMap.snd _ _ _))

lemma restore (hs : IsSupport d B X) (hu : u ⬝ᵥ a = 1)
    (hr : Here d X G a r) (ht : Here d X G a t) (z : ↥(defect A r t).ker) :
    (∑ i : G, joint d G a u r t z.val i • V d i.val) =
      vecMulVec z.val.1 r + vecMulVec z.val.2 t := by
  let term := fun (i : Fin 21) =>
    (wt d u z.val.1 (vecMulVec a r) i + wt d u z.val.2 (vecMulVec a t) i) • V d i
  change ∑ i : G, term i.val = _
  rw [sum_coe_sort G term,sum_subset (subset_univ G) (fun i _ hi => ?_)]
  · simp only [term,add_smul,sum_add_distrib,contraction,hu,one_smul]
  by_cases ix : i ∈ X
  · unfold term
    rw [vanish A r t hs z i ix,zero_smul]
  have h₁ := not_ne_iff.mp (mt (hr i) (not_or.mpr ⟨hi,ix⟩))
  have h₂ := not_ne_iff.mp (mt (ht i) (not_or.mpr ⟨hi,ix⟩))
  simp [term,wt,h₁,h₂]

include A in
lemma large (hs : IsSupport d B X) (hu : u ⬝ᵥ a = 1)
    (hr : Here d X G a r) (ht : Here d X G a t) (hn : r ≠ 0) (neq : t ∉ K ∙ r) :
    5 ≤ G.card := by
  let f := (joint d G a u r t).comp (defect A r t).ker.subtype
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz
    have he := restore A r t hs hu hr ht z
    change joint d G a u r t z.val = 0 at hz
    simp only [hz,Pi.zero_apply,zero_smul,sum_const_zero] at he
    have second : z.val.2 = 0 := by
      by_contra non
      obtain ⟨i,hi⟩ := nonzero_coord non
      apply neq
      apply Submodule.mem_span_singleton.mpr
      refine ⟨-(z.val.1 i) / (z.val.2 i),?_⟩
      funext j
      have h := congrArg (fun m : Mat K => m i j) he
      simp only [Matrix.zero_apply,Matrix.add_apply,vecMulVec_apply] at h
      rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff hi]
      rw [neg_mul,mul_comm (t j)]
      exact (neg_eq_of_add_eq_zero_right h.symm)
    obtain ⟨e,he'⟩ := nonzero_coord hn
    refine Subtype.ext (Prod.ext ?_ second)
    funext i
    have h := congrArg (fun m : Mat K => m i e) he
    simp only [Matrix.zero_apply,Matrix.add_apply,vecMulVec_apply,second,Pi.zero_apply,
      zero_mul,add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_right he'
  have bound := Submodule.finrank_le f.range
  rw [LinearMap.finrank_range_of_inj hinj,Module.finrank_pi,Fintype.card_coe] at bound
  exact (five A r t).trans bound

end
end MatrixAlgebras.R017773.RayDimension
