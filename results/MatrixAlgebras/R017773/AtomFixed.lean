import MatrixAlgebras.R017773.AtomDirections

/-! Use genericity to lift vanishing modulo the projection line.
The relevant subspaces depend only on the support of the stationary
test and an optional set of additional second factors. -/
namespace MatrixAlgebras.R017773.AtomProjection
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)
variable {X : Support 21} {B : Mat K} (A : AtomData d B X)
variable {P Q : Setup d A.y} {a t : Vec 3 K}

lemma fixed_iff (H : Weak P Q) (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (ha : a ∈ rays P) (nt : t ≠ 0) (ht : RayTest P a t)
    (seen : Seen P a (vecMulVec a t)) (L : Support 21) (w : Vec 3 K) :
    Fixed d (P.J \ cell P a) L w ↔ t ⬝ᵥ w = 0 ∧ ∀ k ∈ L, V d k *ᵥ w = 0 := by
  constructor
  · rintro ⟨h,hL⟩
    have eq := h (vecMulVec a t) (by
      intro i hi
      obtain ⟨hj,hc⟩ := mem_sdiff.mp hi
      exact not_ne_iff.mp (mt (ht ⟨i,hj⟩).mp hc))
    rw [Frame.outer_mulVec] at eq
    exact ⟨(smul_eq_zero.mp eq).resolve_right (ray_ne ha),hL⟩
  rintro ⟨hw,hL⟩
  refine ⟨fun C hC => ?_,hL⟩
  have hc : Seen P a C := by
    intro i hi
    have hit : i.val ∈ cell P a :=
      by_contra fun h => hi (hC _ (mem_sdiff.mpr ⟨i.property,h⟩))
    exact seen i ((ht i).mpr hit)
  obtain ⟨u,rfl⟩ := shape P (ray_ne ha) hc
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (unique_row A H hx hs (ray_ne ha) nt seen hc)
  rw [Frame.outer_mulVec,← hb,smul_dotProduct,hw,smul_zero,zero_smul]

def nullInput (P : Setup d A.y) (w f : Vec 3 K) (hf : f ⬝ᵥ P.v = 0) :
    Inputs P := ⟨vecMulVec w f,by
      change vecMulVec w f *ᵥ P.v = 0
      rw [Frame.outer_mulVec,hf,zero_smul]⟩

lemma restore (H : Weak P Q) (hx : X ∈ parts d 1) (hs : IsSupport d B X) (clean : Clean P)
    (ha : a ∈ rays P) (nt : t ≠ 0) (ht : RayTest P a t)
    (seen : Seen P a (vecMulVec a t)) (L : Support 21)
    (kill : ∀ w, t ⬝ᵥ w = 0 → (∀ k ∈ L, V d k *ᵥ w = 0) →
      ∀ f, ∀ hf : f ⬝ᵥ P.v = 0, nullInput A P w f hf ∈ (code P a).ker)
    (i) (hi : i ∈ cell P a) (w : Vec 3 K) (tw : t ⬝ᵥ w = 0)
    (kw : ∀ k ∈ L, V d k *ᵥ w = 0) : V d i *ᵥ w = 0 := by
  apply clean (P.J \ cell P a) L i _ w ((fixed_iff A H hx hs ha nt ht seen L w).mpr ⟨tw,kw⟩)
  intro v hv
  obtain ⟨tv,kv⟩ := (fixed_iff A H hx hs ha nt ht seen L v).mp hv
  apply Extras.vector_in_line P.nv
  intro f hf
  obtain ⟨j,_,hj,rfl⟩ := (cell_iff P _ _).mp hi
  have he : beta d (vecMulVec v f) j.val = 0 :=
    congrFun (LinearMap.mem_ker.mp (kill v tv kv f hf)) (⟨j,hj⟩ : Zone P a)
  rwa [Frame.eval_row,← dotProduct_mulVec] at he

lemma ordinary (H : Weak P Q) (hx : X ∈ parts d 1) (hs : IsSupport d B X) (clean : Clean P)
    (ha : a ∈ rays P) (nt : t ≠ 0) (ht : RayTest P a t)
    (seen : Seen P a (vecMulVec a t)) (low : rank P a ≤ 1)
    (i) (hi : i ∈ cell P a) (w : Vec 3 K) (tw : t ⬝ᵥ w = 0) : V d i *ᵥ w = 0 := by
  apply restore A H hx hs clean ha nt ht seen ∅ _ i hi w tw (by simp)
  intro v tv _ f hf
  apply ordinary_ker H.transverse (ray_ne ha) nt seen low
  change t ⬝ᵥ (vecMulVec v f *ᵥ Q.v) = 0
  rw [Frame.outer_mulVec,dotProduct_smul,tv,smul_zero]

end
end MatrixAlgebras.R017773.AtomProjection
