import MatrixAlgebras.R017773.AtomObserve

/-! One row per stationary direction. Two independent rows would
consume both available coordinates, forcing the original row code
to vanish on the entire direction. -/
namespace MatrixAlgebras.R017773.AtomProjection
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)

def pure (w : Vec 3 K) : Inputs P := ⟨vecMulVec w s,by
  change vecMulVec w s *ᵥ P.v = 0
  rw [Frame.outer_mulVec,P.sv,zero_smul]⟩

lemma read_pure (t w : Vec 3 K) : read P Q t (pure P w) = 0 := by
  change t ⬝ᵥ (vecMulVec w s *ᵥ Q.v) = 0
  rw [Frame.outer_mulVec,Q.sv,zero_smul,dotProduct_zero]

def Inactive (a : Vec 3 K) : Prop := ∀ w, code P a (pure P w) = 0

variable {P Q : Setup d s} {a t u : Vec 3 K}

lemma read_surj (hn : Q.v ∉ K ∙ P.v) (nt : t ≠ 0) :
    Function.Surjective (read P Q t) := by
  obtain ⟨w,hw⟩ := RayDimension.unit nt
  intro y
  obtain ⟨M,hM⟩ := accessible hn (y • w)
  refine ⟨M,?_⟩
  change t ⬝ᵥ (M.val *ᵥ Q.v) = y
  rw [hM,dotProduct_smul,hw,smul_eq_mul,mul_one]

lemma ordinary_ker (hn : Q.v ∉ K ∙ P.v) (ha : a ≠ 0) (nt : t ≠ 0)
    (h : Seen P a (vecMulVec a t)) (low : rank P a ≤ 1) :
    (read P Q t).ker ≤ (code P a).ker :=
  equal_kernel (by rw [Module.finrank_self]; exact low) (read_surj hn nt) (readable Q ha h)

lemma two_inactive (hn : Q.v ∉ K ∙ P.v) (ha : a ≠ 0) (nt : t ≠ 0)
    (ht : Seen P a (vecMulVec a t)) (hu : Seen P a (vecMulVec a u))
    (ne : u ∉ K ∙ t) (low : rank P a ≤ 2) : Inactive P a := by
  have nu : u ≠ 0 := fun e => ne (by rw [e]; exact Submodule.zero_mem _)
  obtain ⟨p,hp,hp'⟩ := Conductor.dual nt ne
  obtain ⟨q,hq,hq'⟩ := Conductor.dual nu (fun e => ne (Extras.reverse_line nt e))
  rw [dotProduct_comm] at hp hp' hq hq'
  let f := (read P Q t).prod (read P Q u)
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨M,hM⟩ := accessible hn (y.1 • q + y.2 • p)
    refine ⟨M,?_⟩
    change (t ⬝ᵥ (M.val *ᵥ Q.v),u ⬝ᵥ (M.val *ᵥ Q.v)) = y
    simp [hM,dotProduct_add,dotProduct_smul,hp,hp',hq,hq']
  have le : rank P a ≤ Module.finrank K (K × K) := by
    rwa [Module.finrank_prod,Module.finrank_self]
  have sub : (code P a).ker ≤ f.ker := by
    intro M hM
    exact Prod.ext (readable Q ha ht hM) (readable Q ha hu hM)
  intro w
  apply equal_kernel le sur sub
  exact Prod.ext (read_pure P Q t w) (read_pure P Q u w)

variable {X : Support 21} {B : Mat K} (A : AtomData d B X)
variable {P Q : Setup d A.y}

lemma inactive_row (hx : X ∈ parts d 1) (h : Inactive P a)
    (ht : Seen P a (vecMulVec a t)) (k : X)
    (ha : A.u k ⬝ᵥ a ≠ 0) :
    ∀ w, (A.y ᵥ* V d k.val) ⬝ᵥ w = 0 → t ⬝ᵥ w = 0 := by
  obtain ⟨z,hz⟩ := RayDimension.unit A.y_ne
  intro w hw
  have eq := residual_eq A k hz ht hx
    (show pure P w ∈ (code P a).ker from h w)
  change (A.u k ⬝ᵥ a) * (t ⬝ᵥ (vecMulVec w A.y *ᵥ z)) -
    gamma d k.val (vecMulVec a t) * beta d (vecMulVec w A.y) k.val = 0 at eq
  rw [Frame.outer_mulVec,hz,one_smul,Frame.eval_row,hw,mul_zero,sub_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left ha

lemma unique_row (H : Weak P Q) (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (ha : a ≠ 0) (nt : t ≠ 0) (ht : Seen P a (vecMulVec a t))
    (hu : Seen P a (vecMulVec a u)) : u ∈ K ∙ t := by
  by_contra ne
  have h := two_inactive H.transverse ha nt ht hu ne (H.two _)
  obtain ⟨k,hk⟩ := A.detect a ha
  have nk : A.y ᵥ* V d k.val ≠ 0 := by
    intro h'
    have hit := (hs k.val).mp k.property
    rw [A.test,Frame.eval_row,h',zero_dotProduct] at hit
    exact hit rfl
  have incl (w : Vec 3 K) (hw : Seen P a (vecMulVec a w)) :
      w ∈ K ∙ (A.y ᵥ* V d k.val) := by
    apply Extras.vector_in_line nk
    intro v hv
    rw [dotProduct_comm] at hv ⊢
    exact inactive_row A hx h hw k hk _ hv
  exact ne (Submodule.mem_span_singleton_trans (incl _ hu) (Extras.reverse_line nt (incl _ ht)))

end
end MatrixAlgebras.R017773.AtomProjection
