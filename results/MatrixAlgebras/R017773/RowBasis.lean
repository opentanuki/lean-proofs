import MatrixAlgebras.R017773.RowLine
/-! Independence of the first factors on a five-label row supported
on a single image line. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness MatrixAlgebras.R017773.RectCut
set_option Elab.async false
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {X : Support 21} {B : Mat K}
variable (A : AtomData d B X) (P : Setup d A.y) {x a : Vec 3 K}

structure Cage (x a : Vec 3 K) where
  hs : IsSupport d B X
  hx : X ∈ parts d 1
  nz : P.rows x ≠ 0
  na : a ≠ 0
  gone : ∀ i ∈ classLabels P x, Gone d A.y a i
  five : (classLabels P x).card = 5
  w : Vec 3 K
  nw : w ≠ 0
  out : ∀ i ∈ P.J \ classLabels P x, W d i *ᵥ a ∈ K ∙ w
  f : Vec 3 K
  fw : f ⬝ᵥ w = 0
  fx : f ⬝ᵥ A.x = 0
  ft : f ⬝ᵥ x = 1
  g : Vec 3 K
  gw : g ⬝ᵥ w = 0
  gx : g ⬝ᵥ A.x = 1
  u : Vec 3 K
  ua : u ⬝ᵥ a = 1
  m : Vec 3 K
  ym : A.y ⬝ᵥ m = 1

namespace Cage
variable {A P} (H : Cage A P x a)
open MatrixAlgebras.R017773.Frame

def pump : Vec 3 K × Source A.y →ₗ[K] Space P x where
  toFun q i := b d q.1 i.val H.m + b d H.u i.val q.2.val
  map_add' p q := by funext i; simp [b,add_dotProduct,mulVec_add,dotProduct_add]; ring
  map_smul' t p := by funext i; simp [b,smul_dotProduct,mulVec_smul,dotProduct_smul]; ring

lemma test_X (z : Vec 3 K) (i : X) (r : Vec 3 K) :
    beta d B i.val * gamma d i.val (vecMulVec z r) =
      (A.u i ⬝ᵥ z) * (r ⬝ᵥ A.x) := by
  rw [gamma_pair,← smul_eq_mul,← dotProduct_smul,← smul_mulVec,A.last,
    outer_mulVec,dotProduct_smul,smul_eq_mul]

lemma row_expansion (l z w : Vec 3 K) :
    ∑ i ∈ classLabels P x, b d l i z * beta d (vecMulVec x A.y) i *
      gamma d i (vecMulVec w H.f) = (A.y ⬝ᵥ z) * (l ⬝ᵥ w) := by
  have eq := Internal.pair (C := vecMulVec w H.f) (d := d) (I := univ)
    (fun i hi => (hi (mem_univ _)).elim) l z (vecMulVec x A.y)
  rw [sum_subset (subset_univ _) (fun i _ hi => ?_),eq,outer_mulVec,outer_mulVec,
    dotProduct_smul,dotProduct_smul,H.ft,smul_eq_mul,smul_eq_mul,mul_one]
  by_cases mem : i ∈ X
  · let j : X := ⟨i,mem⟩
    have h := test_X (A := A) w j H.f
    rw [H.fx,mul_zero] at h
    rw [(mul_eq_zero.mp h).resolve_left ((H.hs _).mp mem),mul_zero]
  let j : P.J := ⟨i,by rw [complement A P H.hx]; exact mem_compl.mpr mem⟩
  have h := not_ne_iff.mp (mt (class_iff x j).mpr hi)
  rw [P.row_apply] at h
  rw [show beta d (vecMulVec x A.y) i = 0 from h,mul_zero,zero_mul]

lemma col_zero (i : Fin 21) (hi : i ∈ classLabels P x) {z : Vec 3 K}
    (hz : A.y ⬝ᵥ z = 0) (h : b d H.u i z = 0) : U d i *ᵥ z = 0 := by
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (H.gone _ hi _ hz)
  unfold b at h
  rw [← ht,dotProduct_smul,H.ua,smul_eq_mul,mul_one] at h
  rw [← ht,h,zero_smul]

lemma pump_inj : Function.Injective H.pump := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro q hq
  have eq (i) (hi : i ∈ classLabels P x) : b d q.1 i H.m + b d H.u i q.2.val = 0 :=
    congrFun hq ⟨i,hi⟩
  have l : q.1 = 0 := by
    apply Rect.Model.dot_zero
    intro w
    have e := congrArg₂ (· + ·) (H.row_expansion q.1 H.m w) (H.row_expansion H.u q.2.val w)
    rw [← sum_add_distrib,H.ym,show A.y ⬝ᵥ q.2.val = 0 from q.2.property,one_mul,zero_mul,
      add_zero,sum_eq_zero] at e
    · exact e.symm
    exact fun i hi => by rw [← add_mul,← add_mul,eq i hi,zero_mul,zero_mul]
  refine Prod.ext l (Subtype.ext ?_)
  have hz : A.y ⬝ᵥ q.2.val = 0 := q.2.property
  have vanish (i) (hi : i ∈ classLabels P x) : U d i *ᵥ q.2.val = 0 :=
    H.col_zero _ hi hz (by simpa [b,l] using eq i hi)
  change q.2.val = 0
  by_contra n
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (classLabels P x).card by rw [H.five]; decide)
  have nj := P.active _ (class_sub _ hj)
  have np : P.v ∉ K ∙ q.2.val := by
    intro e
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp e
    exact nj (by rw [point,← ht,mulVec_smul,vanish j hj,smul_zero])
  apply no_repeat A P H.hx (x := x) (by rw [H.five]; decide) j
  intro i hi
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_trans (H.gone i hi _ P.sv)
      (Extras.reverse_line nj (H.gone j hj _ P.sv)))
  refine ⟨c,fun z h => ?_⟩
  obtain ⟨p,r,rfl⟩ := OneWord.decompose (u := H.m) (by rw [H.ym]; exact one_ne_zero) hz P.sv n np h
  rw [mulVec_add,mulVec_smul,mulVec_smul,vanish i hi,smul_zero,zero_add,
    mulVec_add,mulVec_smul,mulVec_smul,vanish j hj,smul_zero,zero_add,smul_comm]
  exact congrArg (r • ·) hc.symm

include H in
lemma independent {p : Fin 21 → K}
    (rel : ∀ l z, ∑ i ∈ classLabels P x, b d l i z * p i = 0)
    {i} (hi : i ∈ classLabels P x) : p i = 0 := by
  have dim : Module.finrank K (Vec 3 K × Source A.y) = Module.finrank K (Space P x) := by
    have le := LinearMap.finrank_le_finrank_of_injective H.pump_inj
    have sum := (row A.y).finrank_range_add_finrank_ker
    have bound := Submodule.finrank_le (row A.y).range
    rw [Module.finrank_self] at bound
    rw [show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at sum
    apply le.antisymm
    rw [Module.finrank_prod,show Module.finrank K (Space P x) =
      (classLabels P x).card by simp [Space],H.five,show Module.finrank K (Vec 3 K) = 3 by simp [Vec]]
    unfold Source
    omega
  let j : classLabels P x := ⟨i,hi⟩
  obtain ⟨q,hq⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp
    H.pump_inj (Pi.single j 1)
  have he : ∑ l : classLabels P x, H.pump q l * p l.val = 0 := by
    let f (i : Fin 21) := (b d q.1 i H.m + b d H.u i q.2.val) * p i
    rw [show (∑ l : classLabels P x, H.pump q l * p l.val) =
        ∑ l : classLabels P x, f l.val from rfl,sum_coe_sort _ f]
    simp only [f,add_mul,sum_add_distrib,rel,add_zero]
  rw [hq] at he
  simpa [Pi.single_apply,j] using he

end Cage

end
end MatrixAlgebras.R017773.RayDimension

