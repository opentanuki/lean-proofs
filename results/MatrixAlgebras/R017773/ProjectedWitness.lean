import MatrixAlgebras.R017773.LowTests

/-! At an atom, four independent projected products and two directions
on every nonempty row support force the sampled second conductor. -/
namespace MatrixAlgebras.R017773.ProjectedWitness
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Line
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable (P : Setup d s)

def Separated : Prop :=
  ∀ t, P.rows t ≠ 0 → ∀ a : Vec 3 K, a ≠ 0 →
    ∃ i : P.J, P.rows t i ≠ 0 ∧ point d P.v i.val ∉ K ∙ a

def cross (f : Fin 3 → ↥P.Y) : Vec 3 K →ₗ[K] (Fin 3 → ↥P.Y) where
  toFun v := ![v 1 • f 2 - v 2 • f 1,v 2 • f 0 - v 0 • f 2,v 0 • f 1 - v 1 • f 0]
  map_add' v w := by
    funext a
    obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 :=
      (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) a
    all_goals simp [add_smul]; abel
  map_smul' c v := by
    funext a
    obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 :=
      (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) a
    all_goals simp [mul_smul,smul_sub]

variable (f : Fin 3 → ↥P.Y)

lemma cross_zero {v : Vec 3 K} (hv : cross P f v = 0) (a b : Fin 3) :
    v a • f b = v b • f a := by
  have h₀ := sub_eq_zero.mp (show v 1 • f 2 - v 2 • f 1 = 0 from congrFun hv 0)
  have h₁ := sub_eq_zero.mp (show v 2 • f 0 - v 0 • f 2 = 0 from congrFun hv 1)
  have h₂ := sub_eq_zero.mp (show v 0 • f 1 - v 1 • f 0 = 0 from congrFun hv 2)
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  all_goals obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  all_goals first | rfl | assumption | symm; assumption

variable (z : ↥P.Z) (hf : ∀ a i, (f a).val i = z.val.2 i * point d P.v i.val a)
include hf

lemma cross_le : (cross P f).range ≤ (P.product P.Y).ker := by
  rintro _ ⟨v,rfl⟩
  change P.product P.Y (cross P f v) = 0
  funext i
  simp [Setup.product,cross,Fin.sum_univ_succ,hf]
  ring

lemma cross_inj (sep : Separated P) (hn : z ≠ 0) : Function.Injective (cross P f) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v hv
  by_contra hn'
  have hex : ∃ i, z.val.2 i ≠ 0 := by
    by_contra! h
    exact hn (P.z_zero _ h)
  obtain ⟨j,hj⟩ := hex
  obtain ⟨a,ha⟩ := nonzero_coord (P.active _ j.property)
  obtain ⟨t,ht⟩ := (f a).property
  have ht' : P.rows t ≠ 0 := by
    intro h
    have hz := hf a j
    rw [← ht,h,Pi.zero_apply] at hz
    exact mul_ne_zero hj ha hz.symm
  obtain ⟨i,hi,hi'⟩ := sep t ht' v hn'
  rw [ht,hf] at hi
  have hz := left_ne_zero_of_mul hi
  apply hi'
  obtain ⟨c,hc⟩ := Alignment.in_line (y := point d P.v i.val) (x := v) (by
    intro a b
    have he := congrFun (congrArg Subtype.val (cross_zero P f hv a b)) i
    simp only [Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,hf] at he
    apply mul_left_cancel₀ hz
    rw [mul_left_comm,mul_left_comm (z.val.2 i) (v b),he]) hn'
  exact Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩


omit hf
lemma escapes (hy : Module.finrank K P.Y ≤ 2) (hg : 4 ≤ Module.finrank K P.G)
    (sep : Separated P) (hn : z ≠ 0) : ∃ a : Fin 3, (z.val.1 a).val ∉ P.Y := by
  by_contra! h
  let f : Fin 3 → ↥P.Y := fun a => ⟨_,h a⟩
  have le := Submodule.finrank_mono (cross_le P f z (P.z_apply z))
  rw [LinearMap.finrank_range_of_inj (cross_inj P f z (P.z_apply z) sep hn)] at le
  rw [show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at le
  have he := (P.product P.Y).finrank_range_add_finrank_ker
  have hdim : Module.finrank K (Fin 3 → ↥P.Y) = 3 * Module.finrank K P.Y := by
    rw [Module.finrank_pi_fintype]; simp
  rw [hdim] at he
  unfold Setup.G at hg
  omega

variable {B : Mat K} {X : Support 21} (A : AtomData d B X)

lemma complement [Infinite K] (P : Setup d A.y) (hx : X ∈ parts d 1) : P.J = Xᶜ := by
  apply eq_of_subset_of_card_le
  · intro i hi
    apply mem_compl.mpr
    intro hi'
    apply P.active i hi
    rw [point,A.first ⟨i,hi'⟩,Frame.outer_mulVec,P.sv,zero_smul]
  rw [card_compl,Fintype.card_fin,parts_triple d 1 X hx,P.retained_eq]
  exact eighteen d le_rfl A.y_ne

lemma ysmall (P : Setup d A.y) (hs : IsSupport d B X) (hj : P.J = Xᶜ) :
    Module.finrank K P.Y ≤ 2 := by
  have hn : P.rows.ker ≠ ⊥ := by
    intro h
    apply A.x_ne
    apply (LinearMap.ker_eq_bot.mp h)
    rw [map_zero]
    funext i
    rw [P.row_apply,← A.test]
    have hi : i.val ∉ X := mem_compl.mp (hj ▸ i.property : i.val ∈ Xᶜ)
    exact not_ne_iff.mp (fun hz => hi ((hs _).mpr hz))
  have h := P.rows.finrank_range_add_finrank_ker
  rw [show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at h
  have hz : Module.finrank K P.rows.ker ≠ 0 :=
    fun he => hn (Submodule.finrank_eq_zero.mp he)
  unfold Setup.Y
  omega

lemma z_nonzero (hj : P.J.card = 18) (hg : 4 ≤ Module.finrank K P.G) :
    ∃ z : ↥P.Z, z ≠ 0 := by
  have h₁ := P.conductors
  have h₂ := P.h_dim
  have h₃ := P.physical
  have h₄ := P.b_large
  have h₅ := P.cost
  have h₆ : P.J.card + P.Jᶜ.card = 21 := by simp
  have hz : Module.finrank K P.Z ≠ 0 := by omega
  have hb : P.Z ≠ ⊥ := fun h => hz (Submodule.finrank_eq_zero.mpr h)
  obtain ⟨z,hz,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  exact ⟨⟨z,hz⟩,fun he => hn (congrArg Subtype.val he)⟩

theorem second [Infinite K] (P : Setup d A.y) (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (hg : 4 ≤ Module.finrank K P.G) (sep : Separated P) : Conductor.Second A P.v := by
  have hj := complement A P hx
  have hy := ysmall A P hs hj
  obtain ⟨z,hn⟩ := z_nonzero P (by rw [hj,card_compl,Fintype.card_fin,parts_triple d 1 X hx]) hg
  obtain ⟨a,ha⟩ := escapes P z hy hg sep hn
  let c := fun i => if hi : i ∈ P.J then z.val.2 ⟨i,hi⟩ else 0
  refine ⟨c,?_,a,?_⟩
  · intro b
    obtain ⟨L,hL⟩ := (z.val.1 b).property
    refine ⟨L.val,L.property,fun i hi => ?_⟩
    have hi' : i ∈ P.J := by rw [hj]; exact mem_compl.mpr hi
    unfold c
    rw [dite_eq_left hi']
    exact (congrFun hL ⟨i,hi'⟩).trans (P.z_apply z b _)
  rintro ⟨t,ht⟩
  apply ha
  refine ⟨t,?_⟩
  funext i
  have hi : i.val ∉ X := mem_compl.mp (hj ▸ i.property : i.val ∈ Xᶜ)
  rw [P.row_apply,P.z_apply,ht i.val hi]
  simp [c,i.property,point]


def coord (i : Fin 21) : ↥P.G →ₗ[K] K :=
  if hi : i ∈ P.J then (LinearMap.proj (⟨i,hi⟩ : P.J)).comp P.G.subtype else 0

lemma coord_eq (i : Fin 21) (hi : i ∈ P.J) (v : ↥P.G) :
    coord P i v = v.val ⟨i,hi⟩ := by simp [coord,hi]

lemma independent (hg : 4 ≤ Module.finrank K P.G) :
    ∃ J ⊆ P.J, J.card = 4 ∧ LinearIndependent K
      (fun i : J => vecMulVec (U d i.val *ᵥ P.v) (s ᵥ* V d i.val)) := by
  have detect (x : ↥P.G) (hx : ∀ i ∈ P.J, coord P i x = 0) : x = 0 := by
    apply Subtype.ext
    funext i
    exact (coord_eq P _ i.property x).symm.trans (hx _ i.property)
  obtain ⟨L,hl,hc,e,he⟩ := exists_eval_basis_in _ _ detect
  obtain ⟨J,hj,hj'⟩ := exists_subset_card_eq (show 4 ≤ L.card by omega)
  have sub := hj.trans hl
  refine ⟨J,sub,hj',Fintype.linearIndependent_iff.mpr ?_⟩
  intro c h j
  have zero (a b : Fin 3) :
      (∑ i : J, c i * (point d P.v i.val a * (s ᵥ* V d i.val) b)) = 0 := by
    have hz := congrArg (fun M : Mat K => M a b) h
    simp only [point]
    simpa only [Matrix.sum_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul,
      Matrix.zero_apply] using hz
  let f (i : J) : ↥L := ⟨i.val,hj i.property⟩
  let w := e.symm (Pi.single (f j) 1)
  obtain ⟨g,hg⟩ := w.property
  have lift (a : Fin 3) : ∃ v, P.rows v = (g a).val := (g a).property
  choose v hv using lift
  have entry (i : J) :
      (∑ a, point d P.v i.val a * ((s ᵥ* V d i.val) ⬝ᵥ v a)) =
        if i = j then 1 else 0 := by
    let k : P.J := ⟨i.val,sub i.property⟩
    change (∑ a, point d P.v i.val a * P.rows (v a) k) = _
    simp_rw [hv]
    change P.product P.Y g k = _
    rw [hg,← coord_eq P _ k.property w]
    have hiff : f i = f j ↔ i = j :=
      ⟨fun h => Subtype.ext (congrArg (fun l : L => l.val) h),fun h => congrArg f h⟩
    have eq := (he w (f i)).symm
    change coord P (f i).val w = _
    rw [eq,show e w = _ from e.apply_symm_apply _,Pi.single_apply]
    simp only [hiff]
  have calc_zero :
      (∑ i : J, c i * ∑ a, point d P.v i.val a * ((s ᵥ* V d i.val) ⬝ᵥ v a)) = 0 := by
    calc
      _ = ∑ a, ∑ b, (∑ i : J, c i * (point d P.v i.val a *
          (s ᵥ* V d i.val) b)) * v a b := by
        simp only [dotProduct,mul_sum,sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = 0 := by simp only [zero,zero_mul,sum_const_zero]
  simp_rw [entry] at calc_zero
  simpa using calc_zero


def Rich (P : Setup d A.y) : Prop := 4 ≤ Module.finrank K P.G ∧ Separated P

theorem witness [Infinite K] (P Q : Setup d A.y)
    (hp : Rich A P) (hq : Rich A Q) (hne : Q.v ∉ K ∙ P.v)
    (hx : X ∈ parts d 1) (hs : IsSupport d B X) : Nonempty (Conductor.Witness A) := by
  have hj := complement A P hx
  have hi := independent P hp.1
  rw [hj] at hi
  refine ⟨⟨P.v,Q.v,P.nv,hne,P.sv,Q.sv,second A P hx hs hp.1 hp.2,
    second A Q hx hs hq.1 hq.2,?_,hi⟩⟩
  exact fun i h => P.active _ (by rw [hj]; exact mem_compl.mpr h)

def Oriented (d : SquareAlgorithm K 21) : Prop :=
  ∀ {X B}, X ∈ parts d 1 → IsSupport d B X → ∀ A : AtomData d B X,
    Nonempty (FixedProducts.Tests A) ∧
    ∃ P Q : Setup d A.y, Rich A P ∧ Rich A Q ∧ Q.v ∉ K ∙ P.v

def Data (d : SquareAlgorithm K 21) : Prop :=
  ∀ a, Oriented (atPart d a) ∧ Oriented (Few.flip (atPart d a))

theorem low [Infinite K] (h : Oriented d) : LowTests.Oriented d := by
  intro X B hx hs A
  obtain ⟨ht,P,Q,hp,hq,hne⟩ := h hx hs A
  obtain ⟨W⟩ := witness A P Q hp hq hne hx hs
  exact ⟨ht,Conductor.regular W⟩

theorem requirements [Infinite K] (h : Data d) : Requirements.Data d :=
  LowTests.requirements (fun a => ⟨low (h a).1,low (h a).2⟩)

end
end MatrixAlgebras.R017773.ProjectedWitness

