import MatrixAlgebras.R017773.RayTwo

/-! Four independent output functionals on each row class of at
least six labels. This is the sharp form of the rank-three support
identity after applying plane capacity. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable {X : Support 21} {B : Mat K}

abbrev Space (P : Setup d s) (x : Vec 3 K) := ↥(classLabels P x) → K

def classCode (P : Setup d s) (x : Vec 3 K) : Mat K →ₗ[K] Space P x :=
  LinearMap.pi fun i => gammaForm d i.val

variable (A : AtomData d B X) (P : Setup d A.y) {x : Vec 3 K}

lemma value_zero (hx : X ∈ parts d 1) {C : Mat K} (hc : C *ᵥ A.x = 0)
    (he : classCode P x C = 0) : C *ᵥ x = 0 := by
  obtain ⟨w,hw⟩ := unit A.y_ne
  funext e
  let u : Vec 3 K := Pi.single e 1
  have ht := Internal.pair (C := C) (d := d) (I := univ)
    (fun i hi => (hi (mem_univ _)).elim) u w (vecMulVec x A.y)
  have hz (i) (_ : i ∈ univ) :
      b d u i w * beta d (vecMulVec x A.y) i * gamma d i C = 0 := by
    by_cases hi : i ∈ X
    · let k : X := ⟨i,hi⟩
      have hk := A.last k
      have hn : beta d B i ≠ 0 := by
        intro h
        change beta d B i • W d i = _ at hk
        rw [h,zero_smul] at hk
        obtain ⟨a,ha⟩ := nonzero_coord A.x_ne
        obtain ⟨b,hb⟩ := nonzero_coord (A.u_ne k)
        exact mul_ne_zero ha hb (congrArg (fun M : Mat K => M a b) hk.symm)
      have heq : beta d B i * gamma d i C = 0 := by
        change beta d B i • Response.test C (W d i) = (0 : K)
        rw [← map_smul]
        rw [show beta d B i • W d i = _ from hk]
        change (∑ a, ∑ j, A.x a * A.u k j * C j a) = 0
        rw [sum_comm]
        calc
          _ = ∑ j, A.u k j * (C *ᵥ A.x) j := by
            simp only [mulVec,dotProduct,mul_sum]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
          _ = 0 := by simp [hc]
      rw [(mul_eq_zero.mp heq).resolve_left hn,mul_zero]
    by_cases hn : beta d (vecMulVec x A.y) i = 0
    · rw [hn,mul_zero,zero_mul]
    let j : P.J := ⟨i,by rw [complement A P hx]; exact mem_compl.mpr hi⟩
    have hj : i ∈ classLabels P x := (class_iff _ j).mpr (by rw [P.row_apply]; exact hn)
    rw [show gamma d i C = 0 from congrFun he ⟨i,hj⟩,mul_zero]
  rw [sum_eq_zero hz,Frame.outer_mulVec,hw,one_smul] at ht
  simpa only [u,single_dotProduct,one_mul,Pi.zero_apply] using ht.symm


lemma away (hs : IsSupport d B X) (hx : X ∈ parts d 1) (nz : P.rows x ≠ 0) :
    x ∉ K ∙ A.x := by
  intro h
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
  apply nz
  rw [map_smul]
  funext i
  have h : i.val ∉ X := mem_compl.mp ((complement A P hx) ▸ i.property : i.val ∈ Xᶜ)
  rw [Pi.smul_apply,P.row_apply,← A.test,show beta d B i.val = 0 from
    not_ne_iff.mp (mt (hs _).mpr h),smul_zero]
  rfl

def probe (f r w : Vec 3 K) : Vec 3 K × K →ₗ[K] Mat K where
  toFun z := vecMulVec z.1 f + z.2 • vecMulVec w r
  map_add' a b := by
    ext
    simp only [Prod.fst_add,Prod.snd_add,Matrix.add_apply,Matrix.smul_apply,
      Pi.add_apply,vecMulVec_apply,smul_eq_mul]
    ring
  map_smul' c z := by
    ext
    simp only [Prod.smul_fst,Prod.smul_snd,Matrix.add_apply,Matrix.smul_apply,
      Pi.smul_apply,vecMulVec_apply,smul_eq_mul,RingHom.id_apply]
    ring

lemma outside_word (hs : IsSupport d B X) (hx : X ∈ parts d 1)
    (size : 6 ≤ (classLabels P x).card) {r : Vec 3 K} (hr : r ≠ 0) (rx : r ⬝ᵥ A.x = 0) :
    ∃ w, classCode P x (vecMulVec w r) ≠ 0 := by
  by_contra! zero
  have sub : X ∪ classLabels P x ⊆ Frame.labels (cycle (cycle d)) r := by
    intro i hi
    apply Frame.mem_labels.mpr
    intro z
    rw [cycle_U,cycle_V]
    rcases mem_union.mp hi with ix | it
    · have he := A.last ⟨i,ix⟩
      apply mul_left_cancel₀ ((hs i).mp ix)
      rw [mul_zero,← smul_eq_mul,← dotProduct_smul,← smul_mulVec]
      rw [show beta d B i • W d i = _ from he,Frame.outer_mulVec,dotProduct_smul,rx,smul_zero]
    have hh : gamma d i (vecMulVec z r) = 0 := congrFun (zero z) ⟨i,it⟩
    unfold gamma at hh
    simp only [dotProduct,mulVec,mul_sum]
    refine Eq.trans ?_ hh
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [vecMulVec_apply]; ring
  have hd : Disjoint X (classLabels P x) := by
    apply disjoint_left.mpr
    intro i hi hj
    have he := class_sub _ hj
    rw [complement A P hx] at he
    exact mem_compl.mp he hi
  have le := (card_le_card sub).trans (Sections.eight le_rfl _ r hr)
  rw [card_union_of_disjoint hd,parts_triple d 1 X hx] at le
  omega

lemma four_of_probe (hs : IsSupport d B X) (hx : X ∈ parts d 1)
    (nz : P.rows x ≠ 0) {r w : Vec 3 K} (rx : r ⬝ᵥ A.x = 0)
    (rt : r ⬝ᵥ x = 0) (hw : classCode P x (vecMulVec w r) ≠ 0) :
    4 ≤ Module.finrank K (classCode P x).range := by
  obtain ⟨f,fx,ft⟩ := Conductor.dual A.x_ne (away A P hs hx nz)
  have inj : Function.Injective ((classCode P x).comp (probe f r w)) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz
    have zero : probe f r w z *ᵥ A.x = 0 := by
      change (vecMulVec z.1 f + z.2 • vecMulVec w r) *ᵥ A.x = _
      rw [add_mulVec,smul_mulVec,Frame.outer_mulVec,Frame.outer_mulVec,fx,rx]
      simp
    have he := value_zero A P hx zero (x := x) hz
    change (vecMulVec z.1 f + z.2 • vecMulVec w r) *ᵥ x = _ at he
    rw [add_mulVec,smul_mulVec,Frame.outer_mulVec,Frame.outer_mulVec,ft,rt,one_smul,
      zero_smul,smul_zero,add_zero] at he
    change classCode P x (vecMulVec z.1 f + z.2 • vecMulVec w r) = 0 at hz
    rw [he,zero_vecMulVec,zero_add,map_smul] at hz
    exact Prod.ext he ((smul_eq_zero.mp hz).resolve_right hw)
  have le := Submodule.finrank_mono (LinearMap.range_comp_le_range (probe f r w) (classCode P x))
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_prod,Module.finrank_self,
    show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at le
  exact le

lemma four_word (hs : IsSupport d B X) (hx : X ∈ parts d 1)
    (nz : P.rows x ≠ 0) (size : 6 ≤ (classLabels P x).card) :
    4 ≤ Module.finrank K (classCode P x).range := by
  obtain ⟨r,hr,rx,rt⟩ := common_kernel (row A.x) (row x)
  rw [Placement.row_apply,dotProduct_comm] at rx rt
  obtain ⟨w,hw⟩ := outside_word A P hs hx size hr rx
  exact four_of_probe A P hs hx nz rx rt hw

end
end MatrixAlgebras.R017773.RayDimension
