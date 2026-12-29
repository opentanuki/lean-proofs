import MatrixAlgebras.R017773.LineStable

/-!
At zero growth, the nonzero projected rows see a vector plane of
first-factor columns. Test dimensions force the whole plane to occur.
-/
namespace MatrixAlgebras.R017773.Line
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.External
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
variable {d : SquareAlgorithm K r} {s : Vec 3 K}

def off (d : SquareAlgorithm K r) (s : Vec 3 K) : Support r := by
  classical
  exact (retained d s).filter fun i => s ᵥ* V d i = 0

abbrev on (d : SquareAlgorithm K r) (s : Vec 3 K) : Support r := retained d s \ off d s

lemma off_iff (i) : i ∈ off d s ↔ i ∈ retained d s ∧ s ᵥ* V d i = 0 := by
  classical
  simp [off]

lemma on_iff (i) : i ∈ on d s ↔ i ∈ retained d s ∧ s ᵥ* V d i ≠ 0 := by
  rw [on,mem_sdiff,off_iff]
  tauto

lemma off_size (size : r ≤ 21) (d : SquareAlgorithm K r) (hs : s ≠ 0) :
    (off d s).card ≤ 8 := by
  refine (card_le_card ?_).trans (Sections.eight size (cycle d) s hs)
  intro i hi
  apply Frame.mem_labels.mpr
  intro z
  rw [cycle_U,dotProduct_mulVec,((off_iff _).mp hi).2,zero_dotProduct]

def General (d : SquareAlgorithm K r) (s x : Vec 3 K) : Prop :=
  ∀ i ∈ on d s, beta d (vecMulVec x s) i ≠ 0

lemma general [Infinite K] (d : SquareAlgorithm K r) (s : Vec 3 K) :
    ∃ x, General d s x := by
  let f := fun i : on d s => Placement.row (s ᵥ* V d i.val)
  have neq (i : on d s) : (f i).ker ≠ ⊤ := by
    intro h
    obtain ⟨a,ha⟩ := nonzero_coord ((on_iff _).mp i.property).2
    have hz : (s ᵥ* V d i.val) ⬝ᵥ Pi.single a 1 = 0 :=
      show Pi.single a 1 ∈ (f i).ker by rw [h]; exact Submodule.mem_top
    exact ha (by simpa [dotProduct_single] using hz)
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i => (f i).ker) neq
  exact ⟨x,fun i hi => by rw [Frame.eval_row]; exact hx ⟨i,hi⟩⟩

def test (d : SquareAlgorithm K r) (s : Vec 3 K) : Mat K →ₗ[K] (↥(off d s) → K) :=
  LinearMap.pi fun i : off d s => gammaForm d i.val

abbrev E (d : SquareAlgorithm K r) (s : Vec 3 K) := (test d s).ker

lemma off_zero (C : ↥(E d s)) (i) (hi : i ∈ off d s) : gammaForm d i C.val = 0 :=
  congrFun (show test d s C.val = 0 from C.property) ⟨i,hi⟩

namespace Setup
variable (P : Setup d s)

lemma dot_eval (l : Vec 3 K) (B C : Mat K) :
    (∑ i ∈ P.J, (l ⬝ᵥ point d P.v i) * betaForm d i B * gammaForm d i C) =
      l ⬝ᵥ (C *ᵥ (B *ᵥ P.v)) := by
  rw [← sum_coe_sort P.J (fun i => (l ⬝ᵥ point d P.v i) * betaForm d i B * gammaForm d i C)]
  simp only [dotProduct,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by
    rw [← P.eval P.v P.sv a B C,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma active_eval (l : Vec 3 K) (B : Mat K) (C : ↥(E d s)) :
    (∑ i ∈ on d s, (l ⬝ᵥ point d P.v i) * betaForm d i B * gammaForm d i C.val) =
      l ⬝ᵥ (C.val *ᵥ (B *ᵥ P.v)) := by
  rw [← P.dot_eval,P.retained_eq]
  refine sum_subset sdiff_subset (fun i hi h => ?_)
  rw [off_zero C i (by_contra fun hn => h (mem_sdiff.mpr ⟨hi,hn⟩)),mul_zero]


def code (x : Vec 3 K) : Vec 3 K →ₗ[K] P.X where
  toFun l i := (l ⬝ᵥ point d P.v i.val) * betaForm d i.val (vecMulVec x s)
  map_add' a b := by funext i; simp [add_dotProduct,add_mul]
  map_smul' c a := by funext i; simp [smul_dotProduct,mul_assoc]

lemma code_le (x : Vec 3 K) : (P.code x).range ≤ P.G := by
  rintro _ ⟨l,rfl⟩
  let y : ↥P.Y := ⟨P.rows x,_,rfl⟩
  refine ⟨fun a => l a • y,?_⟩
  funext i
  change (∑ a, point d P.v i.val a * (l a * P.rows x i)) =
      (l ⬝ᵥ point d P.v i.val) * beta d (vecMulVec x s) i.val
  rw [P.row_apply,dotProduct,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

variable {x : Vec 3 K}

lemma kill (hx : General d s x) (hg : Module.finrank K P.G ≤ 2) :
    ∃ l : Vec 3 K, l ≠ 0 ∧ ∀ i ∈ on d s, l ⬝ᵥ point d P.v i = 0 := by
  have h := (Submodule.finrank_mono (P.code_le x)).trans hg
  have he := (P.code x).finrank_range_add_finrank_ker
  rw [show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at he
  have hn : (P.code x).ker ≠ ⊥ := by
    intro e
    rw [e,finrank_bot] at he
    omega
  obtain ⟨l,hl,hl'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨l,hl',fun i hi => ?_⟩
  have hij : i ∈ P.J := by rw [P.retained_eq]; exact ((on_iff _).mp hi).1
  have hz : (l ⬝ᵥ point d P.v i) * beta d (vecMulVec x s) i = 0 :=
    congrFun (show P.code x l = 0 from hl) ⟨i,hij⟩
  exact (mul_eq_zero.mp hz).resolve_right (hx i hi)

def weighted (l : Vec 3 K) : ↥(evaluate P.v).ker →ₗ[K] Module.Dual K (↥(off d s) → K) where
  toFun B :=
    {toFun := fun w => ∑ i : off d s, (l ⬝ᵥ point d P.v i.val) * betaForm d i.val B.val * w i
     map_add' := by intros; simp [mul_add,sum_add_distrib]
     map_smul' := by
       intro t w
       simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
       exact sum_congr rfl fun _ _ => by ring}
  map_add' M N := by ext; simp [mul_add,add_mul,sum_add_distrib]
  map_smul' t L := by
    apply LinearMap.ext
    intro w
    change (∑ i : off d s, (l ⬝ᵥ point d P.v i.val) * betaForm d i.val (t • L.val) * w i) =
      t * ∑ i : off d s, (l ⬝ᵥ point d P.v i.val) * betaForm d i.val L.val * w i
    simp only [map_smul,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma weighted_large (gen : P.Strong) {l : Vec 3 K} (hl : l ≠ 0)
    (hz : ∀ i ∈ on d s, l ⬝ᵥ point d P.v i = 0) :
    3 ≤ Module.finrank K (P.weighted l).range := by
  obtain ⟨j,hj⟩ := nonzero_coord P.ns
  let w : Vec 3 K := (s j)⁻¹ • Pi.single j 1
  have hw : s ⬝ᵥ w = 1 := by simp [w,dotProduct_smul,dotProduct_single,hj]
  let f := ((evaluate w).comp (evaluate P.v).ker.subtype).comp (P.weighted l).ker.subtype
  have eq (B : ↥(P.weighted l).ker) : B.val.val = vecMulVec (f B) s := by
    obtain ⟨v,hv⟩ := gen l hl B.val.val (by
      intro i hi hn
      have hf : i ∈ off d s := by
        rw [P.retained_eq] at hi
        exact by_contra fun h => hn (hz i (mem_sdiff.mpr ⟨hi,h⟩))
      let k : off d s := ⟨i,hf⟩
      have h : (∑ j : off d s, (l ⬝ᵥ point d P.v j.val) * betaForm d j.val B.val.val *
          (Pi.single k 1 : ↥(off d s) → K) j) = 0 :=
        congrArg (fun m : Module.Dual K (↥(off d s) → K) => m (Pi.single k 1))
          (show P.weighted l B.val = 0 from B.property)
      rw [sum_eq_single_of_mem k (mem_univ _),Pi.single_eq_same,mul_one] at h
      · exact (mul_eq_zero.mp h).resolve_left hn
      intro j _ hj
      rw [Pi.single_eq_of_ne hj,mul_zero])
    change B.val.val = vecMulVec (B.val.val *ᵥ w) s
    rw [hv,Frame.outer_mulVec,hw,one_smul]
  have hinj : Function.Injective f := by
    intro L M h
    exact Subtype.ext (Subtype.ext (by rw [eq L,eq M,h]))
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at h
  have he := (P.weighted l).finrank_range_add_finrank_ker
  have hb := free_six P.v
  omega


theorem tests_large (gen : P.Strong) (hx : General d s x)
    (hg : Module.finrank K P.G ≤ 2) :
    12 ≤ (off d s).card + Module.finrank K (E d s) := by
  obtain ⟨l,hl,hz⟩ := P.kill hx hg
  have sub : (P.weighted l).range ≤ (test d s).range.dualAnnihilator := by
    rintro _ ⟨B,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨C,rfl⟩
    let w := fun i => (l ⬝ᵥ point d P.v i) * betaForm d i B.val * gammaForm d i C
    change (∑ i : off d s, w i.val) = 0
    have sub : off d s ⊆ P.J := by
      rw [P.retained_eq]
      exact fun i hi => ((off_iff _).mp hi).1
    rw [sum_coe_sort (off d s) w,sum_subset sub (fun i hi hn => ?_)]
    · unfold w
      rw [P.dot_eval,show B.val *ᵥ P.v = 0 from B.property,mulVec_zero,dotProduct_zero]
    unfold w
    rw [hz i (mem_sdiff.mpr ⟨by rwa [← P.retained_eq],hn⟩),zero_mul,zero_mul]
  have h := (P.weighted_large gen hl hz).trans (Submodule.finrank_mono sub)
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq (test d s).range
  have ht := (test d s).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at he
  rw [show Module.finrank K (Mat K) = 9 by simp [Mat,Module.finrank_matrix]] at ht
  unfold E
  omega


lemma code_full (hx : General d s x) (hg : Module.finrank K P.G ≤ 2)
    (hl : 4 ≤ Module.finrank K (E d s)) : (P.code x).range = P.G := by
  apply Submodule.eq_of_le_of_finrank_le (P.code_le x)
  by_contra hn
  have h : Module.finrank K (P.code x).range ≤ 1 := by omega
  obtain ⟨w,hw⟩ := finrank_le_one_iff.mp h
  obtain ⟨l,hl'⟩ := w.property
  have dir (k : Vec 3 K) : ∃ c : K, ∀ i ∈ on d s, k ⬝ᵥ point d P.v i = c * (l ⬝ᵥ point d P.v i) := by
    obtain ⟨c,hc⟩ := hw ⟨P.code x k,_,rfl⟩
    refine ⟨c,fun i hi => ?_⟩
    have ij : i ∈ P.J := by rw [P.retained_eq]; exact ((on_iff i).mp hi).1
    have he : c • P.code x l = P.code x k := by rw [hl']; exact congrArg Subtype.val hc
    apply mul_right_cancel₀ (hx _ hi)
    rw [mul_assoc]
    exact (congrFun he ⟨i,ij⟩).symm
  let f : ↥(E d s) →ₗ[K] Vec 3 K :=
    {toFun := fun C => l ᵥ* C.val
     map_add' := by intros; simp [vecMul_add]
     map_smul' := by intros; simp [vecMul_smul]}
  have hn : f.ker ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [Vec]; omega)
  obtain ⟨C,hc,hc'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hrow : l ᵥ* C.val = 0 := hc
  obtain ⟨j,hj⟩ := nonzero_coord P.nv
  apply hc'
  apply Subtype.ext
  ext a e
  let k : Vec 3 K := Pi.single a 1
  let B := vecMulVec (Pi.single e (1 : K)) (Pi.single j 1)
  obtain ⟨c,hc⟩ := dir k
  have h : k ⬝ᵥ (C.val *ᵥ (B *ᵥ P.v)) = 0 := by
    rw [← P.active_eval]
    calc
      _ = c * ∑ i ∈ on d s, (l ⬝ᵥ point d P.v i) * betaForm d i B * gammaForm d i C.val := by
        rw [mul_sum]
        exact sum_congr rfl fun i hi => by rw [hc i hi]; ring
      _ = 0 := by rw [P.active_eval,dotProduct_mulVec,hrow,zero_dotProduct,mul_zero]
  unfold k B at h
  rw [single_dotProduct,one_mul,Frame.outer_mulVec,single_dotProduct,one_mul,mulVec_smul,
    Pi.smul_apply,smul_eq_mul,mulVec_single] at h
  simpa using (mul_eq_zero.mp h).resolve_left hj

lemma scaled_le : P.Y.map P.scaled ≤ P.G := by
  rintro _ ⟨y,⟨x,rfl⟩,rfl⟩
  apply P.code_le x
  refine ⟨P.u,?_⟩
  funext i
  change _ * _ = P.rows x i * _
  rw [P.row_apply,mul_comm]
  rfl

lemma scaled_eq (hy : Module.finrank K P.Y = 2) (hg : Module.finrank K P.G = 2) :
    P.Y.map P.scaled = P.G := by
  apply Submodule.eq_of_le_of_finrank_le P.scaled_le
  have inj : Function.Injective P.scaled := by
    intro a b h
    funext i
    exact mul_right_cancel₀ (P.generic _ i.property) (congrFun h i)
  have hi : Function.Injective (P.scaled.comp P.Y.subtype) := inj.comp P.Y.subtype_injective
  have hm := LinearMap.finrank_range_of_inj hi
  rw [LinearMap.range_comp,Submodule.range_subtype] at hm
  rw [hm,hg,hy]

end Setup
end
end MatrixAlgebras.R017773.Line

