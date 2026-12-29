import MatrixAlgebras.R017773.ClassTwo

/-! The complementary labels to a projected plane see at least
seven independent second-factor evaluations as soon as one row
evaluation is nonzero there. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable (P Q : Setup d s) (l : Vec 3 K)

abbrev outer := P.J \ inLabels P Q l

lemma off (hn : Q.v ∉ K ∙ P.v) {i : Fin 21} (hi : i ∉ outer P Q l)
    {z : Vec 3 K} (hz : s ⬝ᵥ z = 0) : l ⬝ᵥ point d z i = 0 := by
  by_cases hj : i ∈ P.J
  · have hin := by_contra fun h => hi (mem_sdiff.mpr ⟨hj,h⟩)
    obtain ⟨hp,hq⟩ := (in_iff (⟨i,hj⟩ : P.J)).mp hin
    obtain ⟨w,hw⟩ := unit P.ns
    obtain ⟨u,v,t,rfl⟩ := Internal.basis (show s ⬝ᵥ w ≠ 0 by rw [hw]; exact one_ne_zero)
      P.sv Q.sv P.nv hn z
    have hu : u = 0 := by simpa [dotProduct_add,dotProduct_smul,hw,P.sv,Q.sv] using hz
    rw [hu,zero_smul,zero_add]
    change l ⬝ᵥ (U d i *ᵥ _) = _
    rw [mulVec_add,mulVec_smul,mulVec_smul,dotProduct_add,dotProduct_smul,dotProduct_smul]
    change v • (l ⬝ᵥ point d P.v i) + t • (l ⬝ᵥ point d Q.v i) = _
    rw [hp,hq,smul_zero,smul_zero,zero_add]
  rw [P.zero i hj z hz,dotProduct_zero]

lemma outer_pair (hn : Q.v ∉ K ∙ P.v) {z : Vec 3 K} (hz : s ⬝ᵥ z = 0)
    (B C : Mat K) :
    ∑ i : outer P Q l, (l ⬝ᵥ point d z i.val) * beta d B i.val * gamma d i.val C =
      l ⬝ᵥ (C *ᵥ (B *ᵥ z)) := by
  let f := fun i => (l ⬝ᵥ point d z i) * beta d B i * gamma d i C
  rw [sum_coe_sort (outer P Q l) f,sum_subset (subset_univ _) (fun i _ hi => ?_)]
  · exact Internal.pair (I := univ) (d := d) (C := C) (fun i hi => (hi (mem_univ _)).elim) l z B
  simp only [f,off P Q l hn hi hz,zero_mul]

def observed : Mat K →ₗ[K] (↥(outer P Q l) → K) :=
  LinearMap.pi fun i => betaForm d i.val

lemma missing (hn : Q.v ∉ K ∙ P.v) (hl : l ≠ 0) {B : Mat K} (he : observed P Q l B = 0)
    {z : Vec 3 K} (hz : s ⬝ᵥ z = 0) : B *ᵥ z = 0 := by
  obtain ⟨w,hw⟩ := unit hl
  funext a
  have h := outer_pair P Q l hn hz B (vecMulVec w (Pi.single a 1))
  rw [sum_eq_zero (fun i _ => by rw [show beta d B i.val = 0 from congrFun he i,
    mul_zero,zero_mul]),Frame.outer_mulVec,single_dotProduct,one_mul,dotProduct_smul,hw,
    smul_eq_mul,mul_one] at h
  exact h.symm

def tripleProbe (s f g x : Vec 3 K) : Vec 3 K × Vec 3 K × K →ₗ[K] Mat K where
  toFun z := vecMulVec z.1 f + vecMulVec z.2.1 g + z.2.2 • vecMulVec x s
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

lemma seven_observed (hn : Q.v ∉ K ∙ P.v) (hl : l ≠ 0) {x : Vec 3 K}
    (hit : ∃ i ∈ outer P Q l, beta d (vecMulVec x s) i ≠ 0) :
    7 ≤ Module.finrank K (observed P Q l).range := by
  obtain ⟨f,fq,fp⟩ := Conductor.dual Q.nv (fun h => hn (Extras.reverse_line P.nv h))
  obtain ⟨g,gp,gq⟩ := Conductor.dual P.nv hn
  obtain ⟨i,hi,nz⟩ := hit
  let L := tripleProbe s f g x
  have inj : Function.Injective ((observed P Q l).comp L) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz
    change observed P Q l (L z) = 0 at hz
    have hp := missing P Q l hn hl hz P.sv
    have hq := missing P Q l hn hl hz Q.sv
    have first : z.1 = 0 := by
      simpa [L,tripleProbe,add_mulVec,smul_mulVec,Frame.outer_mulVec,fp,gp,P.sv] using hp
    have second : z.2.1 = 0 := by
      simpa [L,tripleProbe,add_mulVec,smul_mulVec,Frame.outer_mulVec,fq,gq,Q.sv] using hq
    have last : z.2.2 = 0 := by
      have he : betaForm d i (vecMulVec z.1 f + vecMulVec z.2.1 g +
          z.2.2 • vecMulVec x s) = 0 := congrFun hz ⟨i,hi⟩
      rw [first,second,zero_vecMulVec,zero_vecMulVec,zero_add,zero_add,map_smul,smul_eq_mul] at he
      exact (mul_eq_zero.mp he).resolve_right nz
    exact Prod.ext first (Prod.ext second last)
  have h := Submodule.finrank_mono (LinearMap.range_comp_le_range L (observed P Q l))
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_prod,Module.finrank_prod,
    Module.finrank_self,show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at h
  exact h

lemma class_exterior {r : Vec 3 K} (t : PlaneRow P Q r l) :
    classLabels P t.v ⊆ outer P Q l := by
  intro i hi
  have hj := class_sub _ hi
  let j : P.J := ⟨i,hj⟩
  apply mem_sdiff.mpr
  refine ⟨hj,?_⟩
  intro hit
  have inPlane := (in_iff (l := l) (Q := Q) j).mp hit
  exact (t.outside j ((class_iff _ j).mp hi)).elim (fun h => h inPlane.1) (fun h => h inPlane.2)

end
end MatrixAlgebras.R017773.RayDimension
