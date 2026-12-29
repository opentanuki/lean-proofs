import MatrixAlgebras.R017773.PlaneChange

/-!
The planar alternative at z ≥ 2 always leads to an atom after at
most one pure product replacement. No choice of a rank-sum minimizing
formula is required.
-/
namespace MatrixAlgebras.R017773.PlaneFirst
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.Joint
open MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Internal
set_option Elab.async false
noncomputable section
variable {K : Type*} [Field K] [Infinite K] [IsAlgClosed K]
variable {d : SquareAlgorithm K 21} {v : Vec 3 K}

theorem atom (P : Setup d v) : ∃ d' : SquareAlgorithm K 21, (parts d' 2).Nonempty := by
  obtain ⟨p,q,hp,hq,eq⟩ := mixed P
  obtain ⟨j,hj,pj,qj⟩ := off P hp hq
  obtain ⟨i,hi,qi,pi,ij⟩ := roots eq hp hj pj qj j
  obtain ⟨k,hk,qk,_,ki⟩ := roots eq hp hj pj qj i
  have kj : k ≠ j := fun e => qj (e ▸ qk)
  obtain ⟨y,_,hy⟩ := common P hq
  have py : p ⬝ᵥ y ≠ 0 := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hy _ (plane P hi v) qi)
    exact fun h => pi (by rw [b,← hc,dotProduct_smul,h,smul_zero])
  let a := (p ⬝ᵥ y)⁻¹ • y
  have pa : p ⬝ᵥ a = 1 := by
    rw [show a = _ from rfl,dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ py]
  have na : a ≠ 0 := fun h => (zero_ne_one : (0 : K) ≠ 1) (by rw [h,dotProduct_zero] at pa; exact pa)
  have ha (w) (l : P.l ⬝ᵥ w = 0) (q : q ⬝ᵥ w = 0) : w ∈ K ∙ a :=
    Submodule.mem_span_singleton_trans (hy w l q)
      (Extras.reverse_line na (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y)))
  obtain ⟨d',hj',stay⟩ := change eq j hj pj qj ha pa
  refine ⟨d',{j,i,k},TripleRigidity.columns (d := d') na {j,i,k} (by simp [ij.symm,ki.symm,kj.symm]) ?_⟩
  intro t ht z
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact hj' z
  · rw [stay _ ij]; exact root_image eq hj pj qj ha _ hi qi z
  rw [stay _ kj]; exact root_image eq hj pj qj ha _ hk qk z


theorem planar (hv : Generic d v) (hp : ∀ i, point d v i ≠ 0)
    (hs : Spanning d v) {C : Triple K} (hc : C ∈ D d v) (hn : C ≠ 0)
    (plan : ProductGrowth.planar d v C) :
    ∃ d' : SquareAlgorithm K 21, (parts d' 2).Nonempty := by
  by_cases few : TwoDirections d v C
  · exact ⟨d,FirstSupport.atom (Line.lineCap d le_rfl) hv hc hn few⟩
  obtain ⟨l,hl,hg⟩ := plan
  obtain ⟨x,hx,miss⟩ := Internal.missing_column (plane_size le_rfl hv hc hl hg) d
  exact atom (d := d) (v := v) ⟨C,support d C,l,x,hv.1,hp,hc,rfl,few,hl,
    fun i hi => Frame.mem_labels.mpr (stationary hv hc l hg i hi),hx,miss,Or.inl hs⟩

end
end MatrixAlgebras.R017773.PlaneFirst

namespace MatrixAlgebras.R017773.Frontier
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.Physical
variable {F : Type*} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F] [IsAlgClosed F]
variable {d : SquareAlgorithm F 21} {v : Vec 3 F}

theorem planar_atom (R : Ready d v) (high : 2 ≤ Module.finrank F (Z d v))
    (middle : Middle d v) : ∃ d' : SquareAlgorithm F 21, (parts d' 2).Nonempty := by
  obtain ⟨_,hc,hn,plan,_⟩ := middle
  exact PlaneFirst.planar R.generic R.nonzero
    (Joint.spanning d v R.generic.1 R.nonzero R.covers R.stable high) hc hn plan

end MatrixAlgebras.R017773.Frontier

