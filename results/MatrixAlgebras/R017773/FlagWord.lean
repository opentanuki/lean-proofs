import MatrixAlgebras.R017773.FlagKernel
namespace MatrixAlgebras.R017773.Flags
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProductGrowth MatrixAlgebras.R017773.Joint
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21}
variable {v f z g : Vec 3 K}

/-- The opposite orientation around the same shared three-space. -/
def rev (d : SquareAlgorithm K 21) := cycle (Few.flip d)

@[simp] lemma first_rev (d : SquareAlgorithm K 21) (i : Fin 21) :
    U (rev d) i = (V d i)ᵀ := by
  ext a b
  simp [rev,V,Few.flip,Tensor.rowMajorTranspose]

@[simp] lemma second_rev (d : SquareAlgorithm K 21) (i : Fin 21) :
    V (rev d) i = (U d i)ᵀ := by
  ext a b
  simp [rev,W,U,Few.flip]

lemma test_pair (d : SquareAlgorithm K 21) (B C : Mat K) (j k : Fin 3) :
    (∑ i, W d i j k * beta d B i * beta (rev d) C i) =
      (B *ᵥ (Cᵀ *ᵥ Pi.single k 1)) j := by
  have eq (i) : beta (cycle (cycle d)) Cᵀ i = beta (rev d) C i := by
    simp only [beta,cycle_V,cycle_W,second_rev,transpose_apply]
    rw [sum_comm]
  have h := Internal.pair (d := cycle (cycle d)) (I := univ) (C := B)
    (fun _ hi => (hi (mem_univ _)).elim) (Pi.single j 1) (Pi.single k 1) Cᵀ
  simp only [External.b,cycle_U,cycle_V,single_dotProduct,one_mul,mulVec_single_one,eq,
    gamma,cycle_W] at h
  rw [mulVec_single_one,← h]
  exact sum_congr rfl fun i _ => by rw [mul_right_comm]; rfl

structure Flag (v f z g : Vec 3 K) : Prop extends Axis v f z where
  gv : g ⬝ᵥ v = 0
  gz : g ⬝ᵥ z = 1

lemma Flag.back (H : Flag v f z g) (nv : v ≠ 0) : Axis f v g := by
  refine ⟨nv,(dotProduct_comm _ _).trans H.fv,(dotProduct_comm _ _).trans H.gv,?_⟩
  rintro h
  obtain ⟨t,he⟩ := Submodule.mem_span_singleton.mp h
  have a := H.gz
  rw [← he,smul_dotProduct,H.fz,smul_zero] at a
  exact zero_ne_one a

lemma exists_flag (nv : v ≠ 0) (nf : f ≠ 0) (fv : f ⬝ᵥ v = 0) :
    ∃ z g, Flag v f z g := by
  obtain ⟨z,fz,nz⟩ := Internal.perpendicular (a := f) nv
  obtain ⟨g,gv,gz⟩ := Conductor.dual nv nz
  exact ⟨z,g,⟨⟨nf,fv,fz,nz⟩,gv,gz⟩⟩

lemma Flag.mul (H : Flag v f z g) (nv : v ≠ 0) (B C : Mat K)
    (hb : B *ᵥ v = 0) (hc : C *ᵥ f = 0) (j k : Fin 3) :
    (B *ᵥ (Cᵀ *ᵥ Pi.single k 1)) j = (B *ᵥ z) j * (C *ᵥ g) k := by
  obtain ⟨s,hs⟩ := Conductor.lift_shape H.nf nv H.nz H.fv H.fz H.gv H.gz B hb
  have move (w : Vec 3 K) :
      w ⬝ᵥ (Cᵀ *ᵥ Pi.single k 1) = (C *ᵥ w) k := by
    rw [dotProduct_mulVec,vecMul_transpose,dotProduct_single_one]
  conv_lhs => rw [hs]
  rw [add_mulVec,Frame.outer_mulVec,Frame.outer_mulVec,move,move,hc,Pi.zero_apply,zero_smul,
    add_zero,Pi.smul_apply,smul_eq_mul,mul_comm]

lemma product (H : Flag v f z g) (nv : v ≠ 0) (B : ↥(Z d v)) (C : ↥(Z (rev d) f))
    (u t : Vec 3 K) (j k : Fin 3) :
    (∑ i, W d i j k * (B.val.2 i * (u ⬝ᵥ point d v i)) *
      (C.val.2 i * (t ⬝ᵥ point (rev d) f i))) =
      X d v u B z j * X (rev d) f t C g k := by
  simp_rw [← second_eval]
  exact (test_pair d (second_product d v u B).val (second_product (rev d) f t C).val j k).trans
    (H.mul nv _ _ (second_product d v u B).property (second_product (rev d) f t C).property j k)

def pair (d : SquareAlgorithm K 21) (v f : Vec 3 K) : Mat K →ₗ[K] (Fin 21 → K) where
  toFun T i := point d v i ⬝ᵥ (T *ᵥ point (rev d) f i)
  map_add' T L := by funext i; simp [add_mulVec,dotProduct_add]
  map_smul' a T := by funext i; simp [smul_mulVec,dotProduct_smul]

lemma pair_simple (D : Direction d v) (nf : f ≠ 0) {u t : Vec 3 K} (nu : u ≠ 0)
    (h : pair d v f (vecMulVec u t) = 0) : t = 0 := by
  have hz := D.cov u nu (vecMulVec t f) (by
    intro i hi
    rw [Conductor.eval_outer,dotProduct_comm]
    have eq : point d v i ⬝ᵥ (vecMulVec u t *ᵥ point (rev d) f i) = 0 := congrFun h i
    rw [Frame.outer_mulVec,dotProduct_smul,smul_eq_mul,dotProduct_comm _ u,show point (rev d) f i = U (rev d) i *ᵥ f from rfl,
      first_rev,mulVec_transpose] at eq
    exact (mul_eq_zero.mp eq).resolve_right hi)
  obtain ⟨w,hw⟩ := normalize nf
  have e := congrArg (fun A : Mat K => A *ᵥ w) hz
  change vecMulVec t f *ᵥ w = (0 : Mat K) *ᵥ w at e
  rwa [Frame.outer_mulVec,dotProduct_comm,hw,one_smul,zero_mulVec] at e

end
end MatrixAlgebras.R017773.Flags
